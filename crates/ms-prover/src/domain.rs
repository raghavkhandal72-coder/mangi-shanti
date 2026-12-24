use ms_types::Ty;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Interval {
    pub lo: i128,
    pub hi: i128,
}

impl Interval {
    pub const fn exact(v: i128) -> Self {
        Self { lo: v, hi: v }
    }

    pub const fn new(lo: i128, hi: i128) -> Option<Self> {
        if lo <= hi {
            Some(Self { lo, hi })
        } else {
            None
        }
    }

    pub fn for_ty(ty: &Ty) -> Self {
        if let Some((lo, hi)) = ty.int_bounds() {
            Self { lo, hi }
        } else if matches!(ty, Ty::Bool) {
            Self { lo: 0, hi: 1 }
        } else {
            Self {
                lo: 0,
                hi: u64::MAX as i128,
            }
        }
    }

    pub fn intersect(self, other: Self) -> Option<Self> {
        Self::new(self.lo.max(other.lo), self.hi.min(other.hi))
    }

    pub fn join(self, other: Self) -> Self {
        Self {
            lo: self.lo.min(other.lo),
            hi: self.hi.max(other.hi),
        }
    }

    pub fn fits_in(self, ty: &Ty) -> bool {
        if let Some((lo, hi)) = ty.int_bounds() {
            self.lo >= lo && self.hi <= hi
        } else {
            true
        }
    }

    // Checked Option<Self> interval operations (fallible on overflow/div-by-zero)
    #[allow(clippy::should_implement_trait)]
    pub fn add(self, rhs: Self) -> Option<Self> {
        let lo = self.lo.checked_add(rhs.lo)?;
        let hi = self.hi.checked_add(rhs.hi)?;
        Self::new(lo, hi)
    }

    #[allow(clippy::should_implement_trait)]
    pub fn sub(self, rhs: Self) -> Option<Self> {
        let lo = self.lo.checked_sub(rhs.hi)?;
        let hi = self.hi.checked_sub(rhs.lo)?;
        Self::new(lo, hi)
    }

    #[allow(clippy::should_implement_trait)]
    pub fn mul(self, rhs: Self) -> Option<Self> {
        let prods = [
            self.lo.checked_mul(rhs.lo)?,
            self.lo.checked_mul(rhs.hi)?,
            self.hi.checked_mul(rhs.lo)?,
            self.hi.checked_mul(rhs.hi)?,
        ];
        let lo = *prods.iter().min().unwrap();
        let hi = *prods.iter().max().unwrap();
        Self::new(lo, hi)
    }

    #[allow(clippy::should_implement_trait)]
    pub fn div(self, rhs: Self) -> Option<Self> {
        if rhs.lo <= 0 && rhs.hi >= 0 {
            return None;
        }
        let quots = [
            self.lo.checked_div(rhs.lo)?,
            self.lo.checked_div(rhs.hi)?,
            self.hi.checked_div(rhs.lo)?,
            self.hi.checked_div(rhs.hi)?,
        ];
        let lo = *quots.iter().min().unwrap();
        let hi = *quots.iter().max().unwrap();
        Self::new(lo, hi)
    }

    #[allow(clippy::should_implement_trait)]
    pub fn rem(self, rhs: Self) -> Option<Self> {
        if rhs.lo <= 0 && rhs.hi >= 0 {
            return None;
        }
        if self.lo >= 0 && rhs.lo > 0 {
            let max_rem = (rhs.hi - 1).min(self.hi);
            return Self::new(0, max_rem);
        }
        let abs_max = rhs.lo.abs().max(rhs.hi.abs()) - 1;
        Self::new(-abs_max, abs_max)
    }

    pub fn bit_and(self, rhs: Self) -> Self {
        if self.lo >= 0 && rhs.lo >= 0 {
            Self {
                lo: 0,
                hi: self.hi.min(rhs.hi),
            }
        } else {
            Self {
                lo: i64::MIN as i128,
                hi: i64::MAX as i128,
            }
        }
    }

    pub fn bit_or(self, rhs: Self) -> Self {
        if self.lo >= 0 && rhs.lo >= 0 {
            let top = next_pow2_mask(self.hi.max(rhs.hi));
            Self {
                lo: self.lo.max(rhs.lo).min(top),
                hi: top,
            }
        } else {
            Self {
                lo: i64::MIN as i128,
                hi: i64::MAX as i128,
            }
        }
    }

    pub fn shl(self, rhs: Self, width: u32) -> Option<Self> {
        if rhs.lo < 0 || rhs.hi >= width as i128 || rhs.hi > 62 {
            return None;
        }
        if self.lo >= 0 {
            let lo = self.lo.checked_shl(rhs.lo as u32)?;
            let hi = self.hi.checked_shl(rhs.hi as u32)?;
            return Self::new(lo, hi);
        }
        None
    }

    pub fn shr(self, rhs: Self, width: u32) -> Option<Self> {
        if rhs.lo < 0 || rhs.hi >= width as i128 {
            return None;
        }
        if self.lo >= 0 {
            let lo = self.lo.checked_shr(rhs.hi as u32).unwrap_or(0);
            let hi = self.hi.checked_shr(rhs.lo as u32).unwrap_or(0);
            return Self::new(lo, hi);
        }
        None
    }
}

fn next_pow2_mask(v: i128) -> i128 {
    if v <= 0 {
        return 0;
    }
    let mut m = 1i128;
    while m < v && m < (1i128 << 63) {
        m = (m << 1) | 1;
    }
    m
}

/// Symbolic affine combination `Σ coeff * var + slack_interval`, enabling linear invariant conservation
/// and exact cancellation (`tokens - amt + spent + amt == tokens + spent`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AffineForm {
    pub terms: BTreeMap<String, i128>,
    pub slack: Interval,
}

impl AffineForm {
    pub fn constant(iv: Interval) -> Self {
        Self {
            terms: BTreeMap::new(),
            slack: iv,
        }
    }

    pub fn var(name: &str) -> Self {
        let mut terms = BTreeMap::new();
        terms.insert(name.to_string(), 1);
        Self {
            terms,
            slack: Interval::exact(0),
        }
    }

    pub fn add(&self, other: &Self) -> Option<Self> {
        let mut terms = self.terms.clone();
        for (k, &v) in &other.terms {
            let nv = terms.get(k).copied().unwrap_or(0).checked_add(v)?;
            if nv == 0 {
                terms.remove(k);
            } else {
                terms.insert(k.clone(), nv);
            }
        }
        Some(Self {
            terms,
            slack: self.slack.add(other.slack)?,
        })
    }

    pub fn scale(&self, c: i128) -> Option<Self> {
        if c == 0 {
            return Some(Self::constant(Interval::exact(0)));
        }
        let mut terms = BTreeMap::new();
        for (k, &v) in &self.terms {
            let nv = v.checked_mul(c)?;
            if nv != 0 {
                terms.insert(k.clone(), nv);
            }
        }
        let slack = self.slack.mul(Interval::exact(c))?;
        Some(Self { terms, slack })
    }

    pub fn sub(&self, other: &Self) -> Option<Self> {
        self.add(&other.scale(-1)?)
    }
}

/// Recorded linear constraint `Σ coeff * var + [lo, hi] <= 0` or `== 0`.
#[derive(Clone, Debug)]
pub struct LinearConstraint {
    /// Constraint states `form.terms + [lo, hi] <= 0` (i.e. `form <= 0`).
    pub upper_form: AffineForm,
}

/// Path-sensitive abstract domain: unary intervals + relational DBM (`a - b <= c`) + affine forms.
#[derive(Clone, Debug)]
pub struct AbstractState {
    pub intervals: BTreeMap<String, Interval>,
    /// `(a, b) -> c` encodes `val(a) - val(b) <= c`.
    pub diffs: BTreeMap<(String, String), i128>,
    pub var_types: BTreeMap<String, Ty>,
    /// Symbolic affine representation in terms of entry/loop-head variables.
    pub sym: BTreeMap<String, AffineForm>,
    /// General linear inequalities `Σ c_i * sym_i <= rhs` accumulated from requires/if/loop-invariants.
    pub linear_constraints: Vec<LinearConstraint>,
}

impl AbstractState {
    pub fn new() -> Self {
        Self {
            intervals: BTreeMap::new(),
            diffs: BTreeMap::new(),
            var_types: BTreeMap::new(),
            sym: BTreeMap::new(),
            linear_constraints: Vec::new(),
        }
    }

    pub fn get_interval(&self, key: &str) -> Option<Interval> {
        self.intervals.get(key).copied()
    }

    pub fn get_sym(&self, key: &str) -> AffineForm {
        self.sym
            .get(key)
            .cloned()
            .unwrap_or_else(|| AffineForm::var(key))
    }

    pub fn set_var_interval(&mut self, key: String, iv: Interval) -> bool {
        if let Some(existing) = self.intervals.get(&key).copied() {
            match existing.intersect(iv) {
                Some(tight) => {
                    self.intervals.insert(key, tight);
                    true
                }
                None => false,
            }
        } else {
            self.intervals.insert(key, iv);
            true
        }
    }

    pub fn assign_var(&mut self, key: &str, iv: Interval) {
        self.intervals.insert(key.to_string(), iv);
        self.sym.insert(key.to_string(), AffineForm::constant(iv));
        let stale: Vec<(String, String)> = self
            .diffs
            .keys()
            .filter(|(a, b)| a == key || b == key)
            .cloned()
            .collect();
        for pair in stale {
            self.diffs.remove(&pair);
        }
    }

    pub fn assign_sym(&mut self, key: &str, form: AffineForm, iv: Interval) {
        self.assign_var(key, iv);
        self.sym.insert(key.to_string(), form);
    }

    pub fn shift_var(&mut self, key: &str, delta: i128) {
        if let Some(cur) = self.intervals.get(key).copied() {
            if let (Some(lo), Some(hi)) = (cur.lo.checked_add(delta), cur.hi.checked_add(delta)) {
                self.intervals.insert(key.to_string(), Interval { lo, hi });
            } else {
                self.intervals.remove(key);
            }
        }
        let next_sym = self
            .get_sym(key)
            .add(&AffineForm::constant(Interval::exact(delta)));
        if let Some(ns) = next_sym {
            self.sym.insert(key.to_string(), ns);
        }
        let keys: Vec<(String, String)> = self.diffs.keys().cloned().collect();
        for (a, b) in keys {
            if a == key && b == key {
                continue;
            }
            if let Some(val) = self.diffs.get_mut(&(a.clone(), b.clone())) {
                if a == key {
                    if let Some(nv) = val.checked_add(delta) {
                        *val = nv;
                    }
                } else if b == key {
                    if let Some(nv) = val.checked_sub(delta) {
                        *val = nv;
                    }
                }
            }
        }
    }

    /// Adds `a - b <= c` and checks consistency via incremental closure.
    pub fn add_diff(&mut self, a: &str, b: &str, c: i128) -> bool {
        if a == b {
            return c >= 0;
        }
        let k = (a.to_string(), b.to_string());
        if let Some(&old) = self.diffs.get(&k) {
            if c >= old {
                return true;
            }
        }
        self.diffs.insert(k, c);
        self.propagate_closure()
    }

    pub fn diff_ub(&self, a: &str, b: &str) -> Option<i128> {
        if a == b {
            return Some(0);
        }
        self.diffs.get(&(a.to_string(), b.to_string())).copied()
    }

    pub fn propagate_closure(&mut self) -> bool {
        let mut nodes_set = BTreeSet::new();
        for (a, b) in self.diffs.keys() {
            nodes_set.insert(a.clone());
            nodes_set.insert(b.clone());
        }
        let nodes: Vec<String> = nodes_set.into_iter().collect();

        for _ in 0..3 {
            let mut changed = false;
            for (a, b) in self.diffs.keys().cloned().collect::<Vec<_>>() {
                let c = self.diffs[&(a.clone(), b.clone())];
                if let Some(ib) = self.intervals.get(&b).copied() {
                    if let Some(hi) = ib.hi.checked_add(c) {
                        let ia = self.intervals.get(&a).copied().unwrap_or(Interval {
                            lo: i64::MIN as i128,
                            hi: u64::MAX as i128,
                        });
                        let Some(next_a) = ia.intersect(Interval { lo: ia.lo, hi }) else {
                            return false;
                        };
                        if next_a != ia {
                            self.intervals.insert(a.clone(), next_a);
                            changed = true;
                        }
                    }
                }
                if let Some(ia) = self.intervals.get(&a).copied() {
                    if let Some(lo) = ia.lo.checked_sub(c) {
                        let ib = self.intervals.get(&b).copied().unwrap_or(Interval {
                            lo: i64::MIN as i128,
                            hi: u64::MAX as i128,
                        });
                        let Some(next_b) = ib.intersect(Interval { lo, hi: ib.hi }) else {
                            return false;
                        };
                        if next_b != ib {
                            self.intervals.insert(b.clone(), next_b);
                            changed = true;
                        }
                    }
                }
            }

            if nodes.len() <= 48 {
                for k in &nodes {
                    for i in &nodes {
                        let Some(&ik) = self.diffs.get(&(i.clone(), k.clone())) else {
                            continue;
                        };
                        for j in &nodes {
                            let Some(&kj) = self.diffs.get(&(k.clone(), j.clone())) else {
                                continue;
                            };
                            let Some(sum) = ik.checked_add(kj) else {
                                continue;
                            };
                            if i == j {
                                if sum < 0 {
                                    return false;
                                }
                                continue;
                            }
                            let key = (i.clone(), j.clone());
                            if self.diffs.get(&key).is_none_or(|&cur| sum < cur) {
                                self.diffs.insert(key, sum);
                                changed = true;
                            }
                        }
                    }
                }
            }
            if !changed {
                break;
            }
        }
        true
    }

    pub fn join(&self, other: &Self) -> Self {
        let mut out = AbstractState::new();
        for (k, v) in &self.intervals {
            if let Some(ov) = other.intervals.get(k) {
                out.intervals.insert(k.clone(), v.join(*ov));
            }
        }
        for (pair, &c1) in &self.diffs {
            if let Some(&c2) = other.diffs.get(pair) {
                out.diffs.insert(pair.clone(), c1.max(c2));
            }
        }
        for (k, s1) in &self.sym {
            if let Some(s2) = other.sym.get(k) {
                if s1.terms == s2.terms {
                    out.sym.insert(
                        k.clone(),
                        AffineForm {
                            terms: s1.terms.clone(),
                            slack: s1.slack.join(s2.slack),
                        },
                    );
                }
            }
        }
        for lc in &self.linear_constraints {
            if other
                .linear_constraints
                .iter()
                .any(|o| o.upper_form == lc.upper_form)
            {
                out.linear_constraints.push(lc.clone());
            }
        }
        out.var_types = self.var_types.clone();
        out
    }
}

impl Default for AbstractState {
    fn default() -> Self {
        Self::new()
    }
}
