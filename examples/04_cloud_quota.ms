// Flagship 04: Invariant-Proven Cloud Quota & Linear Balance Conservation Ledger
// Google Cloud / Borg SRE style resource accounting:
// - `linear record` guarantees a QuotaLedger handle can NEVER be silently dropped or double-spent,
// - Destructuring `let QuotaLedger { balance, spent, cap } = q;` consumes `q` explicitly,
// - Record invariant enforces `balance + spent == cap` across every allocation and refund.

linear record QuotaLedger {
    balance: u64,
    spent: u64,
    cap: u64,
    invariant { cap >= 1 && cap <= 1000000000 && balance <= cap && spent <= cap && balance + spent == cap }
}

@total
@never_panics
pub fn open_quota(cap: u64) -> QuotaLedger
    uses [audit]
    requires { cap >= 1 && cap <= 1000000000 }
    ensures { result.balance == cap && result.spent == 0 && result.cap == cap }
{
    audit_event(100, cap);
    QuotaLedger { balance: cap, spent: 0, cap: cap }
}

@total
@never_panics
pub fn charge_tokens(q: QuotaLedger, amount: u64) -> QuotaLedger
    uses [audit]
    requires { amount <= q.balance }
    ensures {
        result.cap == old(q).cap
        && result.balance == old(q).balance - amount
        && result.spent == old(q).spent + amount
    }
{
    let QuotaLedger { balance, spent, cap } = q;
    audit_event(101, amount);
    QuotaLedger {
        balance: balance - amount,
        spent: spent + amount,
        cap: cap,
    }
}

@total
@never_panics
pub fn refund_tokens(q: QuotaLedger, amount: u64) -> QuotaLedger
    uses [audit]
    requires { amount <= q.spent }
    ensures {
        result.cap == old(q).cap
        && result.balance == old(q).balance + amount
        && result.spent == old(q).spent - amount
    }
{
    let QuotaLedger { balance, spent, cap } = q;
    audit_event(102, amount);
    QuotaLedger {
        balance: balance + amount,
        spent: spent - amount,
        cap: cap,
    }
}

@total
@never_panics
pub fn close_quota(q: QuotaLedger) -> u64
    uses [audit]
    ensures { result == old(q).spent }
{
    let QuotaLedger { balance, spent, cap } = q;
    audit_event(103, spent);
    spent
}

@test quota_conservation_lifecycle {
    let q0 = open_quota(1000);
    let q1 = charge_tokens(q0, 350);
    let q2 = refund_tokens(q1, 50);
    assert!(q2.balance == 700 && q2.spent == 300);
    let total_spent: u64 = close_quota(q2);
    assert!(total_spent == 300);
}
