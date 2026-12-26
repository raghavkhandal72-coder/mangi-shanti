// Flagship 19: Google Cloud / Azure SSRF & Metadata IMDS IPv4 Guard (`CWE-918`)
// Eliminates Server-Side Request Forgery (`169.254.169.254` GCP/Azure IMDS, loopback `127/8`,
// RFC-1918 private networks `10/8`, `172.16/12`, `192.168/16`, `0/8`, CGNAT `100.64/10`,
// multicast `224+`) and octal/leading-zero SSRF parser confusion (`0177.0.0.1`).
// Pure (`uses []`), terminating (`@total`), panic-free (`@never_panics`).

record Ipv4Addr {
    ok: bool,
    o0: u8,
    o1: u8,
    o2: u8,
    o3: u8,
    invariant { true }
}

@total
@never_panics
pub fn is_blocked_ssrf_ipv4(a: u8, b: u8, c: u8, d: u8) -> bool
    uses []
{
    let _c: u8 = c;
    let _d: u8 = d;
    if a == 0 || a == 10 || a == 127 || a >= 224 {
        return true;
    }
    if a == 169 && b == 254 {
        return true;
    }
    if a == 172 && b >= 16 && b <= 31 {
        return true;
    }
    if a == 192 && b == 168 {
        return true;
    }
    if a == 100 && b >= 64 && b <= 127 {
        return true;
    }
    false
}

@total
@never_panics
pub fn parse_strict_ipv4(ip: bytes) -> Ipv4Addr
    uses []
    requires { len(ip) <= 15 }
{
    let n: u64 = len(ip);
    if n < 7 {
        return Ipv4Addr { ok: false, o0: 0, o1: 0, o2: 0, o3: 0 };
    }

    let mut o0: u64 = 0;
    let mut o1: u64 = 0;
    let mut o2: u64 = 0;
    let mut o3: u64 = 0;
    let mut cur: u64 = 0;
    let mut seg: u64 = 0;
    let mut seg_len: u64 = 0;
    let mut saw_zero: bool = false;
    let mut i: u64 = 0;

    while i < n
        invariant {
            i <= n
            && n == len(ip)
            && n <= 15
            && cur <= 255
            && o0 <= 255
            && o1 <= 255
            && o2 <= 255
            && o3 <= 255
            && seg <= 3
            && seg_len <= 3
        }
        decreases { n - i }
    {
        let ch: u8 = ip[i];
        if ch == 46 {
            if seg_len == 0 || seg >= 3 {
                return Ipv4Addr { ok: false, o0: 0, o1: 0, o2: 0, o3: 0 };
            }
            if seg == 0 {
                o0 = cur;
            } else {
                if seg == 1 {
                    o1 = cur;
                } else {
                    o2 = cur;
                }
            }
            seg += 1;
            cur = 0;
            seg_len = 0;
            saw_zero = false;
        } else {
            if ch < 48 || ch > 57 {
                return Ipv4Addr { ok: false, o0: 0, o1: 0, o2: 0, o3: 0 };
            }
            if seg_len >= 3 {
                return Ipv4Addr { ok: false, o0: 0, o1: 0, o2: 0, o3: 0 };
            }
            if seg_len > 0 && saw_zero {
                // Reject leading zero (`0177.0.0.1` octal bypass)
                return Ipv4Addr { ok: false, o0: 0, o1: 0, o2: 0, o3: 0 };
            }
            let d: u64 = (ch - 48) as u64;
            let nxt: u64 = cur * 10 + d;
            if nxt > 255 {
                return Ipv4Addr { ok: false, o0: 0, o1: 0, o2: 0, o3: 0 };
            }
            if seg_len == 0 && d == 0 {
                saw_zero = true;
            }
            cur = nxt;
            seg_len += 1;
        }
        i += 1;
    }

    if seg != 3 || seg_len == 0 {
        return Ipv4Addr { ok: false, o0: 0, o1: 0, o2: 0, o3: 0 };
    }
    o3 = cur;
    Ipv4Addr {
        ok: true,
        o0: o0 as u8,
        o1: o1 as u8,
        o2: o2 as u8,
        o3: o3 as u8,
    }
}

@total
@never_panics
pub fn is_safe_egress_ipv4(ip: bytes) -> bool
    uses []
    requires { len(ip) <= 15 }
{
    let parsed: Ipv4Addr = parse_strict_ipv4(ip);
    if !parsed.ok {
        return false;
    }
    !is_blocked_ssrf_ipv4(parsed.o0, parsed.o1, parsed.o2, parsed.o3)
}

@test check_ssrf_ipv4_vectors {
    assert!(is_safe_egress_ipv4(b"8.8.8.8"));
    assert!(is_safe_egress_ipv4(b"1.1.1.1"));
    assert!(!is_safe_egress_ipv4(b"169.254.169.254"));
    assert!(!is_safe_egress_ipv4(b"127.0.0.1"));
    assert!(!is_safe_egress_ipv4(b"0177.0.0.1"));
    assert!(!is_safe_egress_ipv4(b"10.0.0.1"));
    assert!(!is_safe_egress_ipv4(b"172.16.5.1"));
    assert!(!is_safe_egress_ipv4(b"192.168.1.1"));
    assert!(!is_safe_egress_ipv4(b"0.0.0.0"));
    assert!(!is_safe_egress_ipv4(b"100.64.0.1"));
    assert!(!is_safe_egress_ipv4(b"256.1.1.1"));
}
