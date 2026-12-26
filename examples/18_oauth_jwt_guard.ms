// Flagship 18: Google OAuth / Microsoft Entra ID Open-Redirect & JWT `alg=none` Guard
// Eliminates common Web / Identity Bug-Bounty bug classes (`CWE-601` & `CWE-347`):
//   1. `is_safe_oauth_rel_redirect` rejects protocol-relative `//`, `/\`, `@` userinfo
//      confusion, CRLF/control bytes, HTML quotes, and `..` dot segments (`<= 512` bytes),
//   2. `parse_strict_jwt_structure` enforces `header.payload.signature` Base64url format
//      with non-trivial signature (`sig_len >= 16`), blocking `alg=none` empty-sig downgrades.
// Pure (`uses []`), terminating (`@total`), panic-free (`@never_panics`).

record JwtCheck {
    ok: bool,
    hdr_len: u64,
    payload_len: u64,
    sig_len: u64,
    invariant {
        hdr_len <= 1024
        && payload_len <= 1024
        && sig_len <= 1024
    }
}

@total
@never_panics
pub fn is_safe_oauth_char(b: u8) -> bool
    uses []
{
    if b <= 32 || b >= 127 {
        return false;
    }
    if b == 34 || b == 39 || b == 60 || b == 62 || b == 64 || b == 92 {
        return false;
    }
    true
}

@total
@never_panics
pub fn is_safe_oauth_rel_redirect(uri: bytes) -> bool
    uses []
    requires { len(uri) <= 512 }
{
    let n: u64 = len(uri);
    if n == 0 {
        return false;
    }
    if uri[0] != 47 {
        return false;
    }
    if n >= 2 {
        let second: u8 = uri[1];
        if second == 47 || second == 92 {
            return false;
        }
    }

    let mut dots: u64 = 0;
    let mut at_seg: u64 = 1;
    let mut i: u64 = 1;
    while i < n
        invariant {
            i >= 1
            && i <= n
            && n == len(uri)
            && n <= 512
            && dots <= 2
            && at_seg <= 1
        }
        decreases { n - i }
    {
        let b: u8 = uri[i];
        if !is_safe_oauth_char(b) {
            return false;
        }
        if b == 63 || b == 35 {
            // Query or fragment reached safely before any traversal segment
            if at_seg == 1 && dots == 2 {
                return false;
            }
            at_seg = 0;
            dots = 0;
        } else {
            if b == 47 {
                if at_seg == 1 && (dots == 1 || dots == 2) {
                    return false;
                }
                at_seg = 1;
                dots = 0;
            } else {
                if b == 46 {
                    if at_seg == 1 && dots < 2 {
                        dots += 1;
                    } else {
                        at_seg = 0;
                    }
                } else {
                    at_seg = 0;
                    dots = 0;
                }
            }
        }
        i += 1;
    }
    if at_seg == 1 && dots == 2 {
        return false;
    }
    true
}

@total
@never_panics
pub fn is_b64url_byte(b: u8) -> bool
    uses []
{
    let is_num: bool = b >= 48 && b <= 57;
    let is_up: bool = b >= 65 && b <= 90;
    let is_lo: bool = b >= 97 && b <= 122;
    let is_sym: bool = b == 45 || b == 95;
    is_num || is_up || is_lo || is_sym
}

@total
@never_panics
pub fn parse_strict_jwt_structure(jwt: bytes) -> JwtCheck
    uses []
    requires { len(jwt) <= 1024 }
{
    let n: u64 = len(jwt);
    if n < 26 {
        return JwtCheck { ok: false, hdr_len: 0, payload_len: 0, sig_len: 0 };
    }

    let mut dots: u64 = 0;
    let mut h_len: u64 = 0;
    let mut p_len: u64 = 0;
    let mut s_len: u64 = 0;
    let mut i: u64 = 0;

    while i < n
        invariant {
            i <= n
            && n == len(jwt)
            && n <= 1024
            && dots <= 2
            && h_len <= i
            && p_len <= i
            && s_len <= i
        }
        decreases { n - i }
    {
        let b: u8 = jwt[i];
        if b == 46 {
            if dots >= 2 {
                return JwtCheck { ok: false, hdr_len: 0, payload_len: 0, sig_len: 0 };
            }
            dots += 1;
        } else {
            if !is_b64url_byte(b) {
                return JwtCheck { ok: false, hdr_len: 0, payload_len: 0, sig_len: 0 };
            }
            if dots == 0 {
                h_len += 1;
            } else {
                if dots == 1 {
                    p_len += 1;
                } else {
                    s_len += 1;
                }
            }
        }
        i += 1;
    }

    if dots != 2 || h_len < 4 || p_len < 4 || s_len < 16 {
        return JwtCheck { ok: false, hdr_len: 0, payload_len: 0, sig_len: 0 };
    }
    JwtCheck { ok: true, hdr_len: h_len, payload_len: p_len, sig_len: s_len }
}

@test check_oauth_and_jwt_vectors {
    assert!(is_safe_oauth_rel_redirect(b"/oauth/callback?code=ok_123"));
    assert!(!is_safe_oauth_rel_redirect(b"//evil.example.com/steal"));
    assert!(!is_safe_oauth_rel_redirect(b"/\\evil.example.com"));
    assert!(!is_safe_oauth_rel_redirect(b"/login@evil.com"));
    assert!(!is_safe_oauth_rel_redirect(b"/app/../secret"));
    assert!(!is_safe_oauth_rel_redirect(b"/redir\r\nLocation:evil"));

    let good_jwt: JwtCheck = parse_strict_jwt_structure(b"eyJhbGciOiJFUzI1NiJ9.eyJzdWIiOiIxMjM0In0.sig_0123456789abcdef");
    assert!(good_jwt.ok && good_jwt.hdr_len == 20 && good_jwt.payload_len == 19 && good_jwt.sig_len == 20);

    let alg_none: JwtCheck = parse_strict_jwt_structure(b"eyJhbGciOiJub25lIn0.eyJzdWIiOiJhZG1pbiJ9.");
    assert!(!alg_none.ok);
}
