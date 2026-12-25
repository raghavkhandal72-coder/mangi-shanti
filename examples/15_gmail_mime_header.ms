// Flagship 15: Gmail / Google Workspace RFC 5322 Header CRLF-Injection & Base64url Bounds Guard
// Statically prevents HTTP/SMTP CRLF header splitting (`\r`, `\n`, `\0`, control bytes CWE-93/113),
// caps RFC 5322 header lines at 998 octets, proves overflow-free Base64url ceiling bounds,
// and tracks processed header counts linearly (`uses []`, `@total`, `@never_panics`).

linear record MimeHeaderBudget {
    parsed: u64,
    rejected: u64,
    processed: u64,
    max_headers: u64,
    invariant {
        max_headers >= 1
        && max_headers <= 10000
        && parsed <= max_headers
        && rejected <= max_headers
        && processed <= max_headers
        && parsed + rejected == processed
    }
}

@total
@never_panics
pub fn open_mime_budget(max_headers: u64) -> MimeHeaderBudget
    uses []
    requires { max_headers >= 1 && max_headers <= 10000 }
    ensures {
        result.parsed == 0
        && result.rejected == 0
        && result.processed == 0
        && result.max_headers == max_headers
    }
{
    MimeHeaderBudget { parsed: 0, rejected: 0, processed: 0, max_headers: max_headers }
}

@total
@never_panics
pub fn commit_mime_header(b: MimeHeaderBudget, is_ok: bool) -> MimeHeaderBudget
    uses []
    requires { b.processed < b.max_headers }
    ensures {
        result.processed == old(b).processed + 1
        && result.max_headers == old(b).max_headers
    }
{
    let MimeHeaderBudget { parsed, rejected, processed, max_headers } = b;
    if is_ok {
        return MimeHeaderBudget {
            parsed: parsed + 1,
            rejected: rejected,
            processed: processed + 1,
            max_headers: max_headers,
        };
    }
    MimeHeaderBudget {
        parsed: parsed,
        rejected: rejected + 1,
        processed: processed + 1,
        max_headers: max_headers,
    }
}

@total
@never_panics
pub fn close_mime_budget(b: MimeHeaderBudget) -> u64
    uses []
    ensures { result == old(b).processed && result <= old(b).max_headers }
{
    let MimeHeaderBudget { parsed, rejected, processed, max_headers } = b;
    processed
}

@total
@never_panics
pub fn is_safe_header_octet(b: u8) -> bool
    uses []
{
    (b >= 32 && b <= 126) || b == 9
}

@total
@never_panics
pub fn header_value_is_clean(raw: bytes) -> bool
    uses []
    requires { len(raw) <= 4096 }
{
    let n: u64 = len(raw);
    if n == 0 || n > 998 {
        return false;
    }
    let mut i: u64 = 0;
    while i < n
        invariant { i <= n && n == len(raw) && n <= 4096 }
        decreases { n - i }
    {
        if !is_safe_header_octet(raw[i]) {
            return false;
        }
        i += 1;
    }
    true
}

@total
@never_panics
pub fn sanitize_header_line(raw: bytes, max_len: u64) -> buf
    uses []
    requires { len(raw) <= 4096 && max_len <= 998 }
    ensures { len(result) <= max_len && len(result) <= len(raw) }
{
    let mut out: buf = buf_new();
    let n: u64 = len(raw);
    let mut i: u64 = 0;
    let mut count: u64 = 0;
    while i < n
        invariant {
            i <= n
            && n == len(raw)
            && n <= 4096
            && count == len(out)
            && count <= i
            && count <= max_len
        }
        decreases { n - i }
    {
        let ch: u8 = raw[i];
        if is_safe_header_octet(ch) && count < max_len {
            out.push(ch);
            count += 1;
        }
        i += 1;
    }
    out
}

@total
@never_panics
pub fn b64url_decoded_ceiling(enc_len: u64) -> u64
    uses []
    requires { enc_len <= 1048576 && (enc_len % 4) != 1 }
    ensures { result <= 786432 }
{
    (enc_len * 3) / 4
}

@test gmail_mime_header_vectors {
    assert!(header_value_is_clean(b"Subject: Verified Security Report"));
    // Rejects CRLF header smuggling & NUL injection
    assert!(!header_value_is_clean(b"ok\r\nBcc: attacker@evil.test"));
    assert!(!header_value_is_clean(b"ok\nX-Injected: 1"));
    assert!(!header_value_is_clean(b"bad\x00header"));
    assert!(!header_value_is_clean(b""));

    let clean = sanitize_header_line(b"X-Origin: ok\r\nBcc: trap", 32);
    assert!(len(clean) == 21);

    assert!(b64url_decoded_ceiling(0) == 0);
    assert!(b64url_decoded_ceiling(8) == 6);
    assert!(b64url_decoded_ceiling(100) == 75);

    let b0 = open_mime_budget(8);
    let b1 = commit_mime_header(b0, true);
    let b2 = commit_mime_header(b1, false);
    assert!(b2.parsed == 1 && b2.rejected == 1);
    let total_seen: u64 = close_mime_budget(b2);
    assert!(total_seen == 2);
}
