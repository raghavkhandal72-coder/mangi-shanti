// Flagship 14: Verified LLM / LoRA Training Dataset Sanitizer & Linear Batch Accounting Guard
// Proves every training row passes byte-level prompt-injection / control-char scrubbing,
// filters markdown noise stubs, caps sample byte length, and conserves batch accounting
// (`accepted + rejected <= max_total`) with linear ownership (`uses []`, `@total`, `@never_panics`).

linear record BatchQuota {
    accepted: u64,
    rejected: u64,
    processed: u64,
    max_total: u64,
    invariant {
        max_total >= 1
        && max_total <= 1000000
        && accepted <= max_total
        && rejected <= max_total
        && processed <= max_total
        && accepted + rejected == processed
    }
}

@total
@never_panics
pub fn open_batch_quota(max_total: u64) -> BatchQuota
    uses []
    requires { max_total >= 1 && max_total <= 1000000 }
    ensures {
        result.accepted == 0
        && result.rejected == 0
        && result.processed == 0
        && result.max_total == max_total
    }
{
    BatchQuota { accepted: 0, rejected: 0, processed: 0, max_total: max_total }
}

@total
@never_panics
pub fn record_accepted(q: BatchQuota) -> BatchQuota
    uses []
    requires { q.processed < q.max_total }
    ensures {
        result.accepted == old(q).accepted + 1
        && result.rejected == old(q).rejected
        && result.processed == old(q).processed + 1
        && result.max_total == old(q).max_total
    }
{
    let BatchQuota { accepted, rejected, processed, max_total } = q;
    BatchQuota {
        accepted: accepted + 1,
        rejected: rejected,
        processed: processed + 1,
        max_total: max_total,
    }
}

@total
@never_panics
pub fn record_rejected(q: BatchQuota) -> BatchQuota
    uses []
    requires { q.processed < q.max_total }
    ensures {
        result.accepted == old(q).accepted
        && result.rejected == old(q).rejected + 1
        && result.processed == old(q).processed + 1
        && result.max_total == old(q).max_total
    }
{
    let BatchQuota { accepted, rejected, processed, max_total } = q;
    BatchQuota {
        accepted: accepted,
        rejected: rejected + 1,
        processed: processed + 1,
        max_total: max_total,
    }
}

@total
@never_panics
pub fn close_batch_quota(q: BatchQuota) -> u64
    uses []
    ensures { result == old(q).processed && result <= old(q).max_total }
{
    let BatchQuota { accepted, rejected, processed, max_total } = q;
    processed
}

@total
@never_panics
pub fn is_clean_train_byte(b: u8) -> bool
    uses []
{
    (b >= 32 && b <= 126) || b == 9 || b == 10
}

@total
@never_panics
pub fn sanitize_training_line(raw: bytes, max_bytes: u64) -> buf
    uses []
    requires { len(raw) <= 8192 && max_bytes <= 8192 }
    ensures { len(result) <= max_bytes && len(result) <= len(raw) }
{
    let mut out: buf = buf_new();
    let n: u64 = len(raw);
    let mut i: u64 = 0;
    let mut count: u64 = 0;

    while i < n
        invariant {
            i <= n
            && n == len(raw)
            && n <= 8192
            && count == len(out)
            && count <= i
            && count <= max_bytes
        }
        decreases { n - i }
    {
        let b: u8 = raw[i];
        if is_clean_train_byte(b) && count < max_bytes {
            out.push(b);
            count += 1;
        }
        i += 1;
    }
    out
}

@total
@never_panics
pub fn is_valid_training_sample(raw: bytes) -> bool
    uses []
    requires { len(raw) <= 8192 }
{
    let n: u64 = len(raw);
    if n < 12 {
        return false;
    }
    let first: u8 = raw[0];
    if first == b'#' || first == b'-' || first == b'*' || first == b'`' {
        return false;
    }
    let mut i: u64 = 0;
    while i < n
        invariant {
            i <= n
            && n == len(raw)
            && n <= 8192
        }
        decreases { n - i }
    {
        if !is_clean_train_byte(raw[i]) {
            return false;
        }
        i += 1;
    }
    true
}

@test lora_dataset_guard_vectors {
    // Linear batch accounting invariant across accept & reject
    let q0 = open_batch_quota(10);
    let q1 = record_accepted(q0);
    let q2 = record_rejected(q1);
    let q3 = record_accepted(q2);
    assert!(q3.accepted == 2 && q3.rejected == 1);
    let seen = close_batch_quota(q3);
    assert!(seen == 3);

    // Sanitizes ANSI escape / NUL bytes while enforcing strict byte cap
    let clean = sanitize_training_line(b"sawaal chai?\x00\x1b[31m jawaab haan", 18);
    assert!(len(clean) == 18 && clean[0] == b's');

    // Accepts clean training sample; rejects markdown bullets/headings, short lines, & ESC/NUL poison
    assert!(is_valid_training_sample(b"sawaal pani kya hai? jawaab jal hai."));
    assert!(!is_valid_training_sample(b"- central server tower"));
    assert!(!is_valid_training_sample(b"# markdown heading"));
    assert!(!is_valid_training_sample(b"short"));
    assert!(!is_valid_training_sample(b"hello world \x1b[31mbad"));
}
