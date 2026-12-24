// Flagship 03: Capability-Sandboxed AI Agent Output Guard
// DeepMind / Antigravity / gVisor style effect isolation:
// - Pure sanitizer logic (`uses []`) proves zero ANSI/control escapes and hard output length caps,
// - I/O entry (`uses [stdin, stdout]`) strictly bounds syscalls to standard input & output streams.

@total
@never_panics
pub fn is_safe_printable(b: u8) -> bool
    uses []
{
    (b >= 32 && b <= 126) || b == 10 || b == 13 || b == 9
}

@total
@never_panics
pub fn sanitize_agent_output(raw: bytes, max_out: u64) -> buf
    uses []
    requires { len(raw) <= 65536 && max_out <= 65536 }
    ensures { len(result) <= max_out && len(result) <= len(raw) }
{
    let mut out: buf = buf_new();
    let n: u64 = len(raw);
    let mut i: u64 = 0;
    let mut count: u64 = 0;

    while i < n
        invariant {
            i <= n
            && n == len(raw)
            && n <= 65536
            && count == len(out)
            && count <= i
            && count <= max_out
        }
        decreases { n - i }
    {
        let b: u8 = raw[i];
        if is_safe_printable(b) && count < max_out {
            out.push(b);
            count += 1;
        }
        i += 1;
    }

    out
}

@never_panics
pub fn main() -> u64
    uses [stdin, stdout]
{
    let raw: buf = stdin_bytes();
    let mut safe: buf = buf_new();
    if len(raw) <= 65536 {
        safe = sanitize_agent_output(&raw, 4096);
    }
    stdout_write(&safe);
    len(safe)
}

@test strips_ansi_escapes_and_enforces_cap {
    let clean: buf = sanitize_agent_output(b"OK:\x1b[31mDROP\n", 10);
    assert!(len(clean) == 10);
    assert!(clean[0] == b'O' && clean[3] == b'[');
}
