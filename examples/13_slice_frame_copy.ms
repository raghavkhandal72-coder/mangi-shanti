// Flagship 13: Envoy / Chrome / WebSocket Zero-Overread Frame Slicer & XOR Unmasker
// Formally eliminates Heartbleed-style length-extension buffer over-reads (CWE-125/126)
// and proves modulo ring-index bounds `mask_key[i % 4]` during RFC 6455 XOR unmasking:
// - `@total`, `@never_panics`, `uses []`.

record FrameSpan {
    ok: bool,
    hdr_bytes: u64,
    payload_len: u64,
    total_bytes: u64,
    invariant {
        hdr_bytes <= 2
        && payload_len <= 65535
        && total_bytes == hdr_bytes + payload_len
        && total_bytes <= 65537
    }
}

@total
@never_panics
pub fn frame_budget_check(offset: u64, payload_len: u64, wire_len: u64, max_frame: u64) -> FrameSpan
    uses []
    requires {
        offset <= 65536
        && payload_len <= 65535
        && wire_len <= 65536
        && max_frame <= 65535
        && payload_len <= max_frame
        && offset + 2 + payload_len <= wire_len
    }
    ensures {
        result.hdr_bytes == 2
        && result.payload_len == payload_len
        && result.total_bytes == 2 + payload_len
        && result.payload_len <= max_frame
    }
{
    FrameSpan {
        ok: true,
        hdr_bytes: 2,
        payload_len: payload_len,
        total_bytes: 2 + payload_len,
    }
}

@total
@never_panics
pub fn validate_frame_span(wire: bytes, offset: u64, max_frame: u64) -> FrameSpan
    uses []
    requires { len(wire) <= 65536 && max_frame <= 65535 && offset <= 65536 }
    ensures { result.payload_len <= max_frame && result.total_bytes <= 65537 }
{
    let total_wire: u64 = len(wire);
    if offset + 2 > total_wire {
        return FrameSpan { ok: false, hdr_bytes: 0, payload_len: 0, total_bytes: 0 };
    }
    let hi: u64 = wire[offset] as u64;
    let lo: u64 = wire[offset + 1] as u64;
    let plen: u64 = hi * 256 + lo;
    let avail: u64 = total_wire - (offset + 2);
    if plen > max_frame || plen > avail {
        return FrameSpan { ok: false, hdr_bytes: 0, payload_len: 0, total_bytes: 0 };
    }
    FrameSpan {
        ok: true,
        hdr_bytes: 2,
        payload_len: plen,
        total_bytes: 2 + plen,
    }
}

@total
@never_panics
pub fn extract_framed_payload(wire: bytes, offset: u64, max_frame: u64) -> buf
    uses []
    requires { len(wire) <= 65536 && max_frame <= 65535 && offset <= 65536 }
    ensures { len(result) <= max_frame && len(result) <= len(wire) }
{
    let mut dst: buf = buf_new();
    let total_wire: u64 = len(wire);
    if offset + 2 > total_wire {
        return dst;
    }
    let hi: u64 = wire[offset] as u64;
    let lo: u64 = wire[offset + 1] as u64;
    let plen: u64 = hi * 256 + lo;
    let start: u64 = offset + 2;
    let avail: u64 = total_wire - start;
    if plen > max_frame || plen > avail {
        return dst;
    }

    let mut i: u64 = 0;
    while i < plen
        invariant {
            i <= plen
            && plen <= avail
            && plen <= max_frame
            && plen <= total_wire
            && start + plen <= total_wire
            && total_wire == len(wire)
            && total_wire <= 65536
            && len(dst) == i
        }
        decreases { plen - i }
    {
        let b: u8 = wire[start + i];
        dst.push(b);
        i += 1;
    }
    dst
}

@total
@never_panics
pub fn xor_mask_frame(payload: bytes, mask_key: [u8; 4]) -> buf
    uses []
    requires { len(payload) <= 65536 }
    ensures { len(result) <= len(payload) && len(result) <= 65536 }
{
    let mut out: buf = buf_new();
    let n: u64 = len(payload);
    let mut i: u64 = 0;

    while i < n
        invariant {
            i <= n
            && n == len(payload)
            && n <= 65536
            && len(out) == i
            && len(out) <= n
        }
        decreases { n - i }
    {
        let key_idx: u64 = i % 4;
        let masked: u8 = payload[i] ^ mask_key[key_idx];
        out.push(masked);
        i += 1;
    }
    out
}

@test bounded_frame_copy_and_xor_vectors {
    // Valid frame: hdr=[0x00, 0x05], payload="HELLO"
    let span_ok = validate_frame_span(b"\x00\x05HELLO!", 0, 128);
    assert!(span_ok.ok && span_ok.payload_len == 5 && span_ok.total_bytes == 7);

    let sliced: buf = extract_framed_payload(b"\x00\x05HELLO!", 0, 128);
    assert!(len(sliced) == 5 && sliced[0] == b'H' && sliced[4] == b'O');

    // Heartbleed attack vector: claims length 0x00 0x40 (64 bytes), only 3 bytes follow -> safely rejected
    let heartbleed = validate_frame_span(b"\x00\x40ABC", 0, 1024);
    assert!(!heartbleed.ok && heartbleed.payload_len == 0);
    let rejected: buf = extract_framed_payload(b"\x00\x40ABC", 0, 1024);
    assert!(len(rejected) == 0);

    // Oversized frame exceeding server `max_frame = 4` -> rejected
    let capped = validate_frame_span(b"\x00\x05HELLO", 0, 4);
    assert!(!capped.ok);

    // RFC 6455 XOR mask -> unmask round-trip idempotence with 4-byte key
    let key: [u8; 4] = [0x37, 0xfa, 0x21, 0x3d];
    let masked: buf = xor_mask_frame(b"PING", key);
    let unmasked: buf = xor_mask_frame(&masked, key);
    assert!(len(unmasked) == 4);
    assert!(unmasked[0] == b'P' && unmasked[1] == b'I' && unmasked[2] == b'N' && unmasked[3] == b'G');
}
