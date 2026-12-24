// Flagship 01: Zero-CVE LEB128 Varint & Tagged Wire Frame Parser
// Google Chrome / Protobuf / Wuffs style untrusted-input decoder:
// - Guaranteed zero out-of-bounds reads, zero shift overflows (capped at 9 bytes / bit 56),
// - Guaranteed termination (`@total`) and zero runtime panics (`@never_panics`),
// - Pure execution (`uses []` - cannot perform any I/O or syscalls).

record VarintDecode {
    ok: bool,
    value: u64,
    next_pos: u64,
    invariant { next_pos <= 10 }
}

@total
@never_panics
pub fn decode_varint(data: bytes, start: u64) -> VarintDecode
    uses []
    requires { start <= len(data) }
    ensures { result.next_pos <= 10 }
{
    let total: u64 = len(data);
    let mut pos: u64 = start;
    let mut count: u64 = 0;
    let mut shift: u64 = 0;
    let mut acc: u64 = 0;
    let mut done: u64 = 0;

    while pos < total && count < 9 && done == 0
        invariant {
            pos <= total
            && total == len(data)
            && count <= 9
            && shift <= 56
            && shift <= count * 7
            && done <= 1
        }
        decreases { 9 - count }
    {
        let b: u8 = data[pos];
        let payload: u64 = (b & 127) as u64;
        let part: u64 = payload << shift;
        acc = acc | part;
        pos += 1;
        if (b & 128) == 0 {
            done = 1;
        } else {
            if count < 8 {
                shift += 7;
            }
        }
        count += 1;
    }

    VarintDecode {
        ok: done == 1,
        value: acc,
        next_pos: count,
    }
}

@total
@never_panics
pub fn frame_payload_bounds_ok(frame: bytes, header_bytes: u64, payload_len: u64) -> bool
    uses []
    requires { header_bytes <= 16 && payload_len <= 1000000 }
{
    let total: u64 = len(frame);
    if header_bytes > total {
        return false;
    }
    payload_len <= total - header_bytes
}

@test varint_protobuf_vectors {
    // Varint 300 == [0xAC, 0x02]
    let d1 = decode_varint(b"\xac\x02", 0);
    assert!(d1.ok && d1.value == 300 && d1.next_pos == 2);

    // Varint 16384 == [0x80, 0x80, 0x01]
    let d2 = decode_varint(b"\x80\x80\x01", 0);
    assert!(d2.ok && d2.value == 16384 && d2.next_pos == 3);

    // Truncated varint [0x80] safely returns ok == false instead of panicking or OOB read
    let bad = decode_varint(b"\x80", 0);
    assert!(!bad.ok && bad.next_pos == 1);
}

@test wire_frame_bounds {
    assert!(frame_payload_bounds_ok(b"\x01\x02\x03\x04\x05", 2, 3));
    assert!(!frame_payload_bounds_ok(b"\x01\x02\x03\x04\x05", 2, 4));
}
