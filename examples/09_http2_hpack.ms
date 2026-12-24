// Flagship 09: Chrome / Envoy RFC 7541 HTTP/2 HPACK Prefix Integer Decoder
// Proves termination, shift safety, bounds checking, and integer-bomb DoS immunity:
// - Decodes RFC 7541 §5.1 N-bit prefix integers (`1 <= prefix_bits <= 8`),
// - Caps continuation octets (`steps <= 4`) and value (`<= 268435710`) so DoS integer bombs
//   cannot hang proxies or overflow integer registers,
// - `@total`, `@never_panics`, `uses []`.

record HpackInt {
    ok: bool,
    value: u64,
    bytes_read: u64,
    invariant { bytes_read <= 6 && value <= 268435710 }
}

@total
@never_panics
pub fn decode_hpack_int(data: bytes, pos: u64, prefix_bits: u8) -> HpackInt
    uses []
    requires { pos <= len(data) && len(data) <= 1000000 && prefix_bits >= 1 && prefix_bits <= 8 }
    ensures { result.bytes_read <= 6 && result.value <= 268435710 }
{
    let total: u64 = len(data);
    if pos >= total {
        return HpackInt { ok: false, value: 0, bytes_read: 0 };
    }

    let pbits: u64 = prefix_bits as u64;
    let pow2: u64 = 1 << pbits;
    let max_prefix: u64 = pow2 - 1;

    let first: u64 = data[pos] as u64;
    let v0: u64 = first & max_prefix;
    if v0 < max_prefix {
        return HpackInt { ok: true, value: v0, bytes_read: 1 };
    }

    let mut val: u64 = max_prefix;
    let mut idx: u64 = pos + 1;
    let mut shift: u64 = 0;
    let mut steps: u64 = 0;
    let mut done: u64 = 0;

    while idx < total && steps < 4 && done == 0
        invariant {
            idx <= total
            && total == len(data)
            && total <= 1000000
            && steps <= 4
            && shift <= 21
            && shift <= steps * 7
            && val <= 268435710
            && done <= 1
        }
        decreases { 4 - steps }
    {
        let b: u8 = data[idx];
        let payload: u64 = (b & 127) as u64;
        let part: u64 = payload << shift;
        let next_val: u64 = val + part;
        if next_val > 268435710 {
            return HpackInt { ok: false, value: 0, bytes_read: 0 };
        }
        val = next_val;
        idx += 1;
        steps += 1;
        if (b & 128) == 0 {
            done = 1;
        } else {
            if steps < 4 {
                shift += 7;
            }
        }
    }

    if done == 0 {
        return HpackInt { ok: false, value: 0, bytes_read: 0 };
    }

    HpackInt {
        ok: true,
        value: val,
        bytes_read: 1 + steps,
    }
}

@test hpack_rfc7541_vectors {
    // RFC 7541 Appendix C.1.1: encoding 10 using a 5-bit prefix -> [0x0a]
    let d1 = decode_hpack_int(b"\x0a", 0, 5);
    assert!(d1.ok && d1.value == 10 && d1.bytes_read == 1);

    // RFC 7541 Appendix C.1.2: encoding 1337 using a 5-bit prefix -> [0x1f, 0x9a, 0x0a]
    let d2 = decode_hpack_int(b"\x1f\x9a\x0a", 0, 5);
    assert!(d2.ok && d2.value == 1337 && d2.bytes_read == 3);

    // RFC 7541 Appendix C.1.3: encoding 42 starting at an octet boundary (8-bit prefix) -> [0x2a]
    let d3 = decode_hpack_int(b"\x2a", 0, 8);
    assert!(d3.ok && d3.value == 42 && d3.bytes_read == 1);

    // Malformed HPACK integer-bomb (5 continuation octets exceeding 4-step bound) rejected cleanly
    let bomb = decode_hpack_int(b"\x1f\xff\xff\xff\xff\x01", 0, 5);
    assert!(!bomb.ok);
}
