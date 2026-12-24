// Flagship 06: Zero-CVE RFC 9000 QUIC Variable-Length Integer & Frame Validator
// Google Chrome / Envoy / Google Front End (GFE) wire-security showcase:
// - Implements RFC 9000 Section 16 variable-length integer decoding (1, 2, 4, 8 bytes),
// - Statically proves every shift (`<< 8`..`<< 56`), slice index (`pos + 1`..`pos + 7`),
//   truncation guard, and 62-bit RFC bound (`value <= 4611686018427387903`),
// - Pure (`uses []`), terminating (`@total`), panic-free (`@never_panics`).

record QuicVarint {
    ok: bool,
    value: u64,
    bytes_read: u64,
    invariant { bytes_read <= 8 && value <= 4611686018427387903 }
}

@total
@never_panics
pub fn decode_quic_varint(data: bytes, pos: u64) -> QuicVarint
    uses []
    requires { pos <= len(data) && len(data) <= 1000000 }
    ensures { result.bytes_read <= 8 && result.value <= 4611686018427387903 }
{
    let total: u64 = len(data);
    if pos >= total {
        return QuicVarint { ok: false, value: 0, bytes_read: 0 };
    }

    let b0: u8 = data[pos];
    let tag: u8 = b0 >> 6;
    let head6: u8 = b0 & 63;
    let h6: u64 = head6 as u64;

    if tag == 0 {
        return QuicVarint { ok: true, value: h6, bytes_read: 1 };
    }

    if tag == 1 {
        if pos + 2 > total {
            return QuicVarint { ok: false, value: 0, bytes_read: 0 };
        }
        let b1: u64 = data[pos + 1] as u64;
        let v: u64 = (h6 << 8) | b1;
        return QuicVarint { ok: true, value: v, bytes_read: 2 };
    }

    if tag == 2 {
        if pos + 4 > total {
            return QuicVarint { ok: false, value: 0, bytes_read: 0 };
        }
        let b1: u64 = data[pos + 1] as u64;
        let b2: u64 = data[pos + 2] as u64;
        let b3: u64 = data[pos + 3] as u64;
        let v: u64 = (h6 << 24) | (b1 << 16) | (b2 << 8) | b3;
        return QuicVarint { ok: true, value: v, bytes_read: 4 };
    }

    if pos + 8 > total {
        return QuicVarint { ok: false, value: 0, bytes_read: 0 };
    }
    let b1: u64 = data[pos + 1] as u64;
    let b2: u64 = data[pos + 2] as u64;
    let b3: u64 = data[pos + 3] as u64;
    let b4: u64 = data[pos + 4] as u64;
    let b5: u64 = data[pos + 5] as u64;
    let b6: u64 = data[pos + 6] as u64;
    let b7: u64 = data[pos + 7] as u64;
    let v: u64 = (h6 << 56) | (b1 << 48) | (b2 << 40) | (b3 << 32) | (b4 << 24) | (b5 << 16) | (b6 << 8) | b7;
    QuicVarint { ok: true, value: v, bytes_read: 8 }
}

@total
@never_panics
pub fn quic_frame_payload_fits(packet: bytes, header_offset: u64, payload_len: u64) -> bool
    uses []
    requires { len(packet) <= 1000000 && header_offset <= 64 && payload_len <= 1000000 }
{
    let total: u64 = len(packet);
    if header_offset > total {
        return false;
    }
    payload_len <= total - header_offset
}

@test quic_rfc9000_vectors {
    // Official RFC 9000 Appendix A.1 Variable-Length Integer test vectors:
    // 1-byte: 0x25 -> 37
    let v1 = decode_quic_varint(b"\x25", 0);
    assert!(v1.ok && v1.bytes_read == 1 && v1.value == 37);

    // 2-byte: 0x7bbd -> 15293
    let v2 = decode_quic_varint(b"\x7b\xbd", 0);
    assert!(v2.ok && v2.bytes_read == 2 && v2.value == 15293);

    // 4-byte: 0x9d7f3e7d -> 494878333
    let v4 = decode_quic_varint(b"\x9d\x7f\x3e\x7d", 0);
    assert!(v4.ok && v4.bytes_read == 4 && v4.value == 494878333);

    // 8-byte: 0xc2197c5eff14e88c -> 151288809941952652
    let v8 = decode_quic_varint(b"\xc2\x19\x7c\x5e\xff\x14\xe8\x8c", 0);
    assert!(v8.ok && v8.bytes_read == 8 && v8.value == 151288809941952652);

    // Truncated 4-byte frame returns ok == false safely instead of OOB panic
    let trunc = decode_quic_varint(b"\x9d\x7f", 0);
    assert!(!trunc.ok && trunc.bytes_read == 0);

    // Length-prefixed payload framing guard
    assert!(quic_frame_payload_fits(b"\x25\x01\x02\x03", 1, 3));
    assert!(!quic_frame_payload_fits(b"\x25\x01\x02\x03", 1, 4));
}
