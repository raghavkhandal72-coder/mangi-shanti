// Flagship 08: Zero-CVE BoringSSL / X.509 Canonical ASN.1 DER Tag & Length Parser
// Blocks classic PKI / TLS CVEs at compile time:
// - Rejects non-canonical overlong DER lengths (`0x81 0x7f`, `0x82 0x00 0x80`),
// - Rejects BER indefinite lengths (`0x80`) and length-prefix truncation,
// - Proves header_bytes <= 6, value_len <= 1048576, and `pos + total_len <= len(der)`
//   with zero OOB reads, zero arithmetic overflows, `@total`, `@never_panics`, `uses []`.

record DerTlv {
    ok: bool,
    tag: u8,
    header_bytes: u64,
    value_len: u64,
    total_len: u64,
    invariant {
        header_bytes <= 6
        && value_len <= 1048576
        && total_len == header_bytes + value_len
    }
}

@total
@never_panics
pub fn parse_der_tlv(der: bytes, pos: u64) -> DerTlv
    uses []
    requires { pos <= len(der) && len(der) <= 1048576 }
    ensures { result.header_bytes <= 6 && result.value_len <= 1048576 && result.total_len <= 1048582 }
{
    let n: u64 = len(der);
    if pos + 2 > n {
        return DerTlv { ok: false, tag: 0, header_bytes: 0, value_len: 0, total_len: 0 };
    }

    let tag: u8 = der[pos];
    // Strict single-octet DER identifier gate (`tag & 0x1F != 31`)
    if (tag & 31) == 31 {
        return DerTlv { ok: false, tag: 0, header_bytes: 0, value_len: 0, total_len: 0 };
    }

    let len_byte: u8 = der[pos + 1];
    if len_byte < 128 {
        let vlen: u64 = len_byte as u64;
        if vlen > n - (pos + 2) {
            return DerTlv { ok: false, tag: 0, header_bytes: 0, value_len: 0, total_len: 0 };
        }
        return DerTlv {
            ok: true,
            tag: tag,
            header_bytes: 2,
            value_len: vlen,
            total_len: 2 + vlen,
        };
    }

    // Long form (`len_byte & 0x80 != 0`): reject indefinite length (`0x80`) & >3-byte length
    let k: u64 = (len_byte & 127) as u64;
    if k == 0 || k > 3 {
        return DerTlv { ok: false, tag: 0, header_bytes: 0, value_len: 0, total_len: 0 };
    }

    if k == 1 {
        if pos + 3 > n {
            return DerTlv { ok: false, tag: 0, header_bytes: 0, value_len: 0, total_len: 0 };
        }
        let l1: u8 = der[pos + 2];
        // Canonical DER requires 1-byte long form value >= 128
        if l1 < 128 {
            return DerTlv { ok: false, tag: 0, header_bytes: 0, value_len: 0, total_len: 0 };
        }
        let vlen: u64 = l1 as u64;
        if vlen > n - (pos + 3) {
            return DerTlv { ok: false, tag: 0, header_bytes: 0, value_len: 0, total_len: 0 };
        }
        return DerTlv {
            ok: true,
            tag: tag,
            header_bytes: 3,
            value_len: vlen,
            total_len: 3 + vlen,
        };
    }

    if k == 2 {
        if pos + 4 > n {
            return DerTlv { ok: false, tag: 0, header_bytes: 0, value_len: 0, total_len: 0 };
        }
        let b1: u64 = der[pos + 2] as u64;
        let b2: u64 = der[pos + 3] as u64;
        // Canonical DER forbids leading zero octet (`0x82 0x00 ...`)
        if b1 == 0 {
            return DerTlv { ok: false, tag: 0, header_bytes: 0, value_len: 0, total_len: 0 };
        }
        let vlen: u64 = (b1 << 8) | b2;
        if vlen > n - (pos + 4) {
            return DerTlv { ok: false, tag: 0, header_bytes: 0, value_len: 0, total_len: 0 };
        }
        return DerTlv {
            ok: true,
            tag: tag,
            header_bytes: 4,
            value_len: vlen,
            total_len: 4 + vlen,
        };
    }

    if pos + 5 > n {
        return DerTlv { ok: false, tag: 0, header_bytes: 0, value_len: 0, total_len: 0 };
    }
    let b1: u64 = der[pos + 2] as u64;
    let b2: u64 = der[pos + 3] as u64;
    let b3: u64 = der[pos + 4] as u64;
    if b1 == 0 {
        return DerTlv { ok: false, tag: 0, header_bytes: 0, value_len: 0, total_len: 0 };
    }
    let vlen: u64 = (b1 << 16) | (b2 << 8) | b3;
    if vlen > 1048576 {
        return DerTlv { ok: false, tag: 0, header_bytes: 0, value_len: 0, total_len: 0 };
    }
    if vlen > n - (pos + 5) {
        return DerTlv { ok: false, tag: 0, header_bytes: 0, value_len: 0, total_len: 0 };
    }
    DerTlv {
        ok: true,
        tag: tag,
        header_bytes: 5,
        value_len: vlen,
        total_len: 5 + vlen,
    }
}

@test der_canonical_rfc5280_vectors {
    // Valid short-form DER INTEGER (tag=0x02, len=1, val=0x05)
    let short_int = parse_der_tlv(b"\x02\x01\x05", 0);
    assert!(short_int.ok && short_int.tag == 2 && short_int.header_bytes == 2 && short_int.value_len == 1);

    // Valid DER SEQUENCE wrapping 3 bytes at offset 0
    let seq = parse_der_tlv(b"\x30\x03\x02\x01\x05", 0);
    assert!(seq.ok && seq.tag == 48 && seq.total_len == 5);

    // CVE-grade non-canonical overlong short value encoded as `0x81 0x01` MUST be rejected
    let non_canon_81 = parse_der_tlv(b"\x02\x81\x01\x05", 0);
    assert!(!non_canon_81.ok);

    // Non-canonical leading-zero `0x82 0x00 0x01` MUST be rejected
    let non_canon_82 = parse_der_tlv(b"\x02\x82\x00\x01\x05", 0);
    assert!(!non_canon_82.ok);

    // BER indefinite length `0x80` MUST be rejected
    let indef = parse_der_tlv(b"\x30\x80\x00\x00", 0);
    assert!(!indef.ok);

    // Truncated length (claims 10 bytes when only 1 payload byte exists) safely rejected
    let trunc = parse_der_tlv(b"\x04\x0a\x41", 0);
    assert!(!trunc.ok);
}
