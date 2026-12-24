// Flagship 10: Chrome / V8 / Protobuf RFC 3629 Strict UTF-8 Byte-Stream Validator
// Eliminates overlong UTF-8, UTF-16 surrogate halves (U+D800..U+DFFF), out-of-range
// codepoints (> U+10FFFF), and multi-byte truncation reads at compile time:
// - `@total`, `@never_panics`, `uses []` with strict `i <= len(s)` and `1..=4` byte progress.

@total
@never_panics
pub fn utf8_valid(s: bytes) -> bool
    uses []
    requires { len(s) <= 1000000 }
{
    let n: u64 = len(s);
    let mut i: u64 = 0;

    while i < n
        invariant { i <= n && n == len(s) && n <= 1000000 }
        decreases { n - i }
    {
        let b0: u8 = s[i];
        if b0 <= 127 {
            i += 1;
        } else {
            if b0 >= 194 && b0 <= 223 {
                if i + 2 > n {
                    return false;
                }
                let b1: u8 = s[i + 1];
                if b1 < 128 || b1 > 191 {
                    return false;
                }
                i += 2;
            } else {
                if b0 >= 224 && b0 <= 239 {
                    if i + 3 > n {
                        return false;
                    }
                    let b1: u8 = s[i + 1];
                    let b2: u8 = s[i + 2];
                    if b0 == 224 && b1 < 160 {
                        return false;
                    }
                    if b0 == 237 && b1 > 159 {
                        return false;
                    }
                    if b1 < 128 || b1 > 191 || b2 < 128 || b2 > 191 {
                        return false;
                    }
                    i += 3;
                } else {
                    if b0 >= 240 && b0 <= 244 {
                        if i + 4 > n {
                            return false;
                        }
                        let b1: u8 = s[i + 1];
                        let b2: u8 = s[i + 2];
                        let b3: u8 = s[i + 3];
                        if b0 == 240 && b1 < 144 {
                            return false;
                        }
                        if b0 == 244 && b1 > 143 {
                            return false;
                        }
                        if b1 < 128 || b1 > 191 || b2 < 128 || b2 > 191 || b3 < 128 || b3 > 191 {
                            return false;
                        }
                        i += 4;
                    } else {
                        return false;
                    }
                }
            }
        }
    }

    true
}

@test utf8_rfc3629_security_vectors {
    // Valid ASCII, 2-byte UTF-8 ("é"), 3-byte Devanagari ("म"), and 4-byte emoji
    assert!(utf8_valid(b"Mangi Shanti"));
    assert!(utf8_valid(b"\xc3\xa9"));
    assert!(utf8_valid(b"\xe0\xa4\xae"));
    assert!(utf8_valid(b"\xf0\x9f\x9a\x80"));

    // Overlong encodings MUST fail (`0xC0 0xAF` '/' smuggling, `0xE0 0x80 0xAF`, `0xF0 0x80 0x80 0xAF`)
    assert!(!utf8_valid(b"\xc0\xaf"));
    assert!(!utf8_valid(b"\xe0\x80\xaf"));
    assert!(!utf8_valid(b"\xf0\x80\x80\xaf"));

    // UTF-16 lone surrogate U+D800 (`0xED 0xA0 0x80`) & > U+10FFFF (`0xF4 0x90 0x80 0x80`) MUST fail
    assert!(!utf8_valid(b"\xed\xa0\x80"));
    assert!(!utf8_valid(b"\xf4\x90\x80\x80"));

    // Truncated multi-byte trailer MUST return false without OOB panic
    assert!(!utf8_valid(b"\xe0\xa4"));
}
