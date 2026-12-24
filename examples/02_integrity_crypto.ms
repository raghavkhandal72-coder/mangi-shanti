// Flagship 02: Verified Integrity & Modular Field Math Kernel
// BoringSSL / Fiat-Crypto style proof-carrying arithmetic:
// - Proves intermediate sums stay strictly inside `u32` and outputs satisfy exact modulo bounds.

const MOD_ADLER: u32 = 65521;

@total
@never_panics
pub fn adler32(data: bytes) -> u32
    uses []
    requires { len(data) <= 1000000 }
    ensures { result <= 4293984240 }
{
    let mut s1: u32 = 1;
    let mut s2: u32 = 0;
    let n: u64 = len(data);
    let mut i: u64 = 0;

    while i < n
        invariant { i <= n && n == len(data) && n <= 1000000 && s1 < 65521 && s2 < 65521 }
        decreases { n - i }
    {
        let byte: u32 = data[i] as u32;
        s1 = (s1 + byte) % MOD_ADLER;
        s2 = (s2 + s1) % MOD_ADLER;
        i += 1;
    }

    s2 * 65536 + s1
}

@total
@never_panics
pub fn gs1_mod10_digest(digits: bytes) -> u8
    uses []
    requires { len(digits) <= 32 }
    ensures { result < 10 }
{
    let n: u64 = len(digits);
    let mut weight: u8 = 1;
    if (n % 2) != 0 {
        weight = 3;
    }
    let mut sum: u8 = 0;
    let mut i: u64 = 0;

    while i < n
        invariant {
            i <= n
            && n == len(digits)
            && n <= 32
            && weight >= 1
            && weight <= 3
            && sum < 10
        }
        decreases { n - i }
    {
        let d: u8 = digits[i] % 10;
        let next: u8 = sum + weight * d;
        sum = next % 10;
        weight = 4 - weight;
        i += 1;
    }

    (10 - sum) % 10
}

@test verify_rfc1950_and_gs1 {
    // Official RFC 1950 test vector: Adler32("Wikipedia") == 0x11E60398 == 300286872
    assert!(adler32(b"Wikipedia") == 300286872);
    assert!(adler32(b"") == 1);

    // India GS1-13 prefix 890123456789 -> check digit 0
    let gs1_in: [u8; 12] = [8, 9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9];
    assert!(gs1_mod10_digest(&gs1_in) == 0);
}
