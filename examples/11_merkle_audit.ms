// Flagship 11: Google Certificate Transparency (RFC 6962 / Trillian) Merkle Audit Proof Kernel
// Proves bounds-safe audit-path traversal (`used <= len(proof)`), zero shift/underflow UB,
// strict bounded depth (`steps <= 30` supporting 2^30 certificates), and root folding:
// - `@total`, `@never_panics`, `uses []`.

record MerkleEval {
    ok: bool,
    root_hash: u64,
    nodes_consumed: u64,
    invariant { nodes_consumed <= 30 }
}

@total
@never_panics
pub fn fold_merkle_pair(left: u64, right: u64) -> u64
    uses []
{
    let a: u64 = (left ^ 287454020) & 4294967295;
    let b: u64 = (right ^ 559038737) & 4294967295;
    let mixed: u64 = (a * 1140071481) + (b * 2654435761);
    mixed ^ (mixed >> 17)
}

@total
@never_panics
pub fn eval_ct_inclusion_proof(leaf_hash: u64, leaf_index: u64, tree_size: u64, proof_bytes: bytes) -> MerkleEval
    uses []
    requires { tree_size <= 1073741823 && len(proof_bytes) <= 240 && (len(proof_bytes) % 8) == 0 }
    ensures { result.nodes_consumed <= 30 }
{
    let plen: u64 = len(proof_bytes);
    if tree_size == 0 || leaf_index >= tree_size {
        return MerkleEval { ok: false, root_hash: 0, nodes_consumed: 0 };
    }

    let mut cur_hash: u64 = leaf_hash;
    let mut fn_idx: u64 = leaf_index;
    let mut sn: u64 = tree_size - 1;
    let mut used: u64 = 0;
    let mut pos: u64 = 0;
    let mut steps: u64 = 0;

    while sn > 0 && steps < 30
        invariant {
            steps <= 30
            && used <= steps
            && pos == used * 8
            && pos <= plen
            && plen == len(proof_bytes)
            && plen <= 240
            && fn_idx <= sn
            && sn <= 1073741823
        }
        decreases { 30 - steps }
    {
        let need_sib: bool = (fn_idx & 1) == 1 || fn_idx < sn;
        if need_sib {
            if pos + 8 > plen {
                return MerkleEval { ok: false, root_hash: 0, nodes_consumed: 0 };
            }
            let b0: u64 = proof_bytes[pos] as u64;
            let b1: u64 = proof_bytes[pos + 1] as u64;
            let b2: u64 = proof_bytes[pos + 2] as u64;
            let b3: u64 = proof_bytes[pos + 3] as u64;
            let b4: u64 = proof_bytes[pos + 4] as u64;
            let b5: u64 = proof_bytes[pos + 5] as u64;
            let b6: u64 = proof_bytes[pos + 6] as u64;
            let b7: u64 = proof_bytes[pos + 7] as u64;
            let sib: u64 = (b0 << 56) | (b1 << 48) | (b2 << 40) | (b3 << 32) | (b4 << 24) | (b5 << 16) | (b6 << 8) | b7;
            if (fn_idx & 1) == 1 {
                cur_hash = fold_merkle_pair(sib, cur_hash);
            } else {
                cur_hash = fold_merkle_pair(cur_hash, sib);
            }
            used += 1;
            pos += 8;
        }
        let next_fn: u64 = fn_idx >> 1;
        let next_sn: u64 = sn >> 1;
        if next_fn > next_sn {
            return MerkleEval { ok: false, root_hash: 0, nodes_consumed: 0 };
        }
        fn_idx = next_fn;
        sn = next_sn;
        steps += 1;
    }

    if sn != 0 || pos != plen {
        return MerkleEval { ok: false, root_hash: 0, nodes_consumed: 0 };
    }

    MerkleEval {
        ok: true,
        root_hash: cur_hash,
        nodes_consumed: used,
    }
}

@test ct_merkle_rfc6962_vectors {
    // Single-leaf CT log (`tree_size = 1`, `leaf = 0`, empty audit path)
    let solo = eval_ct_inclusion_proof(42, 0, 1, b"");
    assert!(solo.ok && solo.root_hash == 42 && solo.nodes_consumed == 0);

    // Invalid leaf index (`leaf >= tree_size`) rejected safely
    let bad_idx = eval_ct_inclusion_proof(42, 1, 1, b"");
    assert!(!bad_idx.ok);

    // Valid 2-leaf inclusion proof: leaf 0 (`11`) + sibling 1 (`22`) -> folded root matches fold(11, 22)
    let sib1 = b"\x00\x00\x00\x00\x00\x00\x00\x16";
    let two_ok = eval_ct_inclusion_proof(11, 0, 2, sib1);
    assert!(two_ok.ok && two_ok.nodes_consumed == 1 && two_ok.root_hash == fold_merkle_pair(11, 22));

    // Too-short proof rejected cleanly without OOB index
    let short = eval_ct_inclusion_proof(11, 0, 4, sib1);
    assert!(!short.ok);
}
