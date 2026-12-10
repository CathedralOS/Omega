//! AArch64 post-allocation `ldp`/`stp` load/store pairing and post-index
//! addressing (`ldr/str/ldp/stp ..., [base], #imm`) peephole passes.

use super::aarch64_decode::{
    MemAccess, MemLoc, RegMask, decode_aarch64, encode_ldp_stp, encode_post_index_pair,
    encode_post_index_single, gpr_or_sp, gpr_or_zr, match_add_sub_imm64,
    match_signed_offset_pair_op, match_single_mem_op, simd_reg,
};

const PAIR_WINDOW: usize = 8;
const POST_INDEX_WINDOW: usize = 8;

/// Conservative alias check between two memory locations in the same region
/// when the base register has not been modified between them.
pub(crate) fn may_alias_loc(a: MemLoc, b: MemLoc) -> bool {
    match (a, b) {
        (
            MemLoc::BaseOffset {
                base: b1,
                offset: o1,
                size: s1,
            },
            MemLoc::BaseOffset {
                base: b2,
                offset: o2,
                size: s2,
            },
        ) if b1 == b2 => {
            let a_start = i128::from(o1);
            let a_end = a_start + i128::from(s1);
            let b_start = i128::from(o2);
            let b_end = b_start + i128::from(s2);
            !(a_end <= b_start || b_end <= a_start)
        }
        _ => true,
    }
}

/// Run AArch64 `ldp`/`stp` pairing followed by post-index addressing folding
/// over one straight-line pure region of 32-bit AArch64 instructions.
///
/// Folded/elided instructions are replaced with `None`. Returns `true` if any
/// instruction was paired or folded.
pub(crate) fn optimize_aarch64_region(words: &mut [Option<u32>]) -> bool {
    let paired = pair_loads_and_stores(words);
    let folded = fold_post_index(words);
    paired || folded
}

fn pair_loads_and_stores(words: &mut [Option<u32>]) -> bool {
    let mut changed = false;
    let len = words.len();
    for i in 0..len {
        let Some(w1) = words[i] else {
            continue;
        };
        let Some(op1) = match_single_mem_op(w1) else {
            continue;
        };
        let Some(pair_class) = op1.class.pair_class() else {
            continue;
        };
        let stride = pair_class.stride_bytes();
        let base_mask = gpr_or_sp(op1.rn);
        let loc1 = MemLoc::BaseOffset {
            base: op1.rn as u8,
            offset: op1.offset,
            size: op1.class.size_bytes(),
        };
        let rt1_mask: RegMask = if op1.class.is_gpr() {
            gpr_or_zr(op1.rt)
        } else {
            simd_reg(op1.rt)
        };

        let limit = (i + 1 + PAIR_WINDOW).min(len);
        for j in (i + 1)..limit {
            let Some(w2) = words[j] else {
                continue;
            };
            let decoded_j = decode_aarch64(w2);
            if decoded_j.is_barrier {
                break;
            }
            if let Some(op2) = match_single_mem_op(w2)
                && op2.is_load == op1.is_load
                && op2.class == op1.class
                && op2.rn == op1.rn
            {
                let ordered = if op2.offset == op1.offset.saturating_add(stride) {
                    Some((op1.rt, op2.rt, op1.offset))
                } else if op1.offset == op2.offset.saturating_add(stride) {
                    Some((op2.rt, op1.rt, op2.offset))
                } else {
                    None
                };
                if let Some((rt_lo, rt_hi, base_offset)) = ordered {
                    // AArch64 architectural legality:
                    // - `ldp Rt, Rt, [...]` is CONSTRAINED UNPREDICTABLE.
                    // - If `op1` loads into its own GPR base register `rn`, `op2`
                    //   reads the updated `rn`, so they do not share a base value.
                    let legal = if op1.is_load {
                        rt_lo != rt_hi && !(op1.class.is_gpr() && op1.rt == op1.rn && op1.rn != 31)
                    } else {
                        true
                    };
                    if legal
                        && let Some(encoded) = encode_ldp_stp(
                            op1.is_load,
                            pair_class,
                            rt_lo,
                            rt_hi,
                            op1.rn,
                            base_offset,
                        )
                    {
                        let loc2 = MemLoc::BaseOffset {
                            base: op2.rn as u8,
                            offset: op2.offset,
                            size: op2.class.size_bytes(),
                        };
                        let rt2_mask: RegMask = if op2.class.is_gpr() {
                            gpr_or_zr(op2.rt)
                        } else {
                            simd_reg(op2.rt)
                        };
                        if can_move_earlier(
                            &words[i + 1..j],
                            op2.is_load,
                            base_mask,
                            rt2_mask,
                            loc2,
                        ) {
                            words[i] = Some(encoded);
                            words[j] = None;
                            changed = true;
                            break;
                        }
                        if !op1.is_load
                            && can_move_store_later(&words[i + 1..j], base_mask, rt1_mask, loc1)
                        {
                            words[i] = None;
                            words[j] = Some(encoded);
                            changed = true;
                            break;
                        }
                    }
                }
            }
            if (decoded_j.writes & base_mask) != 0 {
                break;
            }
        }
    }
    changed
}

/// Check whether moving a load or store at `j` earlier across `between` to `i`
/// preserves all register and memory dependencies.
fn can_move_earlier(
    between: &[Option<u32>],
    is_load: bool,
    base_mask: RegMask,
    rt_mask: RegMask,
    loc: MemLoc,
) -> bool {
    for &maybe_word in between {
        let Some(word) = maybe_word else {
            continue;
        };
        let d = decode_aarch64(word);
        if d.is_barrier {
            return false;
        }
        // Base register cannot be modified between `i` and `j`.
        if (d.writes & base_mask) != 0 {
            return false;
        }
        if is_load {
            // Moving a load earlier writes `rt` before `between`:
            // neither reads nor writes of `rt` are allowed in `between`.
            if ((d.reads | d.writes) & rt_mask) != 0 {
                return false;
            }
            // Cannot hoist a load across a potentially aliasing store.
            if let MemAccess::Store(store_loc) = d.mem
                && may_alias_loc(store_loc, loc)
            {
                return false;
            }
        } else {
            // Moving a store earlier reads `rt` before `between`:
            // `between` cannot overwrite `rt`.
            if (d.writes & rt_mask) != 0 {
                return false;
            }
            // Cannot hoist a store across any potentially aliasing load or store.
            match d.mem {
                MemAccess::Load(other) | MemAccess::Store(other) if may_alias_loc(other, loc) => {
                    return false;
                }
                _ => {}
            }
        }
    }
    true
}

/// Check whether moving a store at `i` later across `between` to `j` preserves
/// all register and memory dependencies.
fn can_move_store_later(
    between: &[Option<u32>],
    base_mask: RegMask,
    rt_mask: RegMask,
    loc: MemLoc,
) -> bool {
    for &maybe_word in between {
        let Some(word) = maybe_word else {
            continue;
        };
        let d = decode_aarch64(word);
        if d.is_barrier {
            return false;
        }
        if (d.writes & (base_mask | rt_mask)) != 0 {
            return false;
        }
        match d.mem {
            MemAccess::Load(other) | MemAccess::Store(other) if may_alias_loc(other, loc) => {
                return false;
            }
            _ => {}
        }
    }
    true
}

fn fold_post_index(words: &mut [Option<u32>]) -> bool {
    let mut changed = false;
    let len = words.len();
    for i in 0..len {
        let Some(w1) = words[i] else {
            continue;
        };

        enum Candidate {
            Single(super::aarch64_decode::SingleMemOp),
            Pair(super::aarch64_decode::PairMemOp),
        }

        let candidate = if let Some(op) = match_single_mem_op(w1)
            && op.offset == 0
            && op.rn != 31
        {
            if op.class.is_gpr() && op.rt == op.rn {
                continue;
            }
            Candidate::Single(op)
        } else if let Some(op) = match_signed_offset_pair_op(w1)
            && op.offset == 0
            && op.rn != 31
        {
            if op.class.is_gpr() && (op.rt1 == op.rn || op.rt2 == op.rn) {
                continue;
            }
            Candidate::Pair(op)
        } else {
            continue;
        };

        let base = match candidate {
            Candidate::Single(op) => op.rn,
            Candidate::Pair(op) => op.rn,
        };
        let base_mask = gpr_or_sp(base);

        let limit = (i + 1 + POST_INDEX_WINDOW).min(len);
        for j in (i + 1)..limit {
            let Some(w2) = words[j] else {
                continue;
            };
            if let Some(add) = match_add_sub_imm64(w2)
                && add.rd == base
                && add.rn == base
                && add.delta != 0
            {
                let encoded = match candidate {
                    Candidate::Single(op) => {
                        encode_post_index_single(op.is_load, op.class, op.rt, base, add.delta)
                    }
                    Candidate::Pair(op) => encode_post_index_pair(
                        op.is_load, op.class, op.rt1, op.rt2, base, add.delta,
                    ),
                };
                if let Some(word) = encoded {
                    words[i] = Some(word);
                    words[j] = None;
                    changed = true;
                }
                break;
            }
            let d = decode_aarch64(w2);
            if d.is_barrier || ((d.reads | d.writes) & base_mask) != 0 {
                break;
            }
        }
    }
    changed
}
