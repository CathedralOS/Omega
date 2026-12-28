// AArch64 post-allocation `ldp`/`stp` load/store pairing, post-index addressing
// folding (`ldr/str/ldp/stp ..., [base], #imm`), and consecutive post-index
// vector-stream pairing over straight-line pure regions.

use crate::post_alloc_opt::aarch64::decode::{
    MemAccess, MemLoc, PairRegClass, RegMask, decode_aarch64, encode_ldp_stp,
    encode_post_index_pair, encode_post_index_single, gpr_or_sp, gpr_or_zr, match_add_sub_imm64,
    match_signed_offset_pair_op, match_single_mem_op, simd_reg,
};

const PAIR_WINDOW: usize = 8;
const POST_INDEX_WINDOW: usize = 8;

/// Conservative alias check between two memory locations in the same region
/// when the base register has not been modified between them.
pub(crate) fn may_alias_loc(first: MemLoc, second: MemLoc) -> bool {
    match (first, second) {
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
        ) => {
            if b1 != b2 {
                return true;
            }
            let a_start = i128::from(o1);
            let a_end = a_start + i128::from(s1);
            let b_start = i128::from(o2);
            let b_end = b_start + i128::from(s2);
            !(a_end <= b_start || b_end <= a_start)
        }
        (MemLoc::Unknown, _) | (_, MemLoc::Unknown) => true,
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
    let streamed = pair_post_index_vectors(words);
    paired || folded || streamed
}

/// After pointer increments have folded, pair successive Q accesses in a stream.
/// Only elided words may separate them, so no memory or register use moves.
fn pair_post_index_vectors(words: &mut [Option<u32>]) -> bool {
    let mut changed = false;
    let mut previous = None;
    for index in 0..words.len() {
        let Some(word) = words[index] else { continue };
        let prior = previous.take();
        let is_load = match word & 0xffe0_0c00 {
            0x3cc0_0400 => true,
            0x3c80_0400 => false,
            _ => continue,
        };
        let base = (word >> 5) & 31;
        let rt = word & 31;
        // Keep SP writeback out of the fold, as in fold_post_index.
        if base == 31 {
            continue;
        }
        let delta = i64::from((word << 11) as i32 >> 23);
        if let Some((prior_index, first_load, first_base, first_rt)) = prior
            && first_load == is_load
            && first_base == base
            && (!is_load || first_rt != rt)
            && let Some(pair) =
                encode_post_index_pair(is_load, PairRegClass::Q, first_rt, rt, base, 16 + delta)
        {
            words[prior_index] = Some(pair);
            words[index] = None;
            changed = true;
        } else if delta == 16 {
            // The second access must start immediately after the first vector.
            previous = Some((index, is_load, base, rt));
        }
    }
    changed
}

fn pair_loads_and_stores(words: &mut [Option<u32>]) -> bool {
    let mut changed = false;
    let word_count = words.len();
    for first_index in 0..word_count {
        let Some(w1) = words[first_index] else {
            continue;
        };
        let Some(op1) = match_single_mem_op(w1) else {
            continue;
        };
        let Some(pair_class) = op1.class.pair_class() else {
            continue;
        };
        // If `op1` loads into its own GPR base register `rn`, any later `op2`
        // reads the updated `rn`, so it can never pair with `op1`.
        if op1.is_load && op1.class.is_gpr() && op1.rt == op1.rn && op1.rn != 31 {
            continue;
        }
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

        let limit = (first_index + 1 + PAIR_WINDOW).min(word_count);
        // Summarize intervening instructions `(i+1)..j` incrementally so candidate
        // legality checks never re-decode the window.
        let mut between_reads: RegMask = 0;
        let mut between_writes: RegMask = 0;
        let mut between_mems = [MemAccess::None; PAIR_WINDOW];
        let mut mem_count = 0usize;
        for second_index in (first_index + 1)..limit {
            let Some(w2) = words[second_index] else {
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
                    // `ldp Rt, Rt, [...]` is CONSTRAINED UNPREDICTABLE.
                    let legal = !op1.is_load || rt_lo != rt_hi;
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
                        let mems = &between_mems[..mem_count];
                        if can_move_earlier(
                            between_reads,
                            between_writes,
                            mems,
                            op2.is_load,
                            rt2_mask,
                            loc2,
                        ) {
                            words[first_index] = Some(encoded);
                            words[second_index] = None;
                            changed = true;
                            break;
                        }
                        if !op1.is_load
                            && can_move_store_later(between_writes, mems, rt1_mask, loc1)
                        {
                            words[first_index] = None;
                            words[second_index] = Some(encoded);
                            changed = true;
                            break;
                        }
                    }
                }
            }
            if (decoded_j.writes & base_mask) != 0 {
                break;
            }
            between_reads |= decoded_j.reads;
            between_writes |= decoded_j.writes;
            if !matches!(decoded_j.mem, MemAccess::None) && mem_count < PAIR_WINDOW {
                between_mems[mem_count] = decoded_j.mem;
                mem_count += 1;
            }
        }
    }
    changed
}

/// Check whether moving a load or store at `j` earlier across a barrier-free,
/// base-preserving window summarized by `(between_reads, between_writes, between_mems)`
/// preserves all register and memory dependencies.
fn can_move_earlier(
    between_reads: RegMask,
    between_writes: RegMask,
    between_mems: &[MemAccess],
    is_load: bool,
    rt_mask: RegMask,
    loc: MemLoc,
) -> bool {
    if is_load {
        // Moving a load earlier writes `rt` before `between`:
        // neither reads nor writes of `rt` are allowed in `between`.
        if ((between_reads | between_writes) & rt_mask) != 0 {
            return false;
        }
        // Cannot hoist a load across a potentially aliasing store or RMW.
        for &mem in between_mems {
            if let MemAccess::Store(store_loc) | MemAccess::ReadModifyWrite(store_loc) = mem
                && may_alias_loc(store_loc, loc)
            {
                return false;
            }
        }
    } else {
        // Moving a store earlier reads `rt` before `between`:
        // `between` cannot overwrite `rt`.
        if (between_writes & rt_mask) != 0 {
            return false;
        }
        // Cannot hoist a store across any potentially aliasing load, store, or RMW.
        for &mem in between_mems {
            match mem {
                MemAccess::Load(other)
                | MemAccess::Store(other)
                | MemAccess::ReadModifyWrite(other)
                    if may_alias_loc(other, loc) =>
                {
                    return false;
                }
                MemAccess::None
                | MemAccess::Load(_)
                | MemAccess::Store(_)
                | MemAccess::ReadModifyWrite(_) => {}
            }
        }
    }
    true
}

/// Check whether moving a store at `i` later across a barrier-free,
/// base-preserving window summarized by `(between_writes, between_mems)`
/// preserves all register and memory dependencies.
fn can_move_store_later(
    between_writes: RegMask,
    between_mems: &[MemAccess],
    rt_mask: RegMask,
    loc: MemLoc,
) -> bool {
    if (between_writes & rt_mask) != 0 {
        return false;
    }
    for &mem in between_mems {
        match mem {
            MemAccess::Load(other)
            | MemAccess::Store(other)
            | MemAccess::ReadModifyWrite(other)
                if may_alias_loc(other, loc) =>
            {
                return false;
            }
            MemAccess::None
            | MemAccess::Load(_)
            | MemAccess::Store(_)
            | MemAccess::ReadModifyWrite(_) => {}
        }
    }
    true
}

fn fold_post_index(words: &mut [Option<u32>]) -> bool {
    let mut changed = false;
    let len = words.len();
    for index in 0..len {
        let Some(w1) = words[index] else {
            continue;
        };

        enum Candidate {
            Single(crate::post_alloc_opt::aarch64::decode::SingleMemOp),
            Pair(crate::post_alloc_opt::aarch64::decode::PairMemOp),
        }

        let candidate = if let Some(mem_op) = match_single_mem_op(w1)
            && mem_op.offset == 0
            && mem_op.rn != 31
        {
            if mem_op.class.is_gpr() && mem_op.rt == mem_op.rn {
                continue;
            }
            Candidate::Single(mem_op)
        } else if let Some(mem_op) = match_signed_offset_pair_op(w1)
            && mem_op.offset == 0
            && mem_op.rn != 31
        {
            if mem_op.class.is_gpr() && (mem_op.rt1 == mem_op.rn || mem_op.rt2 == mem_op.rn) {
                continue;
            }
            Candidate::Pair(mem_op)
        } else {
            continue;
        };

        let base = match candidate {
            Candidate::Single(mem_op) => mem_op.rn,
            Candidate::Pair(mem_op) => mem_op.rn,
        };
        let base_mask = gpr_or_sp(base);

        let limit = (index + 1 + POST_INDEX_WINDOW).min(len);
        for next_index in (index + 1)..limit {
            let Some(w2) = words[next_index] else {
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
                    words[index] = Some(word);
                    words[next_index] = None;
                    changed = true;
                }
                break;
            }
            let decoded = decode_aarch64(w2);
            if decoded.is_barrier || ((decoded.reads | decoded.writes) & base_mask) != 0 {
                break;
            }
        }
    }
    changed
}

#[cfg(test)]
mod stream_tests {
    use super::*;

    #[test]
    fn folds_two_vector_loads_and_their_pointer_updates() {
        // ldr q0,[x0]; add x0,x0,#16; ldr q1,[x0]; add x0,x0,#16
        let mut words = [0x3dc0_0000, 0x9100_4000, 0x3dc0_0001, 0x9100_4000].map(Some);
        let mut before = words;
        assert!(!pair_loads_and_stores(&mut before));
        assert!(fold_post_index(&mut before));
        assert_eq!(before, [Some(0x3cc1_0400), None, Some(0x3cc1_0401), None]);
        assert!(optimize_aarch64_region(&mut words));
        assert_eq!(words, [Some(0xacc1_0400), None, None, None]); // ldp q0,q1,[x0],#32
    }

    #[test]
    fn pairs_duplicate_store_sources_and_signed_writeback() {
        // str q2,[x3],#16 followed by str q2,[x3],#delta
        for (second, pair) in [
            (0x3c90_0462, 0xacb8_8862), // -256 + 16 = -240
            (0x3c8f_0462, 0xac88_0862), // 240 + 16 = 256
            (0x3c9f_0462, 0xac80_0862), // -16 + 16 = 0
        ] {
            let mut words = [Some(0x3c81_0462), Some(second)];
            assert!(optimize_aarch64_region(&mut words));
            assert_eq!(words, [Some(pair), None]);
        }
    }

    #[test]
    fn rejects_incompatible_vector_accesses_and_intervening_operations() {
        for (first, second) in [
            (0x3cc1_0400, 0x3cc1_0400), // overlapping load destinations
            (0x3cc1_0400, 0x3c81_0401), // mixed load and store
            (0x3cc1_0400, 0x3cc1_0421), // different base
            (0x3cc1_07e0, 0x3cc1_07e1), // stack pointer
            (0x3cc0_8400, 0x3cc1_0401), // overlapping addresses
            (0x3cc1_0400, 0x3ccf_f401), // combined delta 271 is not scaled
            (0x3cc1_0400, 0x3cc1_0c01), // pre-index second load
        ] {
            let before = [first, second].map(Some);
            let mut words = before;
            assert!(!optimize_aarch64_region(&mut words));
            assert_eq!(words, before);
        }
        for between in [0x3d80_0002, 0x9100_0400, 0xd503_3bbf] {
            let before = [0x3cc1_0400, between, 0x3cc1_0401].map(Some);
            let mut words = before;
            assert!(!optimize_aarch64_region(&mut words));
            assert_eq!(words, before);
        }
    }

    #[test]
    fn word_and_float_pairs_fold_and_skip_self_overwriting_base_load() {
        // ldr w1,[x3,#0]; ldr w2,[x3,#4]; add x3,x3,#8 -> ldp w1,w2,[x3],#8
        let mut w_words = [0xb940_0061, 0xb940_0462, 0x9100_2063].map(Some);
        assert!(optimize_aarch64_region(&mut w_words));
        assert_eq!(w_words, [Some(0x28c1_0861), None, None]);

        // str s2,[x3,#4]; str s1,[x3,#0]; add x3,x3,#8 -> stp s1,s2,[x3],#8
        let mut s_words = [0xbd00_0462, 0xbd00_0061, 0x9100_2063].map(Some);
        assert!(optimize_aarch64_region(&mut s_words));
        assert_eq!(s_words, [Some(0x2c81_0861), None, None]);

        // ldr w3,[x3,#0]; ldr w2,[x3,#4] overwrites X3 base -> must not pair.
        let before = [0xb940_0063, 0xb940_0462].map(Some);
        let mut self_base = before;
        assert!(!optimize_aarch64_region(&mut self_base));
        assert_eq!(self_base, before);
    }
}
