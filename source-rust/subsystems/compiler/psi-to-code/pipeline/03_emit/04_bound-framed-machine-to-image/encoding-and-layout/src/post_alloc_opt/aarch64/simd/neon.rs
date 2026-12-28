//! Replace a packed shift followed by an integer add with SSRA or USRA.
//! The accumulator must already occupy the result register. Dropping the
//! shift also requires proving that no continuation observes its temporary.
use crate::post_alloc_opt::aarch64::decode::{decode_aarch64, read_u32_le, simd_reg};
use crate::post_alloc_opt::spill_reload::SuccessorGraph;
use crate::post_alloc_opt::{ForeignSiteSet, is_region_eligible};
use machine_code::FunctionFragment;
use machine_code::{
    FunctionFragmentBlockSpan as Block, FunctionFragmentControlProvenance as Control,
};
use selected_instructions::SelectedProgramContracts;
use target::Architecture;

const REG: u32 = 31;

// Returns the 2-bit NEON lane width (`0 = 16B`, `1 = 8H`, `2 = 4S`, `3 = 2D`)
// encoded by `immh` in bits `[22:19]` of a 128-bit shift-by-immediate word.
fn shift_imm_size(word: u32) -> Option<u32> {
    let immh = (word >> 19) & 0xf;
    (immh != 0).then(|| 31 - immh.leading_zeros())
}

fn is_vec_shr_imm(word: u32) -> Option<u32> {
    // Q=1, non-rounding SSHR (`0x4f00_0400`) or USHR (`0x6f00_0400`).
    (word & 0xdf80_fc00 == 0x4f00_0400)
        .then(|| shift_imm_size(word))
        .flatten()
}

fn is_vec_shl_imm(word: u32) -> bool {
    word & 0xff80_fc00 == 0x4f00_5400 && shift_imm_size(word).is_some()
}

fn accumulate(shift: u32, add: u32) -> Option<u32> {
    let size = is_vec_shr_imm(shift)?;
    if add & 0xffe0_fc00 != (0x4e20_8400 | (size << 22)) {
        return None;
    }
    let temporary_register = shift & REG;
    let destination = add & REG;
    let left = (add >> 5) & REG;
    let right = (add >> 16) & REG;
    if temporary_register == destination
        || !((left == temporary_register && right == destination)
            || (right == temporary_register && left == destination))
    {
        return None;
    }
    // Same signedness, lane width, encoded count and source as the shift.
    Some((shift & !REG) | 0x1000 | destination)
}

// A plain AAPCS64 procedure with no result may discard a caller-saved
// vector on RET. Private assembly contracts and vector results are excluded.
pub(in crate::post_alloc_opt) fn return_scratch(
    fragment: &FunctionFragment,
    contracts: Option<&SelectedProgramContracts>,
) -> u32 {
    let mut disposable = 0u32;
    if let Some(abi) = contracts.and_then(|contracts| contracts.function_abi(fragment.machine))
        && abi.call_plan.policy.is_aapcs64()
        && abi.call_plan.result.is_none()
        && !abi.assembly_verbatim
        && abi.assembly_return.is_none()
        && abi.assembly_hardware_entry.is_none()
        && abi.assembly_register_versions.is_empty()
    {
        for &register in abi.call_plan.ordinary_clobbers.as_slice() {
            if let calling_conventions::MachineRegister::Aarch64V(n @ (0..=7 | 16..=31)) = register
            {
                disposable |= 1 << n;
            }
        }
    }
    disposable
}

pub(in crate::post_alloc_opt) fn fold_shift_add(
    fragment: &mut FunctionFragment,
    edges: &SuccessorGraph,
    contracts: Option<&SelectedProgramContracts>,
) -> bool {
    let disposable = return_scratch(fragment, contracts);
    let blocks = &mut fragment.blocks;
    let mut changed = false;
    let mut sites = ForeignSiteSet::default();
    for block_index in 0..blocks.len() {
        let mut checked_sites = false;
        for row_index in 1..blocks[block_index].instructions.len() {
            let rows = &blocks[block_index].instructions;
            let Some(shift) = read_u32_le(&rows[row_index - 1].bytes) else {
                continue;
            };
            // Q=1, non-rounding SSHR/USHR across all 128-bit lane widths (16B/8H/4S/2D).
            let Some(size) = is_vec_shr_imm(shift) else {
                continue;
            };
            let Some(fused) =
                read_u32_le(&rows[row_index].bytes).and_then(|add| accumulate(shift, add))
            else {
                continue;
            };
            if !checked_sites {
                sites.populate_from_rows(rows);
                checked_sites = true;
            }
            let temporary_register = shift & REG;
            if !is_region_eligible(&rows[row_index - 1], Architecture::Aarch64, &sites)
                || !is_region_eligible(&rows[row_index], Architecture::Aarch64, &sites)
                || !unused(
                    blocks,
                    edges,
                    block_index,
                    row_index + 1,
                    temporary_register,
                    disposable & (1 << temporary_register) != 0,
                )
            {
                continue;
            }
            // (a + (x >> k)) - b = (a - b) + (x >> k) for
            // wrapping lanes. Start the subtraction alongside the multiply.
            let accumulator = fused & REG;
            let matching_sub = 0x6e20_8400 | (size << 22);
            if let Some(next) = rows.get(row_index + 1)
                && is_region_eligible(next, Architecture::Aarch64, &sites)
                && let Some(sub) = read_u32_le(&next.bytes)
                && sub & 0xffe0_fc00 == matching_sub
                && (sub >> 5) & REG == accumulator
                && (sub >> 16) & REG != accumulator
                && (sub & REG) != (fused >> 5) & REG
                && (sub & REG == accumulator
                    || unused(
                        blocks,
                        edges,
                        block_index,
                        row_index + 2,
                        accumulator,
                        disposable & (1 << accumulator) != 0,
                    ))
            {
                let rows = &mut blocks[block_index].instructions;
                rows[row_index - 1].bytes.clear();
                rows[row_index].bytes.copy_from_slice(&sub.to_le_bytes());
                rows[row_index + 1]
                    .bytes
                    .copy_from_slice(&((fused & !REG) | (sub & REG)).to_le_bytes());
                changed = true;
                continue;
            }
            let rows = &mut blocks[block_index].instructions;
            rows[row_index - 1].bytes.clear();
            rows[row_index].bytes.copy_from_slice(&fused.to_le_bytes());
            changed = true;
        }
    }
    changed
}

// Follow all paths until a full overwrite or a permitted exit. Visit a block
// from its beginning once, even on a backedge to the original partial block.
// The fixed worklist bounds both scanning and storage on large graphs.
pub(in crate::post_alloc_opt) fn unused(
    blocks: &[Block],
    edges: &SuccessorGraph,
    block_index: usize,
    start: usize,
    temporary_register: u32,
    discard_on_return: bool,
) -> bool {
    let mut pending = [0_u32; 32];
    let (mut cursor, mut count) = (0, 0);
    let mut budget = 128_usize;
    let mut current = (block_index, start);
    loop {
        let (block, offset) = current;
        let rows = &blocks[block].instructions[offset..];
        let mut killed = false;
        for (row_index, row) in rows.iter().enumerate() {
            if budget == 0 {
                return false;
            }
            budget -= 1;
            if matches!(row.control, Control::Return { .. }) {
                if !discard_on_return
                    || row_index + 1 != rows.len()
                    || row.bytes.as_slice() != 0xd65f_03c0u32.to_le_bytes()
                {
                    return false;
                }
                killed = true;
                break;
            }
            if row.internal_machine_fixup.is_some()
                || row.normalized_foreign_call_fixup.is_some()
                || row.image_address_fixup.is_some()
                || row.alternative.family.is_external_effect_barrier()
            {
                return false;
            }
            if row.branch.is_some()
                && matches!(
                    row.control,
                    Control::None | Control::Jump { .. } | Control::ConditionalBranch { .. }
                )
            {
                if row_index + 1 != rows.len() {
                    return false;
                }
                break;
            }
            if !matches!(row.control, Control::None) {
                return false;
            }
            if row.bytes.is_empty() {
                continue;
            }
            let (words, tail) = row.bytes.as_chunks::<4>();
            if !tail.is_empty() {
                return false;
            }
            for &bytes in words {
                match ends_lifetime(u32::from_le_bytes(bytes), temporary_register) {
                    Some(false) => return false,
                    Some(true) => {
                        killed = true;
                        break;
                    }
                    None => {}
                }
            }
            if killed {
                break;
            }
        }
        if !killed {
            let next = edges.of(block);
            if next.is_empty() {
                return false;
            }
            for &target in next {
                if !pending[..count].contains(&target) {
                    if count == pending.len() {
                        return false;
                    }
                    pending[count] = target;
                    count += 1;
                }
            }
        }
        if cursor == count {
            return true;
        }
        current = (pending[cursor] as usize, 0);
        cursor += 1;
    }
}

fn next_non_empty_row(
    rows: &[machine_code::FunctionFragmentInstructionSpan],
    start: usize,
) -> Option<usize> {
    (start..rows.len()).find(|&row_index| !rows[row_index].bytes.is_empty())
}

fn match_vec_ushr_4s(word: u32) -> Option<(u32, u32, u32)> {
    if (word & 0xffe0_fc00) != 0x6f20_0400 {
        return None;
    }
    let imm = (word >> 16) & 0x3f;
    if !(33..=63).contains(&imm) {
        return None;
    }
    let destination = word & REG;
    let source = (word >> 5) & REG;
    Some((destination, source, imm))
}

fn match_vec_shl_4s(word: u32) -> Option<(u32, u32, u32)> {
    if (word & 0xffe0_fc00) != 0x4f20_5400 {
        return None;
    }
    let imm = (word >> 16) & 0x3f;
    if !(33..=63).contains(&imm) {
        return None;
    }
    let destination = word & REG;
    let source = (word >> 5) & REG;
    Some((destination, source, imm))
}

fn match_vec_orr_16b(word: u32) -> Option<(u32, u32, u32)> {
    if (word & 0xffe0_fc00) != 0x4ea0_1c00 {
        return None;
    }
    let destination = word & REG;
    let left = (word >> 5) & REG;
    let right = (word >> 16) & REG;
    Some((destination, left, right))
}

fn match_ins_lane_s(word: u32) -> Option<(u32, u32, u32, u32)> {
    if (word & 0xffe0_8400) != 0x6e00_0400 {
        return None;
    }
    let destination = word & REG;
    let source = (word >> 5) & REG;
    let dst_lane = (word >> 19) & 3;
    let src_lane = (word >> 13) & 3;
    // Ensure remaining imm5/imm4 bits encode exact 32-bit `.S` lane move.
    if word != (0x6e04_0400 | (dst_lane << 19) | (src_lane << 13) | (source << 5) | destination) {
        return None;
    }
    Some((destination, source, dst_lane, src_lane))
}

/// Fuse 128-bit NEON 32-bit lane rotates (`ushr.4s + shl.4s + orr.16b` ->
/// single `rev32.8h` for rotate-by-16, or `ushr.4s + sli.4s` for other counts)
/// and 4-lane cyclic rotations (`4x ins Vd.s[lane], Vn.s[(lane + r) & 3]` ->
/// single `ext Vd.16b, Vn.16b, Vn.16b, #(4 * r)`).
pub(in crate::post_alloc_opt) fn fold_vec_rotates_and_lane_ext(
    fragment: &mut FunctionFragment,
    edges: &SuccessorGraph,
    contracts: Option<&SelectedProgramContracts>,
) -> bool {
    let disposable = return_scratch(fragment, contracts);
    let blocks = &mut fragment.blocks;
    let mut changed = false;
    let mut sites = ForeignSiteSet::default();
    for block_index in 0..blocks.len() {
        let mut checked_sites = false;
        let row_len = blocks[block_index].instructions.len();
        let mut row_index = 0usize;
        while row_index < row_len {
            let rows = &blocks[block_index].instructions;
            let Some(first_word) = read_u32_le(&rows[row_index].bytes) else {
                row_index += 1;
                continue;
            };
            // Pattern 2: `4x ins Vd.s[lane], Vn.s[(lane + rot) & 3]` -> `ext`.
            if let Some((dst_reg, src_reg, 0, src_lane0)) = match_ins_lane_s(first_word)
                && dst_reg != src_reg
                && (1..=3).contains(&src_lane0)
                && let Some(row1) = next_non_empty_row(rows, row_index + 1)
                && let Some(row2) = next_non_empty_row(rows, row1 + 1)
                && let Some(row3) = next_non_empty_row(rows, row2 + 1)
                && let Some(word1) = read_u32_le(&rows[row1].bytes)
                && let Some(word2) = read_u32_le(&rows[row2].bytes)
                && let Some(word3) = read_u32_le(&rows[row3].bytes)
                && match_ins_lane_s(word1) == Some((dst_reg, src_reg, 1, (1 + src_lane0) & 3))
                && match_ins_lane_s(word2) == Some((dst_reg, src_reg, 2, (2 + src_lane0) & 3))
                && match_ins_lane_s(word3) == Some((dst_reg, src_reg, 3, (3 + src_lane0) & 3))
            {
                if !checked_sites {
                    sites.populate_from_rows(rows);
                    checked_sites = true;
                }
                if is_region_eligible(&rows[row_index], Architecture::Aarch64, &sites)
                    && is_region_eligible(&rows[row1], Architecture::Aarch64, &sites)
                    && is_region_eligible(&rows[row2], Architecture::Aarch64, &sites)
                    && is_region_eligible(&rows[row3], Architecture::Aarch64, &sites)
                {
                    let imm4 = src_lane0 * 4;
                    let ext_word =
                        0x6e00_0000 | (src_reg << 16) | (imm4 << 11) | (src_reg << 5) | dst_reg;
                    let rows_mut = &mut blocks[block_index].instructions;
                    rows_mut[row_index]
                        .bytes
                        .copy_from_slice(&ext_word.to_le_bytes());
                    rows_mut[row1].bytes.clear();
                    rows_mut[row2].bytes.clear();
                    rows_mut[row3].bytes.clear();
                    changed = true;
                    row_index = row3 + 1;
                    continue;
                }
            }
            // Pattern 1: `ushr.4s + shl.4s + orr.16b` (either shift order).
            let pair_match = if let Some((dst1, src1, imm1)) = match_vec_ushr_4s(first_word) {
                next_non_empty_row(rows, row_index + 1).and_then(|row1| {
                    let second_word = read_u32_le(&rows[row1].bytes)?;
                    let (dst2, src2, imm2) = match_vec_shl_4s(second_word)?;
                    if src1 == src2 && imm1 == imm2 && dst1 != src1 && dst1 != dst2 {
                        Some((row1, dst1, dst2, src1, imm1))
                    } else {
                        None
                    }
                })
            } else if let Some((dst1, src1, imm1)) = match_vec_shl_4s(first_word) {
                next_non_empty_row(rows, row_index + 1).and_then(|row1| {
                    let second_word = read_u32_le(&rows[row1].bytes)?;
                    let (dst2, src2, imm2) = match_vec_ushr_4s(second_word)?;
                    if src1 == src2 && imm1 == imm2 && dst1 != src1 && dst1 != dst2 {
                        Some((row1, dst1, dst2, src1, imm1))
                    } else {
                        None
                    }
                })
            } else {
                None
            };
            if let Some((row1, dst1, dst2, src_reg, imm)) = pair_match
                && let Some(row2) = next_non_empty_row(rows, row1 + 1)
                && let Some(orr_word) = read_u32_le(&rows[row2].bytes)
                && let Some((out_reg, left, right)) = match_vec_orr_16b(orr_word)
                && ((left == dst1 && right == dst2) || (left == dst2 && right == dst1))
            {
                if !checked_sites {
                    sites.populate_from_rows(rows);
                    checked_sites = true;
                }
                let is_rev32 = imm == 0x30;
                if (is_rev32 || out_reg != src_reg)
                    && is_region_eligible(&rows[row_index], Architecture::Aarch64, &sites)
                    && is_region_eligible(&rows[row1], Architecture::Aarch64, &sites)
                    && is_region_eligible(&rows[row2], Architecture::Aarch64, &sites)
                {
                    let temps_dead = [dst1, dst2].into_iter().all(|temporary_register| {
                        temporary_register == out_reg
                            || unused(
                                blocks,
                                edges,
                                block_index,
                                row2 + 1,
                                temporary_register,
                                disposable & (1 << temporary_register) != 0,
                            )
                    });
                    if temps_dead {
                        let rows_mut = &mut blocks[block_index].instructions;
                        if is_rev32 {
                            let rev32_word = 0x6e60_0800 | (src_reg << 5) | out_reg;
                            rows_mut[row_index].bytes.clear();
                            rows_mut[row1].bytes.clear();
                            rows_mut[row2]
                                .bytes
                                .copy_from_slice(&rev32_word.to_le_bytes());
                        } else {
                            let ushr_word = 0x6f00_0400 | (imm << 16) | (src_reg << 5) | out_reg;
                            let sli_word = 0x6f00_5400 | (imm << 16) | (src_reg << 5) | out_reg;
                            rows_mut[row_index]
                                .bytes
                                .copy_from_slice(&ushr_word.to_le_bytes());
                            rows_mut[row1]
                                .bytes
                                .copy_from_slice(&sli_word.to_le_bytes());
                            rows_mut[row2].bytes.clear();
                        }
                        changed = true;
                        row_index = row2 + 1;
                        continue;
                    }
                }
            }
            row_index += 1;
        }
    }
    changed
}

// Some(true) proves a full overwrite. None means this word can be skipped.
fn ends_lifetime(word: u32, temporary_register: u32) -> Option<bool> {
    let destination = word & REG;
    let source = (word >> 5) & REG;
    // FMOV Dd, Xn clears the high half. INS Vd.D[1], Xn preserves the low half.
    let transfer = word & 0xffff_fc00;
    if matches!(transfer, 0x9e66_0000 | 0x4e18_3c00) {
        return (source == temporary_register).then_some(false);
    }
    if matches!(transfer, 0x9e67_0000 | 0x4e18_1c00) {
        return (destination == temporary_register).then_some(transfer == 0x9e67_0000);
    }
    // `rev32 Vd.8h, Vn.8h` reads Vn and fully overwrites Vd.
    if (word & 0xffff_fc00) == 0x6e60_0800 {
        return if source == temporary_register {
            Some(false)
        } else {
            (destination == temporary_register).then_some(true)
        };
    }
    // `ext Vd.16b, Vn.16b, Vm.16b, #imm4` reads Vn and Vm and fully overwrites Vd.
    if (word & 0xffe0_8400) == 0x6e00_0000 {
        let rhs = (word >> 16) & REG;
        return if source == temporary_register || rhs == temporary_register {
            Some(false)
        } else {
            (destination == temporary_register).then_some(true)
        };
    }
    // `sli`/`sri` (Q=1) read both Vn and Vd.
    if (word & 0xff80_ec00) == 0x6f00_4400 && shift_imm_size(word).is_some() {
        return (source == temporary_register || destination == temporary_register)
            .then_some(false);
    }
    if is_vec_shr_imm(word).is_some() || is_vec_shl_imm(word) {
        return if source == temporary_register {
            Some(false)
        } else {
            (destination == temporary_register).then_some(true)
        };
    }
    // Write-only 128-bit bitwise three-same (`orr`/`eor`/`and`/`bic .16b`).
    if matches!(
        word & 0xffe0_fc00,
        0x4ea0_1c00 | 0x6e20_1c00 | 0x4e20_1c00 | 0x4e60_1c00
    ) {
        let rhs = (word >> 16) & REG;
        return if source == temporary_register || rhs == temporary_register {
            Some(false)
        } else {
            (destination == temporary_register).then_some(true)
        };
    }
    // Only plain 128-bit vector add/sub (16B/8H/4S/2D) and mul (16B/8H/4S) have a
    // write-only destination here. Other three-same forms can accumulate into the old destination.
    let is_write_only_add_sub = word & 0xdf20_fc00 == 0x4e20_8400;
    let is_write_only_mul = word & 0xff20_fc00 == 0x4e20_9c00 && ((word >> 22) & 3) != 3;
    if word & 0x9f20_0400 == 0x0e20_0400 && !(is_write_only_add_sub || is_write_only_mul) {
        return Some(false);
    }
    let decoded = decode_aarch64(word);
    let mask = simd_reg(temporary_register);
    if decoded.is_barrier || decoded.reads & mask != 0 {
        return Some(false);
    }
    (decoded.writes & mask != 0).then_some(true)
}

#[cfg(test)]
mod tests {
    use super::{accumulate, ends_lifetime, fold_vec_rotates_and_lane_ext};

    #[test]
    fn accumulates_ssra_and_usra_across_all_128bit_lane_widths() {
        // 16B: sshr v1.16b, v2.16b, #3 + add v0.16b, v0.16b, v1.16b -> ssra v0.16b, v2.16b, #3
        assert_eq!(accumulate(0x4f0d_0441, 0x4e21_8400), Some(0x4f0d_1440));
        // 8H: ushr v1.8h, v2.8h, #5 + add v0.8h, v0.8h, v1.8h -> usra v0.8h, v2.8h, #5
        assert_eq!(accumulate(0x6f1b_0441, 0x4e61_8400), Some(0x6f1b_1440));
        // 4S: sshr v1.4s, v2.4s, #7 + add v0.4s, v0.4s, v1.4s -> ssra v0.4s, v2.4s, #7
        assert_eq!(accumulate(0x4f39_0441, 0x4ea1_8400), Some(0x4f39_1440));
        // 2D: ushr v1.2d, v2.2d, #13 + add v0.2d, v0.2d, v1.2d -> usra v0.2d, v2.2d, #13
        assert_eq!(accumulate(0x6f73_0441, 0x4ee1_8400), Some(0x6f73_1440));
        // Commuted ADD operands still fold.
        assert_eq!(accumulate(0x6f73_0441, 0x4ee0_8420), Some(0x6f73_1440));
        // Mismatched lane widths must be rejected.
        assert_eq!(accumulate(0x4f39_0441, 0x4e61_8400), None);
        assert_eq!(accumulate(0x6f73_0441, 0x4ea1_8400), None);
    }

    #[test]
    fn ends_lifetime_recognizes_all_128bit_shift_and_write_only_three_same_widths() {
        // shl v1.2d, v2.2d, #13 overwrites v1 without reading v1.
        assert_eq!(ends_lifetime(0x4f4d_5441, 1), Some(true));
        // shl v1.16b, v2.16b, #3 reads v2.
        assert_eq!(ends_lifetime(0x4f0b_5441, 2), Some(false));
        // add.2d / sub.16b overwrite v0 without accumulating.
        assert_eq!(ends_lifetime(0x4ee3_8440, 0), Some(true));
        assert_eq!(ends_lifetime(0x6e23_8440, 0), Some(true));
        // eor/orr/and/bic.16b overwrite destination without reading old destination.
        assert_eq!(ends_lifetime(0x6e20_1c64, 4), Some(true));
        assert_eq!(ends_lifetime(0x4ea4_1c43, 3), Some(true));
        assert_eq!(ends_lifetime(0x4ea4_1c63, 3), Some(false));
        assert_eq!(ends_lifetime(0x4e20_1c64, 0), Some(false));
        // rev32.8h, ext.16b, and sli.4s preserve exact read/write semantics.
        assert_eq!(ends_lifetime(0x6e60_0883, 3), Some(true));
        assert_eq!(ends_lifetime(0x6e60_0883, 4), Some(false));
        assert_eq!(ends_lifetime(0x6e02_2041, 1), Some(true));
        assert_eq!(ends_lifetime(0x6e02_2041, 2), Some(false));
        assert_eq!(ends_lifetime(0x6f34_5481, 1), Some(false));
        assert_eq!(ends_lifetime(0x6f34_5481, 4), Some(false));
        assert_eq!(ends_lifetime(0x6f34_5481, 3), None);
        // mla.4s (accumulating three-same) must fail closed as Some(false).
        assert_eq!(ends_lifetime(0x4ea3_9440, 0), Some(false));
    }

    #[test]
    fn folds_neon_rev32_ushr_sli_and_lane_ext_and_rejects_live_temp() {
        use super::{Block, Control, FunctionFragment};
        use selected_instructions::SelectedBlockId;
        use semantic_vocabulary::MachineId;

        let make_inst = |id, word: u32| {
            crate::post_alloc_opt::tests::make_row(
                id,
                u64::from(id * 4),
                word.to_le_bytes().to_vec(),
                Control::None,
            )
        };
        let make_frag = |words: &[u32]| {
            let instructions: Vec<_> = words
                .iter()
                .enumerate()
                .map(|(index, &word)| make_inst(index as u32, word))
                .collect();
            let byte_count = (words.len() * 4) as u64;
            FunctionFragment {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                byte_count,
                bytes: words.iter().flat_map(|word| word.to_le_bytes()).collect(),
                blocks: vec![Block {
                    block: SelectedBlockId(0),
                    offset: 0,
                    byte_count,
                    instructions,
                }],
            }
        };

        // rev32: ushr v3.4s, v4.4s, #16; shl v4.4s, v4.4s, #16; orr v3.16b, v3.16b, v4.16b; eor v4.16b, v1.16b, v2.16b
        let mut rev_frag = make_frag(&[0x6f30_0483, 0x4f30_5484, 0x4ea4_1c63, 0x6e22_1c24]);
        let edges = crate::post_alloc_opt::spill_reload::build_successors(&rev_frag).unwrap();
        assert!(fold_vec_rotates_and_lane_ext(&mut rev_frag, &edges, None));
        assert!(rev_frag.blocks[0].instructions[0].bytes.is_empty());
        assert!(rev_frag.blocks[0].instructions[1].bytes.is_empty());
        assert_eq!(
            rev_frag.blocks[0].instructions[2].bytes.as_slice(),
            0x6e60_0883_u32.to_le_bytes()
        );

        // ushr+sli: ushr v1.4s, v4.4s, #12; shl v4.4s, v4.4s, #20; orr v1.16b, v1.16b, v4.16b; eor v4.16b, v0.16b, v2.16b
        let mut sli_frag = make_frag(&[0x6f34_0481, 0x4f34_5484, 0x4ea4_1c21, 0x6e22_1c04]);
        let edges = crate::post_alloc_opt::spill_reload::build_successors(&sli_frag).unwrap();
        assert!(fold_vec_rotates_and_lane_ext(&mut sli_frag, &edges, None));
        assert_eq!(
            sli_frag.blocks[0].instructions[0].bytes.as_slice(),
            0x6f34_0481_u32.to_le_bytes()
        );
        assert_eq!(
            sli_frag.blocks[0].instructions[1].bytes.as_slice(),
            0x6f34_5481_u32.to_le_bytes()
        );
        assert!(sli_frag.blocks[0].instructions[2].bytes.is_empty());

        // Live temp rejected: v4 is read by subsequent instruction instead of overwritten.
        let mut live_frag = make_frag(&[0x6f34_0481, 0x4f34_5484, 0x4ea4_1c21, 0x6e24_1c00]);
        let edges = crate::post_alloc_opt::spill_reload::build_successors(&live_frag).unwrap();
        assert!(!fold_vec_rotates_and_lane_ext(&mut live_frag, &edges, None));

        // 4x ins -> ext: mov v1.s[0..3], v2.s[1..0] -> ext v1.16b, v2.16b, v2.16b, #4
        let mut ext_frag = make_frag(&[0x6e04_2441, 0x6e0c_4441, 0x6e14_6441, 0x6e1c_0441]);
        let edges = crate::post_alloc_opt::spill_reload::build_successors(&ext_frag).unwrap();
        assert!(fold_vec_rotates_and_lane_ext(&mut ext_frag, &edges, None));
        assert_eq!(
            ext_frag.blocks[0].instructions[0].bytes.as_slice(),
            0x6e02_2041_u32.to_le_bytes()
        );
        assert!(ext_frag.blocks[0].instructions[1].bytes.is_empty());
        assert!(ext_frag.blocks[0].instructions[2].bytes.is_empty());
        assert!(ext_frag.blocks[0].instructions[3].bytes.is_empty());
    }

    #[test]
    fn unused_stops_at_external_effect_barrier_rows() {
        use super::{Block, Control, FunctionFragment, unused};
        use selected_instructions::{MachineAlternativeFamily, SelectedBlockId};
        use semantic_vocabulary::MachineId;

        let mut barrier = crate::post_alloc_opt::tests::make_row(0, 0, Vec::new(), Control::None);
        barrier.alternative.family = MachineAlternativeFamily::MemoryFence;
        let overwrite = crate::post_alloc_opt::tests::make_row(
            1,
            0,
            0x4ee3_8440_u32.to_le_bytes().to_vec(),
            Control::None,
        );
        let block = Block {
            block: SelectedBlockId(0),
            offset: 0,
            byte_count: 4,
            instructions: vec![barrier, overwrite],
        };
        let fragment = FunctionFragment {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            byte_count: 4,
            bytes: 0x4ee3_8440_u32.to_le_bytes().to_vec(),
            blocks: vec![block],
        };
        let edges = crate::post_alloc_opt::spill_reload::build_successors(&fragment).unwrap();
        assert!(!unused(&fragment.blocks, &edges, 0, 0, 0, false));
        assert!(unused(&fragment.blocks, &edges, 0, 1, 0, false));
    }

    #[test]
    fn unused_scans_prefix_of_blocks_longer_than_budget() {
        use super::{Block, Control, FunctionFragment, unused};
        use selected_instructions::SelectedBlockId;
        use semantic_vocabulary::MachineId;

        let make_block = |second_after_start: u32| {
            let mut instructions = Vec::with_capacity(140);
            // Unrelated NEON `eor v0.16b, v1.16b, v2.16b` filler does not touch v4.
            let neutral = 0x6e22_1c20_u32;
            instructions.push(crate::post_alloc_opt::tests::make_row(
                0,
                0,
                neutral.to_le_bytes().to_vec(),
                Control::None,
            ));
            instructions.push(crate::post_alloc_opt::tests::make_row(
                1,
                4,
                neutral.to_le_bytes().to_vec(),
                Control::None,
            ));
            instructions.push(crate::post_alloc_opt::tests::make_row(
                2,
                8,
                second_after_start.to_le_bytes().to_vec(),
                Control::None,
            ));
            for index in 3..140u32 {
                instructions.push(crate::post_alloc_opt::tests::make_row(
                    index,
                    u64::from(index * 4),
                    neutral.to_le_bytes().to_vec(),
                    Control::None,
                ));
            }
            let byte_count = (instructions.len() * 4) as u64;
            let bytes = instructions
                .iter()
                .flat_map(|row| row.bytes.iter().copied())
                .collect();
            FunctionFragment {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                byte_count,
                bytes,
                blocks: vec![Block {
                    block: SelectedBlockId(0),
                    offset: 0,
                    byte_count,
                    instructions,
                }],
            }
        };

        // Positive: `eor v4.16b, v1.16b, v2.16b` overwrites v4 two rows after start.
        let overwrite_frag = make_block(0x6e22_1c24);
        let overwrite_edges =
            crate::post_alloc_opt::spill_reload::build_successors(&overwrite_frag).unwrap();
        assert!(unused(
            &overwrite_frag.blocks,
            &overwrite_edges,
            0,
            0,
            4,
            false
        ));

        // Negative: `eor v0.16b, v1.16b, v4.16b` reads v4 two rows after start.
        let read_frag = make_block(0x6e24_1c20);
        let read_edges = crate::post_alloc_opt::spill_reload::build_successors(&read_frag).unwrap();
        assert!(!unused(&read_frag.blocks, &read_edges, 0, 0, 4, false));

        // Budget bound: overwrite placed beyond 128 scanned rows still fails closed.
        let mut far_frag = make_block(0x6e22_1c20);
        far_frag.blocks[0].instructions[135].bytes = 0x6e22_1c24_u32.to_le_bytes().to_vec().into();
        let far_edges = crate::post_alloc_opt::spill_reload::build_successors(&far_frag).unwrap();
        assert!(!unused(&far_frag.blocks, &far_edges, 0, 0, 4, false));
    }
}
