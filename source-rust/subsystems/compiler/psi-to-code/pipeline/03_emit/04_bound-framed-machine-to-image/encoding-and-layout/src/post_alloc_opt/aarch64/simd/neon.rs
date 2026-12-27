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
    let temp_reg = shift & REG;
    let destination = add & REG;
    let left = (add >> 5) & REG;
    let right = (add >> 16) & REG;
    if temp_reg == destination
        || !((left == temp_reg && right == destination)
            || (right == temp_reg && left == destination))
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
            let temp_reg = shift & REG;
            if !is_region_eligible(&rows[row_index - 1], Architecture::Aarch64, &sites)
                || !is_region_eligible(&rows[row_index], Architecture::Aarch64, &sites)
                || !unused(
                    blocks,
                    edges,
                    block_index,
                    row_index + 1,
                    temp_reg,
                    disposable & (1 << temp_reg) != 0,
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
    temp_reg: u32,
    discard_on_return: bool,
) -> bool {
    let mut pending = [0_u32; 32];
    let (mut cursor, mut count) = (0, 0);
    let mut budget = 128_usize;
    let mut current = (block_index, start);
    loop {
        let (block, offset) = current;
        let rows = &blocks[block].instructions[offset..];
        let Some(left) = budget.checked_sub(rows.len()) else {
            return false;
        };
        budget = left;
        let mut killed = false;
        for (row_index, row) in rows.iter().enumerate() {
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
                match ends_lifetime(u32::from_le_bytes(bytes), temp_reg) {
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

// Some(true) proves a full overwrite. None means this word can be skipped.
fn ends_lifetime(word: u32, temp_reg: u32) -> Option<bool> {
    let destination = word & REG;
    let source = (word >> 5) & REG;
    // FMOV Dd, Xn clears the high half. INS Vd.D[1], Xn preserves the low half.
    let transfer = word & 0xffff_fc00;
    if matches!(transfer, 0x9e66_0000 | 0x4e18_3c00) {
        return (source == temp_reg).then_some(false);
    }
    if matches!(transfer, 0x9e67_0000 | 0x4e18_1c00) {
        return (destination == temp_reg).then_some(transfer == 0x9e67_0000);
    }
    if is_vec_shr_imm(word).is_some() || is_vec_shl_imm(word) {
        return if source == temp_reg {
            Some(false)
        } else {
            (destination == temp_reg).then_some(true)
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
    let mask = simd_reg(temp_reg);
    if decoded.is_barrier || decoded.reads & mask != 0 {
        return Some(false);
    }
    (decoded.writes & mask != 0).then_some(true)
}

#[cfg(test)]
mod tests {
    use super::{accumulate, ends_lifetime};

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
        // mla.4s (accumulating three-same) must fail closed as Some(false).
        assert_eq!(ends_lifetime(0x4ea3_9440, 0), Some(false));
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
}
