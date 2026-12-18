//! Replace a packed shift followed by an integer add with SSRA or USRA.
//! The accumulator must already occupy the result register. Dropping the
//! shift also requires proving that no continuation observes its temporary.
use super::aarch64_decode::{decode_aarch64, read_u32_le, simd_reg};
use super::spill_reload::SuccessorGraph;
use super::{ForeignSiteSet, is_region_eligible};
use machine_code::FunctionFragment;
use machine_code::{
    FunctionFragmentBlockSpan as Block, FunctionFragmentControlProvenance as Control,
};
use selected_instructions::SelectedProgramContracts;
use target::Architecture;

const REG: u32 = 31;

fn accumulate(shift: u32, add: u32) -> Option<u32> {
    if add & 0xffe0_fc00 != 0x4ea0_8400 {
        return None;
    }
    let tmp = shift & REG;
    let dst = add & REG;
    let left = (add >> 5) & REG;
    let right = (add >> 16) & REG;
    if tmp == dst || !((left == tmp && right == dst) || (right == tmp && left == dst)) {
        return None;
    }
    // Same signedness, lane width, encoded count and source as the shift.
    Some((shift & !REG) | 0x1000 | dst)
}

// A plain AAPCS64 procedure with no result may discard a caller-saved
// vector on RET. Private assembly contracts and vector results are excluded.
pub(super) fn return_scratch(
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

pub(super) fn fold_shift_add(
    fragment: &mut FunctionFragment,
    edges: &SuccessorGraph,
    contracts: Option<&SelectedProgramContracts>,
) -> bool {
    let disposable = return_scratch(fragment, contracts);
    let blocks = &mut fragment.blocks;
    let mut changed = false;
    let mut sites = ForeignSiteSet::default();
    for b in 0..blocks.len() {
        let mut checked_sites = false;
        for i in 1..blocks[b].instructions.len() {
            let rows = &blocks[b].instructions;
            let Some(shift) = read_u32_le(&rows[i - 1].bytes) else {
                continue;
            };
            // Q=1, immh:immb in 32..64 (4S), non-rounding SSHR/USHR.
            if shift & 0xdfe0_fc00 != 0x4f20_0400 {
                continue;
            }
            let Some(fused) = read_u32_le(&rows[i].bytes).and_then(|add| accumulate(shift, add))
            else {
                continue;
            };
            if !checked_sites {
                sites.populate_from_rows(rows);
                checked_sites = true;
            }
            let tmp = shift & REG;
            if !is_region_eligible(&rows[i - 1], Architecture::Aarch64, &sites)
                || !is_region_eligible(&rows[i], Architecture::Aarch64, &sites)
                || !unused(blocks, edges, b, i + 1, tmp, disposable & (1 << tmp) != 0)
            {
                continue;
            }
            // (a + (x >> k)) - b = (a - b) + (x >> k) for
            // wrapping lanes. Start the subtraction alongside the multiply.
            let acc = fused & REG;
            if let Some(next) = rows.get(i + 1)
                && is_region_eligible(next, Architecture::Aarch64, &sites)
                && let Some(sub) = read_u32_le(&next.bytes)
                && sub & 0xffe0_fc00 == 0x6ea0_8400
                && (sub >> 5) & REG == acc
                && (sub >> 16) & REG != acc
                && (sub & REG) != (fused >> 5) & REG
                && (sub & REG == acc
                    || unused(blocks, edges, b, i + 2, acc, disposable & (1 << acc) != 0))
            {
                let rows = &mut blocks[b].instructions;
                rows[i - 1].bytes.clear();
                rows[i].bytes.copy_from_slice(&sub.to_le_bytes());
                rows[i + 1]
                    .bytes
                    .copy_from_slice(&((fused & !REG) | (sub & REG)).to_le_bytes());
                changed = true;
                continue;
            }
            let rows = &mut blocks[b].instructions;
            rows[i - 1].bytes.clear();
            rows[i].bytes.copy_from_slice(&fused.to_le_bytes());
            changed = true;
        }
    }
    changed
}

// Follow all paths until a full overwrite or a permitted exit. Visit a block
// from its beginning once, even on a backedge to the original partial block.
// The fixed worklist bounds both scanning and storage on large graphs.
pub(super) fn unused(
    blocks: &[Block],
    edges: &SuccessorGraph,
    b: usize,
    start: usize,
    tmp: u32,
    discard_on_return: bool,
) -> bool {
    let mut pending = [0_u32; 32];
    let (mut cursor, mut count) = (0, 0);
    let mut budget = 128_usize;
    let mut current = (b, start);
    loop {
        let (block, offset) = current;
        let rows = &blocks[block].instructions[offset..];
        let Some(left) = budget.checked_sub(rows.len()) else {
            return false;
        };
        budget = left;
        let mut killed = false;
        for (i, row) in rows.iter().enumerate() {
            if matches!(row.control, Control::Return { .. }) {
                if !discard_on_return
                    || i + 1 != rows.len()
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
            {
                return false;
            }
            if row.branch.is_some()
                && matches!(
                    row.control,
                    Control::None | Control::Jump { .. } | Control::ConditionalBranch { .. }
                )
            {
                if i + 1 != rows.len() {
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
                match ends_lifetime(u32::from_le_bytes(bytes), tmp) {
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
fn ends_lifetime(word: u32, tmp: u32) -> Option<bool> {
    let dst = word & REG;
    let src = (word >> 5) & REG;
    // FMOV Dd, Xn clears the high half. INS Vd.D[1], Xn preserves the low half.
    match word & 0xffff_fc00 {
        0x9e66_0000 | 0x4e18_3c00 => return (src == tmp).then_some(false),
        0x9e67_0000 => return (dst == tmp).then_some(true),
        0x4e18_1c00 => return (dst == tmp).then_some(false),
        _ => {}
    }
    if matches!(word & 0xffe0_fc00, 0x4f20_0400 | 0x6f20_0400 | 0x4f20_5400) {
        return if src == tmp {
            Some(false)
        } else {
            (dst == tmp).then_some(true)
        };
    }
    // Only plain vector add/sub/mul have a write-only destination here.
    // Other three-same forms can accumulate into the old destination.
    if word & 0x9f20_0400 == 0x0e20_0400
        && !matches!(word & 0xffe0_fc00, 0x4ea0_8400 | 0x6ea0_8400 | 0x4ea0_9c00)
    {
        return Some(false);
    }
    let decoded = decode_aarch64(word);
    let mask = simd_reg(tmp);
    if decoded.is_barrier || decoded.reads & mask != 0 {
        return Some(false);
    }
    (decoded.writes & mask != 0).then_some(true)
}
