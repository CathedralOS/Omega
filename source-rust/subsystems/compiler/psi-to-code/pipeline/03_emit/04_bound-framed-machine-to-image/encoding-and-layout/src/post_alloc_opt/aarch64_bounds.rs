//! An unsigned entry check can already rule out a later overflow guard.
//! For example, a count below 257 cannot overflow when scaled by four.
//! Only discard the bound's materialization when the accepted path executes
//! it before the guard and that guard is its sole use, including on backedges.

use super::aarch64_control::{flags_unused, guard};
use super::aarch64_decode::{decode_aarch64, read_u32_le};
use super::spill_reload::SuccessorGraph;
use crate::pgo_layout::ResolvedControls;
use machine_code::{
    FunctionFragment, FunctionFragmentBlockSpan as Block, FunctionFragmentBranchEvidence as Branch,
    FunctionFragmentConditionalBranchPredicate as Predicate,
    FunctionFragmentControlProvenance as Control, ResolvedJumpEvidence,
};
use selected_instructions::MachineAlternativeFamily;

pub(super) fn prune_redundant_bounds(
    fragment: &mut FunctionFragment,
    successors: &SuccessorGraph,
    controls: &mut ResolvedControls,
    scratch: u32,
) -> bool {
    let blocks = &mut fragment.blocks;
    let Some((input, maximum, accepted)) = entry_bound(blocks) else {
        return false;
    };
    let Some(single_use) = single_use_registers(blocks, input) else {
        return false;
    };
    let available = single_use & scratch & !(1 << input);
    if available == 0 {
        return false;
    }
    let mut definitions = [None; 31];
    // Follow only straight-line entry blocks. A conditional can bypass a
    // subsequent definition even if it happens to be next in physical order.
    for (index, block) in blocks.iter().enumerate().skip(accepted) {
        for (position, row) in block.instructions.iter().enumerate() {
            let Some(word) = read_u32_le(&row.bytes) else {
                continue;
            };
            let register = word & 31;
            if word & 0xff80_0000 != 0xd280_0000
                || register == 31
                || available & (1 << register) == 0
            {
                continue;
            }
            let value = u64::from((word >> 5) & 0xffff) << (16 * ((word >> 21) & 3));
            if value > maximum {
                definitions[register as usize] = Some((index, position));
            }
        }
        if !jumps_to_next(blocks, index) {
            break;
        }
    }
    for index in 0..blocks.len().saturating_sub(1) {
        let Some((word, condition)) = guard(&blocks[index]) else {
            continue;
        };
        // CMP Xinput, Xbound followed by unsigned B.HS or B.HI.
        if word & 0xffe0_ffff != 0xeb00_001f | (input << 5)
            || !matches!(
                condition.predicate,
                Predicate::U64GreaterOrEqualV1 | Predicate::U64GreaterThanV1
            )
            || condition.when_fallthrough_block != blocks[index + 1].block
        {
            continue;
        }
        let bound = ((word >> 16) & 31) as usize;
        let Some(&Some((definition, position))) = definitions.get(bound) else {
            continue;
        };
        if index < definition || !flags_unused(blocks, successors, index + 1) {
            continue;
        }
        // Reuse an admitted branch form. The empty span retains the original
        // fallthrough edge and placement supplies its final target offset.
        let Some(forms) = blocks.iter().find_map(|block| {
            let row = block.instructions.last()?;
            let Branch::Jump(jump) = row.branch.as_deref()? else {
                return None;
            };
            let forms = controls.get(row.instruction)?;
            (forms.baseline.alternative.family == MachineAlternativeFamily::Jump
                && forms.baseline.footprint.encoded == jump.decoded_effects)
                .then(|| forms.clone())
        }) else {
            return false;
        };
        let jump = ResolvedJumpEvidence {
            source_block: blocks[index].block,
            target_edge: condition.when_fallthrough_edge,
            target_block: condition.when_fallthrough_block,
            target_offset: condition.when_fallthrough_offset,
            byte_displacement: 0,
            decoded_effects: forms.baseline.footprint.encoded.clone(),
        };
        blocks[definition].instructions[position].bytes.clear();
        let [.., compare, branch] = blocks[index].instructions.as_mut_slice() else {
            unreachable!()
        };
        compare.bytes.clear();
        branch.bytes.clear();
        branch.alternative = forms.baseline.alternative;
        branch.branch = Some(Box::new(Branch::Jump(jump)));
        controls.replace_form(branch.instruction, forms);
        return true;
    }
    false
}

fn jumps_to_next(blocks: &[Block], index: usize) -> bool {
    matches!(
        blocks[index].instructions.last().and_then(|row| row.branch.as_deref()),
        Some(Branch::Jump(jump)) if blocks.get(index + 1).is_some_and(|next| next.block == jump.target_block)
    )
}

/// Only one edge out of the first test continues into the function. The
/// rejected edge must return, so the unsigned bound dominates every later test.
fn entry_bound(blocks: &[Block]) -> Option<(u32, u64, usize)> {
    let index = (0..blocks.len()).find(|&index| !jumps_to_next(blocks, index))?;
    let (word, condition) = guard(&blocks[index])?;
    let input = (word >> 5) & 31;
    if word & 0xff80_001f != 0xf100_001f || input == 31 {
        return None;
    }
    let immediate = u64::from((word >> 10) & 0xfff) << (12 * ((word >> 22) & 1));
    let (maximum, taken) = match condition.predicate {
        Predicate::U64LessThanV1 => (immediate.checked_sub(1)?, true),
        Predicate::U64GreaterOrEqualV1 => (immediate.checked_sub(1)?, false),
        Predicate::U64LessOrEqualV1 => (immediate, true),
        Predicate::U64GreaterThanV1 => (immediate, false),
        _ => return None,
    };
    let (accepted, rejected) = if taken {
        (condition.when_taken_block, condition.when_fallthrough_block)
    } else {
        (condition.when_fallthrough_block, condition.when_taken_block)
    };
    let rejected = blocks.iter().find(|block| block.block == rejected)?;
    if !matches!(
        rejected.instructions.last()?.control,
        Control::Return { .. }
    ) {
        return None;
    }
    let accepted = blocks.iter().position(|block| block.block == accepted)?;
    (accepted > index).then_some((input, maximum, accepted))
}

/// Conservatively count physical uses over the entire function. A second
/// write anywhere, including through a W register, invalidates the proof.
fn single_use_registers(blocks: &[Block], input: u32) -> Option<u32> {
    let mut reads = 0u32;
    let mut writes = 0u32;
    let mut repeated = 0u32;
    for block in blocks {
        for (index, row) in block.instructions.iter().enumerate() {
            if row.internal_machine_fixup.is_some()
                || row.image_address_fixup.is_some()
                || row.normalized_foreign_call_fixup.is_some()
            {
                return None;
            }
            if row.branch.is_some() || !matches!(row.control, Control::None) {
                if index + 1 != block.instructions.len() {
                    return None;
                }
                match (&row.control, row.branch.as_deref()) {
                    (Control::None | Control::Jump { .. }, Some(Branch::Jump(_))) => {}
                    (
                        Control::None | Control::ConditionalBranch { .. },
                        Some(Branch::Conditional(condition)),
                    ) if condition.decoded_register_reads.is_empty() => {}
                    (Control::Return { .. }, None)
                        if read_u32_le(&row.bytes) == Some(0xd65f_03c0) => {}
                    _ => return None,
                }
                continue;
            }
            if row.bytes.is_empty() {
                continue;
            }
            let decoded = decode_aarch64(read_u32_le(&row.bytes)?);
            if decoded.is_barrier {
                return None;
            }
            let sources = decoded.reads as u32;
            let destinations = decoded.writes as u32;
            repeated |= (reads & sources) | (writes & destinations);
            reads |= sources;
            writes |= destinations;
        }
    }
    (writes & (1 << input) == 0).then_some(reads & writes & !repeated)
}
