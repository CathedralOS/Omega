// Prunes AArch64 unsigned overflow guards already ruled out by a dominating
// entry-block bound check, clearing the bound materialization, compare, and
// branch words only when the accepted path executes the materialization before
// the guard and that guard is its sole use across the entire function.

use crate::pgo_layout::ResolvedControls;
use crate::post_alloc_opt::aarch64::control::{flags_unused, guard};
use crate::post_alloc_opt::aarch64::decode::{decode_aarch64, read_u32_le};
use crate::post_alloc_opt::spill_reload::SuccessorGraph;
use machine_code::{
    FunctionFragment, FunctionFragmentBlockSpan as Block, FunctionFragmentBranchEvidence as Branch,
    FunctionFragmentConditionalBranchPredicate as Predicate,
    FunctionFragmentControlProvenance as Control,
};

pub(in crate::post_alloc_opt) fn prune_redundant_bounds(
    fragment: &mut FunctionFragment,
    successors: &SuccessorGraph,
    controls: &mut ResolvedControls<'_>,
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
    let mut defined_mask = 0u32;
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
                defined_mask |= 1 << register;
            }
        }
        if !jumps_to_next(blocks, index) {
            break;
        }
    }
    if defined_mask == 0 {
        return false;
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
        // Keep both successor records for semantic attribution. Only the
        // encoded words disappear. Replaying the bound proof must select
        // the same guard before placement can accept its empty span.
        let Some(branch) = blocks[index].instructions.last() else {
            continue;
        };
        if controls.get(branch.instruction).is_none_or(|forms| {
            forms.baseline.alternative != branch.alternative || forms.baseline.bytes.len() != 4
        }) {
            continue;
        }
        blocks[definition].instructions[position].bytes.clear();
        let [.., compare, branch] = blocks[index].instructions.as_mut_slice() else {
            unreachable!()
        };
        compare.bytes.clear();
        branch.bytes.clear();
        controls.record_fallthrough_guard(branch.instruction);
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
        Predicate::NonZeroV1
        | Predicate::ZeroV1
        | Predicate::BranchIfNonZeroI64V1
        | Predicate::BranchIfZeroI64V1
        | Predicate::I64LessThanV1
        | Predicate::I64GreaterOrEqualV1 => return None,
    };
    let (accepted, rejected) = if taken {
        (condition.when_taken_block, condition.when_fallthrough_block)
    } else {
        (condition.when_fallthrough_block, condition.when_taken_block)
    };
    if accepted == rejected {
        return None;
    }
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
                || row.alternative.family.is_external_effect_barrier()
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
            if destinations & (1 << input) != 0 {
                return None;
            }
            repeated |= (reads & sources) | (writes & destinations);
            reads |= sources;
            writes |= destinations;
        }
    }
    Some(reads & writes & !repeated)
}

#[cfg(test)]
mod tests {
    use super::single_use_registers;
    use crate::post_alloc_opt::tests::make_row;
    use machine_code::{
        FunctionFragmentBlockSpan as Block, FunctionFragmentControlProvenance as Control,
    };
    use selected_instructions::{MachineAlternativeFamily, MachineAlternativeKey, SelectedBlockId};

    #[test]
    fn single_use_registers_rejects_external_effect_barrier() {
        let movz_x9 = 0xd280_0109u32.to_le_bytes().to_vec(); // movz x9, #8
        let cmp_x0_x9 = 0xeb09_001fu32.to_le_bytes().to_vec(); // cmp x0, x9
        let ret = 0xd65f_03c0u32.to_le_bytes().to_vec();
        let make_blocks = |barrier_on_mov: bool| {
            let mut mov_row = make_row(0, 0, movz_x9.clone(), Control::None);
            if barrier_on_mov {
                mov_row.alternative = MachineAlternativeKey {
                    family: MachineAlternativeFamily::HostedWriteByteI32,
                    variant: 0,
                };
            }
            vec![Block {
                block: SelectedBlockId(0),
                offset: 0,
                byte_count: 12,
                instructions: vec![
                    mov_row,
                    make_row(1, 4, cmp_x0_x9.clone(), Control::None),
                    make_row(
                        2,
                        8,
                        ret.clone(),
                        Control::Return {
                            psi_return_edge: semantic_vocabulary::EdgeId::new(1).unwrap(),
                        },
                    ),
                ],
            }]
        };
        assert_eq!(single_use_registers(&make_blocks(false), 0), Some(1 << 9));
        assert_eq!(single_use_registers(&make_blocks(true), 0), None);
    }

    #[test]
    fn entry_bound_rejects_degenerate_same_target_branch() {
        use super::entry_bound;
        use machine_code::{
            FunctionFragmentBranchEvidence as Branch,
            FunctionFragmentConditionalBranchEvidence as Conditional,
            FunctionFragmentConditionalBranchPredicate as Predicate,
        };
        use selected_instructions::MachineEncodedEffects;
        use semantic_vocabulary::EdgeId;

        let cmp_x0_8 = 0xf100_201fu32.to_le_bytes().to_vec(); // cmp x0, #8
        let b_lo = 0x5400_0003u32.to_le_bytes().to_vec(); // b.lo #0
        let ret = 0xd65f_03c0u32.to_le_bytes().to_vec();
        let make_branch = |taken: u32, fall: u32| {
            let mut row = make_row(1, 4, b_lo.clone(), Control::None);
            row.branch = Some(std::sync::Arc::new(Branch::Conditional(Conditional {
                predicate: Predicate::U64LessThanV1,
                source_block: SelectedBlockId(0),
                when_taken_edge: EdgeId::new(1),
                when_taken_block: SelectedBlockId(taken),
                when_taken_offset: 0,
                when_fallthrough_edge: EdgeId::new(2),
                when_fallthrough_block: SelectedBlockId(fall),
                when_fallthrough_offset: 0,
                byte_displacement: 0,
                decoded_register_reads: std::sync::Arc::from([]),
                decoded_effects: std::sync::Arc::new(MachineEncodedEffects::fallthrough_v1(
                    Vec::new(),
                    Vec::new(),
                )),
            })));
            row
        };
        let ret_block = |id: u32| Block {
            block: SelectedBlockId(id),
            offset: 0,
            byte_count: 4,
            instructions: vec![make_row(
                10 + id,
                0,
                ret.clone(),
                Control::Return {
                    psi_return_edge: EdgeId::new(3).unwrap(),
                },
            )],
        };
        let distinct = vec![
            Block {
                block: SelectedBlockId(0),
                offset: 0,
                byte_count: 8,
                instructions: vec![
                    make_row(0, 0, cmp_x0_8.clone(), Control::None),
                    make_branch(2, 1),
                ],
            },
            ret_block(1),
            ret_block(2),
        ];
        assert_eq!(entry_bound(&distinct), Some((0, 7, 2)));

        let degenerate = vec![
            Block {
                block: SelectedBlockId(0),
                offset: 0,
                byte_count: 8,
                instructions: vec![make_row(0, 0, cmp_x0_8, Control::None), make_branch(1, 1)],
            },
            ret_block(1),
        ];
        assert_eq!(entry_bound(&degenerate), None);
    }
}
