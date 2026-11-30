//! Recovery candidate enumeration, transformation concatenation, and per-function interference indexing.

use register_homes::PostAllocationSelectedTransformation;
use selected_instructions::{
    FunctionLiveRanges, SelectedInstructionPlan, VirtualRegisterId, VirtualRegisterOrigin,
};

pub(crate) fn candidates(
    plan: &SelectedInstructionPlan,
    function: usize,
) -> Vec<(usize, VirtualRegisterId)> {
    plan.functions
        .get(function)
        .into_iter()
        .flat_map(|body| {
            body.virtual_registers
                .iter()
                .filter(|register| is_recovery_candidate(body, register))
                .map(move |register| (function, register.id))
        })
        .collect()
}

/// Whether a spill, split or rematerialization might relieve pressure by
/// rewriting `register`. Selection scratch qualifies in two shapes: a
/// 128-bit packed vector, which spills to a 16-byte slot, and a
/// `FrameAddress` result, which rematerializes before each use.
pub(super) fn is_recovery_candidate(
    body: &selected_instructions::SelectedFunction,
    register: &selected_instructions::VirtualRegister,
) -> bool {
    match register.origin {
        VirtualRegisterOrigin::InstructionResult { .. }
        | VirtualRegisterOrigin::BlockParameter { .. }
        | VirtualRegisterOrigin::StructuralObservation { .. }
        | VirtualRegisterOrigin::AbiTransport { .. } => true,
        VirtualRegisterOrigin::InstructionScratch { instruction, .. } => {
            register
                .scalar_type
                .as_integer()
                .is_some_and(|integer| integer.bits() == Some(128))
                || body
                    .blocks
                    .instruction_block(instruction)
                    .and_then(|block| {
                        let index = body.blocks.instruction_index_in_block(block, instruction)?;
                        body.blocks[block].instructions.get(index)
                    })
                    .is_some_and(|definition| {
                        matches!(
                            definition.kind,
                            selected_instructions::SelectedInstructionKind::FrameAddress { .. }
                        )
                    })
                || body.is_entry_register(register)
        }
        _ => body.is_entry_register(register),
    }
}

pub(crate) fn transformations(
    prefix: &[PostAllocationSelectedTransformation],
    recorded: &[PostAllocationSelectedTransformation],
) -> Vec<PostAllocationSelectedTransformation> {
    prefix.iter().chain(recorded).cloned().collect()
}

pub(crate) struct BatchFunctionIndex {
    pub(super) components: crate::allocation::assignment::same_home::SameHomeComponents,
    neighbor_offsets: Vec<u32>,
    neighbor_targets: Vec<VirtualRegisterId>,
    pub(super) live_points: Vec<u64>,
}

impl BatchFunctionIndex {
    pub(crate) fn new(ranges: &FunctionLiveRanges) -> Self {
        let components =
            crate::allocation::assignment::same_home::SameHomeComponents::from_ranges(ranges);
        let max_reg_id = ranges
            .virtual_registers
            .iter()
            .map(|r| r.virtual_register.0 as usize)
            .chain(
                ranges
                    .interference
                    .iter()
                    .flat_map(|p| [p.lower.0 as usize, p.higher.0 as usize]),
            )
            .max()
            .unwrap_or(0);
        let mut counts = vec![0u32; max_reg_id + 1];
        for pair in &ranges.interference {
            counts[pair.lower.0 as usize] += 1;
            counts[pair.higher.0 as usize] += 1;
        }
        let mut neighbor_offsets = vec![0u32; max_reg_id + 2];
        for i in 0..=max_reg_id {
            neighbor_offsets[i + 1] = neighbor_offsets[i] + counts[i];
        }
        let mut cursors = neighbor_offsets.clone();
        let mut neighbor_targets =
            vec![VirtualRegisterId(0); neighbor_offsets[max_reg_id + 1] as usize];
        for pair in &ranges.interference {
            let l_idx = pair.lower.0 as usize;
            let h_idx = pair.higher.0 as usize;
            let lc = &mut cursors[l_idx];
            neighbor_targets[*lc as usize] = pair.higher;
            *lc += 1;
            let hc = &mut cursors[h_idx];
            neighbor_targets[*hc as usize] = pair.lower;
            *hc += 1;
        }
        for reg_idx in 0..=max_reg_id {
            let start = neighbor_offsets[reg_idx] as usize;
            let end = neighbor_offsets[reg_idx + 1] as usize;
            let slice = &mut neighbor_targets[start..end];
            if slice.len() > 1 && slice.windows(2).any(|w| w[0] > w[1]) {
                slice.sort_unstable();
            }
        }
        let mut live_points = vec![0u64; max_reg_id + 1];
        for range in &ranges.virtual_registers {
            let points: u64 = range
                .fragments
                .iter()
                .map(|fragment| u64::from(fragment.end.0 - fragment.start.0))
                .sum();
            live_points[range.virtual_register.0 as usize] = points;
        }
        Self {
            components,
            neighbor_offsets,
            neighbor_targets,
            live_points,
        }
    }

    #[inline]
    pub(super) fn register_neighbors(&self, register: VirtualRegisterId) -> &[VirtualRegisterId] {
        let idx = register.0 as usize;
        if idx + 1 >= self.neighbor_offsets.len() {
            return &[];
        }
        let start = self.neighbor_offsets[idx] as usize;
        let end = self.neighbor_offsets[idx + 1] as usize;
        &self.neighbor_targets[start..end]
    }
}
