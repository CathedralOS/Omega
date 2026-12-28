// Compute per-instruction live implicit register units (flags and ABI units)
// across blocks and within each block so `aegraph` never emits a clobbering or
// implicitly-defining form across a live implicit read.

use register_model::{RegisterInstructionConstraint, RegisterUnitId};
use selected_instructions::scratch::StampMap;
use selected_instructions::{
    SelectedBlock, SelectedBlocks, SelectedInstruction, terminator_instruction,
    terminator_successors,
};

/// Whole-function live-on-entry implicit register units for every block in a
/// `SelectedFunction`. Keeps the common case (units `< 128` and no cross-block
/// live implicit units) allocation-minimal.
pub(in crate::aegraph) struct FunctionImplicitLiveness {
    live_in_masks: Vec<u128>,
    live_in_overflow: Vec<Vec<RegisterUnitId>>,
    block_index_by_id: Option<StampMap<usize>>,
}

impl FunctionImplicitLiveness {
    pub(in crate::aegraph) fn compute(blocks: &SelectedBlocks) -> Self {
        let block_count = blocks.len();
        if block_count == 0 {
            return Self {
                live_in_masks: Vec::new(),
                live_in_overflow: Vec::new(),
                block_index_by_id: None,
            };
        }

        let dense_ids = blocks
            .iter()
            .enumerate()
            .all(|(block_index, block)| block.id.0 as usize == block_index);
        let block_index_by_id = (!dense_ids).then(|| {
            let mut map = StampMap::with_capacity(block_count);
            for (block_index, block) in blocks.iter().enumerate() {
                map.insert(block.id.0, block_index);
            }
            map
        });

        let mut live_in_masks = vec![0u128; block_count];
        let mut kill_masks = vec![0u128; block_count];
        let mut live_in_overflow: Vec<Vec<RegisterUnitId>> = Vec::new();
        let mut kill_overflow: Vec<Vec<RegisterUnitId>> = Vec::new();
        let mut any_live_in = false;

        for (block_index, block) in blocks.iter().enumerate() {
            let mut use_mask = 0u128;
            let mut kill_mask = 0u128;
            let mut use_overflow: Vec<RegisterUnitId> = Vec::new();
            let mut kill_overflow_units: Vec<RegisterUnitId> = Vec::new();

            for instruction in block
                .instructions
                .iter()
                .chain(std::iter::once(terminator_instruction(&block.terminator)))
            {
                for &unit in &instruction.implicit_uses {
                    if unit.0 < 128 {
                        let bit = 1u128 << unit.0;
                        if (kill_mask & bit) == 0 {
                            use_mask |= bit;
                        }
                    } else if !kill_overflow_units.contains(&unit) && !use_overflow.contains(&unit)
                    {
                        use_overflow.push(unit);
                    }
                }
                for &unit in instruction
                    .implicit_defs
                    .iter()
                    .chain(instruction.clobbers.iter())
                {
                    if unit.0 < 128 {
                        kill_mask |= 1u128 << unit.0;
                    } else if !kill_overflow_units.contains(&unit) {
                        kill_overflow_units.push(unit);
                    }
                }
            }

            live_in_masks[block_index] = use_mask;
            kill_masks[block_index] = kill_mask;
            if use_mask != 0 || !use_overflow.is_empty() {
                any_live_in = true;
            }
            if !use_overflow.is_empty() {
                if live_in_overflow.is_empty() {
                    live_in_overflow.resize_with(block_count, Vec::new);
                }
                live_in_overflow[block_index] = use_overflow;
            }
            if !kill_overflow_units.is_empty() {
                if kill_overflow.is_empty() {
                    kill_overflow.resize_with(block_count, Vec::new);
                }
                kill_overflow[block_index] = kill_overflow_units;
            }
        }

        if any_live_in {
            // Build compact CSR predecessor adjacency in two linear passes (2 allocs vs block_count).
            let mut pred_offsets = vec![0usize; block_count + 1];
            for block in blocks {
                for succ in terminator_successors(&block.terminator) {
                    let successor_index = match &block_index_by_id {
                        Some(map) => map.get(succ.block.0).copied(),
                        None => {
                            let raw = succ.block.0 as usize;
                            (raw < block_count).then_some(raw)
                        }
                    };
                    if let Some(successor_index) = successor_index {
                        pred_offsets[successor_index + 1] += 1;
                    }
                }
            }
            for block_index in 0..block_count {
                pred_offsets[block_index + 1] += pred_offsets[block_index];
            }
            let total_edges = pred_offsets[block_count];
            let mut pred_targets = vec![0usize; total_edges];
            let mut write_cursors = pred_offsets[..block_count].to_vec();
            for (predecessor_index, block) in blocks.iter().enumerate() {
                for succ in terminator_successors(&block.terminator) {
                    let successor_index = match &block_index_by_id {
                        Some(map) => map.get(succ.block.0).copied(),
                        None => {
                            let raw = succ.block.0 as usize;
                            (raw < block_count).then_some(raw)
                        }
                    };
                    if let Some(successor_index) = successor_index {
                        let slot = write_cursors[successor_index];
                        write_cursors[successor_index] = slot + 1;
                        pred_targets[slot] = predecessor_index;
                    }
                }
            }

            let mut worklist: Vec<usize> = (0..block_count)
                .filter(|&block_index| {
                    live_in_masks[block_index] != 0
                        || live_in_overflow
                            .get(block_index)
                            .is_some_and(|units| !units.is_empty())
                })
                .collect();
            let mut in_worklist = vec![false; block_count];
            for &block_index in &worklist {
                in_worklist[block_index] = true;
            }

            while let Some(successor_index) = worklist.pop() {
                in_worklist[successor_index] = false;
                let succ_mask = live_in_masks[successor_index];
                let has_succ_ov = live_in_overflow
                    .get(successor_index)
                    .is_some_and(|units| !units.is_empty());

                let pred_range = pred_offsets[successor_index]..pred_offsets[successor_index + 1];
                for &predecessor_index in &pred_targets[pred_range] {
                    let mut changed = false;
                    let propagated_mask = succ_mask & !kill_masks[predecessor_index];
                    if (live_in_masks[predecessor_index] | propagated_mask)
                        != live_in_masks[predecessor_index]
                    {
                        live_in_masks[predecessor_index] |= propagated_mask;
                        changed = true;
                    }
                    if has_succ_ov {
                        if live_in_overflow.is_empty() {
                            live_in_overflow.resize_with(block_count, Vec::new);
                        }
                        // Snapshot successor overflow units before mutating `predecessor_index`.
                        let succ_units: Vec<RegisterUnitId> =
                            live_in_overflow[successor_index].clone();
                        for unit in succ_units {
                            let killed = kill_overflow
                                .get(predecessor_index)
                                .is_some_and(|killed| killed.contains(&unit));
                            if !killed && !live_in_overflow[predecessor_index].contains(&unit) {
                                live_in_overflow[predecessor_index].push(unit);
                                changed = true;
                            }
                        }
                    }
                    if changed && !in_worklist[predecessor_index] {
                        in_worklist[predecessor_index] = true;
                        worklist.push(predecessor_index);
                    }
                }
            }
        }

        Self {
            live_in_masks,
            live_in_overflow,
            block_index_by_id,
        }
    }

    fn live_out_for_block(
        &self,
        block: &SelectedBlock,
        out_overflow: &mut Vec<RegisterUnitId>,
    ) -> u128 {
        out_overflow.clear();
        let mut mask = 0u128;
        let block_count = self.live_in_masks.len();
        for succ in terminator_successors(&block.terminator) {
            let successor_index = match &self.block_index_by_id {
                Some(map) => map.get(succ.block.0).copied(),
                None => {
                    let raw = succ.block.0 as usize;
                    (raw < block_count).then_some(raw)
                }
            };
            if let Some(successor_index) = successor_index {
                mask |= self.live_in_masks[successor_index];
                if let Some(units) = self.live_in_overflow.get(successor_index) {
                    for &unit in units {
                        if !out_overflow.contains(&unit) {
                            out_overflow.push(unit);
                        }
                    }
                }
            }
        }
        mask
    }
}

/// Per-instruction live implicit register units (e.g. NZCV / RFLAGS / ABI
/// units) after each instruction in a block. Stores units `< 128` in a hoisted
/// flat `u128` bitmask array (zero per-instruction heap allocations) with a
/// lazily built CSR overflow table for any unit `>= 128`.
#[derive(Default)]
pub(in crate::aegraph) struct LiveImplicitUnits {
    masks: Vec<u128>, // Bitmask of live units `< 128` after each instruction index.
    overflow_offsets: Vec<usize>, // CSR row offsets (len `n + 1`) when any unit `>= 128` is live; empty otherwise.
    overflow_units: Vec<RegisterUnitId>, // Packed live units `>= 128` indexed by `overflow_offsets`.
}

impl LiveImplicitUnits {
    pub(in crate::aegraph) fn populate(
        &mut self,
        block: &SelectedBlock,
        function_liveness: &FunctionImplicitLiveness,
    ) {
        let instruction_count = block.instructions.len();
        self.masks.clear();
        self.masks.resize(instruction_count, 0);
        self.overflow_offsets.clear();
        self.overflow_units.clear();

        let mut live_overflow: Vec<RegisterUnitId> = Vec::new();
        let mut live_mask = function_liveness.live_out_for_block(block, &mut live_overflow);

        let term = terminator_instruction(&block.terminator);
        if live_mask != 0 || !live_overflow.is_empty() {
            let mut term_kill_mask = 0u128;
            let mut has_high_kill = false;
            for &unit in term.implicit_defs.iter().chain(term.clobbers.iter()) {
                if unit.0 < 128 {
                    term_kill_mask |= 1u128 << unit.0;
                } else {
                    has_high_kill = true;
                }
            }
            live_mask &= !term_kill_mask;
            if has_high_kill && !live_overflow.is_empty() {
                live_overflow.retain(|unit| {
                    !term.implicit_defs.contains(unit) && !term.clobbers.contains(unit)
                });
            }
        }
        for &unit in &term.implicit_uses {
            if unit.0 < 128 {
                live_mask |= 1u128 << unit.0;
            } else if !live_overflow.contains(&unit) {
                live_overflow.push(unit);
            }
        }

        let mut has_overflow = !live_overflow.is_empty();
        let mut raw_overflow: Vec<(usize, RegisterUnitId)> = Vec::new();

        for instruction_index in (0..instruction_count).rev() {
            self.masks[instruction_index] = live_mask;
            if !live_overflow.is_empty() {
                for &unit in &live_overflow {
                    raw_overflow.push((instruction_index, unit));
                }
            }
            let instruction = &block.instructions[instruction_index];
            if live_mask != 0 || !live_overflow.is_empty() {
                let mut kill_mask = 0u128;
                let mut has_high_kill = false;
                for &unit in instruction
                    .implicit_defs
                    .iter()
                    .chain(instruction.clobbers.iter())
                {
                    if unit.0 < 128 {
                        kill_mask |= 1u128 << unit.0;
                    } else {
                        has_high_kill = true;
                    }
                }
                live_mask &= !kill_mask;
                if has_high_kill && !live_overflow.is_empty() {
                    live_overflow.retain(|unit| {
                        !instruction.implicit_defs.contains(unit)
                            && !instruction.clobbers.contains(unit)
                    });
                }
            }
            for &unit in &instruction.implicit_uses {
                if unit.0 < 128 {
                    live_mask |= 1u128 << unit.0;
                } else if !live_overflow.contains(&unit) {
                    live_overflow.push(unit);
                    has_overflow = true;
                }
            }
        }

        if has_overflow && !raw_overflow.is_empty() {
            let mut counts = vec![0usize; instruction_count];
            for &(instruction_index, _) in &raw_overflow {
                counts[instruction_index] += 1;
            }
            self.overflow_offsets.reserve(instruction_count + 1);
            let mut cursor = 0usize;
            for &count in &counts {
                self.overflow_offsets.push(cursor);
                cursor += count;
            }
            self.overflow_offsets.push(cursor);
            self.overflow_units.resize(cursor, RegisterUnitId(0));
            let mut write_cursors = self.overflow_offsets[..instruction_count].to_vec();
            for (instruction_index, unit) in raw_overflow {
                let destination = write_cursors[instruction_index];
                self.overflow_units[destination] = unit;
                write_cursors[instruction_index] = destination + 1;
            }
        }
    }

    pub(in crate::aegraph) fn collect_region_units(
        &self,
        start: usize,
        end: usize,
        region_slice: &[SelectedInstruction],
        out: &mut Vec<RegisterUnitId>,
    ) {
        out.clear();
        let mut union_mask = 0u128;
        for &mask in &self.masks[start..end] {
            union_mask |= mask;
        }
        let mut has_high_region_use = false;
        for instruction in region_slice {
            for &unit in &instruction.implicit_uses {
                if unit.0 < 128 {
                    union_mask |= 1u128 << unit.0;
                } else {
                    has_high_region_use = true;
                }
            }
        }
        while union_mask != 0 {
            let bit = union_mask.trailing_zeros() as u16;
            union_mask &= union_mask - 1;
            out.push(RegisterUnitId(bit));
        }
        if !self.overflow_offsets.is_empty() {
            let overflow_start = self.overflow_offsets[start];
            let overflow_end = self.overflow_offsets[end];
            for &unit in &self.overflow_units[overflow_start..overflow_end] {
                if !out.contains(&unit) {
                    out.push(unit);
                }
            }
        }
        if has_high_region_use {
            for instruction in region_slice {
                for &unit in &instruction.implicit_uses {
                    if unit.0 >= 128 && !out.contains(&unit) {
                        out.push(unit);
                    }
                }
            }
        }
    }

    #[inline]
    pub(in crate::aegraph) fn clobbers_live_at(
        &self,
        position: usize,
        clobbers: &[RegisterUnitId],
    ) -> bool {
        if clobbers.is_empty() {
            return false;
        }
        let live_mask = self.masks[position];
        let has_overflow = !self.overflow_offsets.is_empty();
        if live_mask == 0 && !has_overflow {
            return false;
        }
        let overflow_slice = if has_overflow {
            &self.overflow_units
                [self.overflow_offsets[position]..self.overflow_offsets[position + 1]]
        } else {
            &[]
        };
        clobbers.iter().any(|unit| {
            if unit.0 < 128 {
                (live_mask & (1u128 << unit.0)) != 0
            } else {
                overflow_slice.contains(unit)
            }
        })
    }
}

#[inline]
pub(in crate::aegraph) fn row_safe_for_live_units(
    row: &RegisterInstructionConstraint,
    live_units: &[RegisterUnitId],
) -> bool {
    !row.clobbers
        .iter()
        .chain(row.implicit_defs.iter())
        .any(|unit| live_units.contains(unit))
}

#[cfg(test)]
mod tests {
    use super::*;
    use register_model::RegisterConstraintKey;
    use selected_instructions::{
        SelectedBlockId, SelectedBlockOrigin, SelectedInstructionId, SelectedInstructionKind,
        SelectedInstructionProvenance, SelectedSuccessor, SelectedSuccessorRole,
        SelectedTerminator,
    };
    use semantic_vocabulary::{BlockId, EdgeId};

    fn mk_inst(
        id: u32,
        kind: SelectedInstructionKind,
        implicit_uses: Vec<RegisterUnitId>,
        implicit_defs: Vec<RegisterUnitId>,
    ) -> SelectedInstruction {
        SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: RegisterConstraintKey::instruction(1),
            operands: Default::default(),
            implicit_uses: implicit_uses.into(),
            implicit_defs: implicit_defs.into(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        }
    }

    fn jump_to(id: u32, target: u32) -> SelectedTerminator {
        SelectedTerminator::Jump {
            instruction: mk_inst(id, SelectedInstructionKind::Jump, Vec::new(), Vec::new()),
            successor: SelectedSuccessor {
                role: SelectedSuccessorRole::Semantic,
                psi_edge: Some(EdgeId::new(1).unwrap()),
                block: SelectedBlockId(target),
                source_target: BlockId::new(u64::from(target) + 1).unwrap(),
                bindings: Vec::new(),
                structural_bindings: Vec::new(),
                structural_case: None,
                work: Vec::new(),
            },
        }
    }

    #[test]
    fn cross_block_liveness_propagates_low_and_high_units_across_passthrough_blocks() {
        let low_flag = RegisterUnitId(7);
        let high_flag = RegisterUnitId(131);

        let b0 = SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: vec![mk_inst(
                1,
                SelectedInstructionKind::CopyI64,
                Vec::new(),
                Vec::new(),
            )],
            terminator: jump_to(2, 1),
        };
        let b1_pass = SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
            instructions: vec![mk_inst(
                3,
                SelectedInstructionKind::CopyI64,
                Vec::new(),
                Vec::new(),
            )],
            terminator: jump_to(4, 2),
        };
        let b1_kill = SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
            instructions: vec![mk_inst(
                3,
                SelectedInstructionKind::CompareI64Zero,
                Vec::new(),
                vec![low_flag, high_flag],
            )],
            terminator: jump_to(4, 2),
        };
        let b2_reader = SelectedBlock {
            id: SelectedBlockId(2),
            origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
            instructions: vec![mk_inst(
                5,
                SelectedInstructionKind::MaterializeBooleanEqual,
                vec![low_flag, high_flag],
                Vec::new(),
            )],
            terminator: SelectedTerminator::Return {
                instruction: mk_inst(
                    6,
                    SelectedInstructionKind::ReturnUnit,
                    Vec::new(),
                    Vec::new(),
                ),
                psi_return_edge: EdgeId::new(2).unwrap(),
            },
        };

        let blocks_live = SelectedBlocks::from(vec![b0.clone(), b1_pass, b2_reader.clone()]);
        let fn_live = FunctionImplicitLiveness::compute(&blocks_live);
        let mut live_units = LiveImplicitUnits::default();
        live_units.populate(&blocks_live[0], &fn_live);
        let mut collected = Vec::new();
        live_units.collect_region_units(0, 1, &blocks_live[0].instructions, &mut collected);
        assert!(
            collected.contains(&low_flag) && collected.contains(&high_flag),
            "both low and overflow implicit units live in successor must propagate into predecessor"
        );
        assert!(live_units.clobbers_live_at(0, &[low_flag]));
        assert!(live_units.clobbers_live_at(0, &[high_flag]));

        let blocks_killed = SelectedBlocks::from(vec![b0, b1_kill, b2_reader]);
        let fn_killed = FunctionImplicitLiveness::compute(&blocks_killed);
        live_units.populate(&blocks_killed[0], &fn_killed);
        live_units.collect_region_units(0, 1, &blocks_killed[0].instructions, &mut collected);
        assert!(
            collected.is_empty(),
            "overwriting implicit units in successor before read kills cross-block liveness"
        );
    }

    #[test]
    fn row_safe_for_live_units_rejects_implicit_defs_as_well_as_clobbers() {
        let env = register_environment::baseline_target_register_environment(
            target::NativeTarget::linux_arm64(),
        )
        .unwrap();
        let keys = env.selected_keys();
        let cmp_row = env.constraint(keys.compare_i64).unwrap();
        let flag = cmp_row.implicit_defs[0];
        assert!(
            !row_safe_for_live_units(cmp_row, &[flag]),
            "row defining a live implicit unit via implicit_defs must not be treated as safe"
        );
        assert!(row_safe_for_live_units(cmp_row, &[RegisterUnitId(999)]));
    }
}
