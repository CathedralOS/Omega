// Canonical counted 128-bit vector loop discovery over `SelectedFunction`.
//
// Recognizes single-header counted loops (`preheader -> header -> body -> header`,
// with `header -> exit`) whose body executes contiguous 16-byte indexed loads
// and stores stepped by `step * scale == 16` bytes per iteration, with no
// calls, traps, work settlements, escaping body vectors, or extra loop-carried
// state.

use selected_instructions::{
    SelectedBlock, SelectedBlockId, SelectedFunction, SelectedInstructionKind, SelectedSuccessor,
    SelectedTerminator, VirtualRegisterId, VirtualRegisterOrigin, terminator_successors,
};
use semantic_vocabulary::{IntegerValue, PlaceId};

/// Loop trip bound normalized to `index < bound`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum LoopBound {
    Runtime(VirtualRegisterId),
    Constant(u64),
}

/// Memory topology of a discovered counted 128-bit vector loop.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum LoopAccessTopology {
    /// Every 128-bit load/store steps by exactly 16 bytes (`scale * step == 16`).
    Contiguous32,
    /// At least one 128-bit load/store steps by `scale * step > 16` bytes (2D strided rows).
    Independent16,
}

/// Discovered canonical counted 128-bit vector loop (contiguous or 2D strided).
#[derive(Clone, Debug)]
pub(crate) struct CountedVectorLoop {
    pub(crate) preheader_block: SelectedBlockId,
    pub(crate) header_block: SelectedBlockId,
    pub(crate) body_block: SelectedBlockId,
    pub(crate) induction_variable: VirtualRegisterId,
    pub(crate) step: u64,
    pub(crate) step_instruction_index: usize,
    pub(crate) bound: LoopBound,
    pub(crate) topology: LoopAccessTopology,
    pub(crate) destination_place: Option<PlaceId>,
    pub(crate) source_places: Vec<PlaceId>,
}

/// Discover all canonical single-header counted 128-bit contiguous loops in `function`.
pub(crate) fn discover_counted_128_loops(function: &SelectedFunction) -> Vec<CountedVectorLoop> {
    let mut predecessor_counts = vec![0usize; function.blocks.len()];
    let mut predecessors: Vec<Vec<SelectedBlockId>> = vec![Vec::new(); function.blocks.len()];
    for block in &function.blocks {
        for successor in terminator_successors(&block.terminator) {
            if let Some(target_index) = block_index(function, successor.block) {
                predecessor_counts[target_index] += 1;
                predecessors[target_index].push(block.id);
            }
        }
    }

    let mut loops = Vec::new();
    for (header_index, header) in function.blocks.iter().enumerate() {
        // Canonical loop header has exactly two predecessors: one preheader and one latch body.
        if predecessor_counts[header_index] != 2 {
            continue;
        }
        let Some((induction_variable, bound, body_successor, exit_successor)) =
            match_header_branch(header)
        else {
            continue;
        };
        let body_id = body_successor.block;
        let exit_id = exit_successor.block;
        if body_id == header.id || exit_id == header.id || body_id == exit_id {
            continue;
        }
        // Only handle simple zero-binding header/body edges (in-place IV update).
        if !body_successor.bindings.is_empty()
            || !exit_successor.bindings.is_empty()
            || !body_successor.structural_bindings.is_empty()
            || !exit_successor.structural_bindings.is_empty()
        {
            continue;
        }

        let Some(body_index) = block_index(function, body_id) else {
            continue;
        };
        if predecessor_counts[body_index] != 1 {
            continue;
        }
        let body = &function.blocks[body_index];

        // Body must jump unconditionally back to header.
        let SelectedTerminator::Jump {
            successor: latch, ..
        } = &body.terminator
        else {
            continue;
        };
        if latch.block != header.id
            || !latch.bindings.is_empty()
            || !latch.structural_bindings.is_empty()
        {
            continue;
        }

        // Identify the sole preheader predecessor (not the latch body).
        let Some(&preheader_id) = predecessors[header_index]
            .iter()
            .find(|&&pred| pred != body_id)
        else {
            continue;
        };
        let Some(preheader_index) = block_index(function, preheader_id) else {
            continue;
        };
        let SelectedTerminator::Jump {
            successor: preheader_jump,
            ..
        } = &function.blocks[preheader_index].terminator
        else {
            continue;
        };
        if preheader_jump.block != header.id
            || !preheader_jump.bindings.is_empty()
            || !preheader_jump.structural_bindings.is_empty()
        {
            continue;
        }

        // Locate the sole induction-variable step instruction in `body`.
        let Some((step_instruction_index, next_induction_variable, step)) =
            find_induction_step(body, induction_variable)
        else {
            continue;
        };
        if step == 0 || step.checked_mul(2).is_none() {
            continue;
        }
        // In-place IV update requires `next_iv == iv`.
        if next_induction_variable != induction_variable {
            continue;
        }

        // Verify the body performs at least one non-overlapping 16-byte load and one
        // non-overlapping 16-byte store indexed by `induction_variable` (contiguous
        // `scale * step == 16` or 2D strided `scale * step > 16`), with no escaping body defs.
        let Some((topology, destination_place, source_places)) = verify_vector16_body(
            function,
            body,
            header.id,
            induction_variable,
            step,
            step_instruction_index,
        ) else {
            continue;
        };

        loops.push(CountedVectorLoop {
            preheader_block: preheader_id,
            header_block: header.id,
            body_block: body_id,
            induction_variable,
            step,
            step_instruction_index,
            bound,
            topology,
            destination_place,
            source_places,
        });
    }
    loops
}

pub(crate) fn block_index(function: &SelectedFunction, id: SelectedBlockId) -> Option<usize> {
    function.blocks.iter().position(|block| block.id == id)
}

fn match_header_branch(
    header: &SelectedBlock,
) -> Option<(
    VirtualRegisterId,
    LoopBound,
    &SelectedSuccessor,
    &SelectedSuccessor,
)> {
    if header.instructions.len() != 1 {
        return None;
    }
    let compare = &header.instructions[0];
    let (body_edge, exit_edge, reversed) = match &header.terminator {
        SelectedTerminator::ConditionalBranchU64LessThan {
            when_less,
            when_not_less,
            ..
        }
        | SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
            when_less,
            when_not_less,
            ..
        } => (when_less, when_not_less, false),
        SelectedTerminator::ConditionalBranchU64GreaterThan {
            when_greater,
            when_less_or_equal,
            ..
        } => (when_greater, when_less_or_equal, true),
        SelectedTerminator::EliminateEmpty { .. }
        | SelectedTerminator::InvokeNoNormal { .. }
        | SelectedTerminator::OperationInvokeNoNormal { .. }
        | SelectedTerminator::OperationTrap { .. }
        | SelectedTerminator::Crash { .. }
        | SelectedTerminator::PrivilegeExit { .. }
        | SelectedTerminator::HostedExitProcess { .. }
        | SelectedTerminator::Jump { .. }
        | SelectedTerminator::ConditionalBranch { .. }
        | SelectedTerminator::ConditionalBranchZero { .. }
        | SelectedTerminator::ConditionalBranchI64LessThan { .. }
        | SelectedTerminator::ConditionalBranchI64GreaterOrEqual { .. }
        | SelectedTerminator::ConditionalBranchU64LessOrEqual { .. }
        | SelectedTerminator::Return { .. }
        | SelectedTerminator::TailCall { .. } => return None,
    };

    let (induction_variable, bound) = match (compare.kind, compare.operands.as_slice()) {
        (SelectedInstructionKind::CompareI64, [left, right]) => {
            let (index, limit) = if reversed {
                (right.virtual_register, left.virtual_register)
            } else {
                (left.virtual_register, right.virtual_register)
            };
            if index == limit {
                return None;
            }
            (index, LoopBound::Runtime(limit))
        }
        (SelectedInstructionKind::CompareI64Immediate { immediate }, [index]) if !reversed => {
            let constant = unsigned_value(immediate)?;
            (index.virtual_register, LoopBound::Constant(constant))
        }
        _ => return None,
    };

    Some((induction_variable, bound, body_edge, exit_edge))
}

fn unsigned_value(value: IntegerValue) -> Option<u64> {
    match value {
        IntegerValue::Unsigned(raw) => u64::try_from(raw).ok(),
        IntegerValue::Signed(raw) => u64::try_from(raw).ok(),
    }
}

fn find_induction_step(
    body: &SelectedBlock,
    induction_variable: VirtualRegisterId,
) -> Option<(usize, VirtualRegisterId, u64)> {
    let mut found = None;
    for (index, instruction) in body.instructions.iter().enumerate() {
        let defines_iv = instruction
            .vreg_defs()
            .any(|register| register == induction_variable);
        if !defines_iv {
            continue;
        }
        if found.is_some() {
            // Multiple writes to the induction variable in one body are rejected.
            return None;
        }
        let SelectedInstructionKind::WrappingAddI64Immediate { offset } = instruction.kind else {
            return None;
        };
        let step_immediate = u64::try_from(offset).ok()?;
        let [source, destination] = instruction.operands.as_slice() else {
            return None;
        };
        if source.virtual_register != induction_variable {
            return None;
        }
        found = Some((index, destination.virtual_register, step_immediate));
    }
    found
}

fn verify_vector16_body(
    function: &SelectedFunction,
    body: &SelectedBlock,
    header_id: SelectedBlockId,
    induction_variable: VirtualRegisterId,
    step: u64,
    step_instruction_index: usize,
) -> Option<(LoopAccessTopology, Option<PlaceId>, Vec<PlaceId>)> {
    // Reject if the IV is incremented before any memory instruction uses it.
    let mut load_count = 0usize;
    let mut store_count = 0usize;
    let mut has_strided_access = false;
    let mut destination_place: Option<PlaceId> = None;
    let mut source_places: Vec<PlaceId> = Vec::new();
    let mut body_defined_registers: Vec<VirtualRegisterId> = Vec::new();

    for (position, instruction) in body.instructions.iter().enumerate() {
        if !instruction.provenance.work.is_empty() {
            return None;
        }
        if position == step_instruction_index {
            continue;
        }
        for defined in instruction.vreg_defs() {
            if defined == induction_variable {
                return None;
            }
            body_defined_registers.push(defined);
        }

        // Check memory access stride (`scale * step >= 16` bytes per iteration).
        // `== 16` is 1D contiguous (`Contiguous32`); `> 16` is 2D strided (`Independent16`);
        // `< 16` overlaps consecutive iterations and is refused fail-closed.
        if let SelectedInstructionKind::PackedLoad128Indexed { scale, .. } = instruction.kind {
            if position > step_instruction_index {
                return None;
            }
            let stride_bytes = u64::from(scale).checked_mul(step)?;
            if stride_bytes < 16 {
                return None;
            }
            if stride_bytes > 16 {
                has_strided_access = true;
            }
            let [base, index, _destination] = instruction.operands.as_slice() else {
                return None;
            };
            if index.virtual_register != induction_variable {
                return None;
            }
            let place = resolve_base_place(function, instruction.id, base.virtual_register)?;
            if !source_places.contains(&place) {
                source_places.push(place);
            }
            load_count += 1;
        } else if let SelectedInstructionKind::PackedStore128Indexed { scale, .. } =
            instruction.kind
        {
            if position > step_instruction_index {
                return None;
            }
            let stride_bytes = u64::from(scale).checked_mul(step)?;
            if stride_bytes < 16 {
                return None;
            }
            if stride_bytes > 16 {
                has_strided_access = true;
            }
            let [base, index, _value] = instruction.operands.as_slice() else {
                return None;
            };
            if index.virtual_register != induction_variable {
                return None;
            }
            let place = resolve_base_place(function, instruction.id, base.virtual_register)?;
            if let Some(existing) = destination_place
                && existing != place
            {
                // Multiple distinct store destinations are outside single-destination scope.
                return None;
            }
            destination_place = Some(place);
            store_count += 1;
        }
    }

    if load_count == 0 || store_count != 1 {
        return None;
    }

    // Ensure no register defined in `body` (other than `induction_variable`) is used
    // in any other block (including `header_id` or `exit`).
    for block in &function.blocks {
        if block.id == body.id {
            continue;
        }
        for instruction in &block.instructions {
            for used in instruction.vreg_uses() {
                if body_defined_registers.contains(&used) {
                    return None;
                }
            }
        }
        for successor in terminator_successors(&block.terminator) {
            for binding in &successor.bindings {
                match binding.transport {
                    selected_instructions::SelectedValueTransport::Registers {
                        argument,
                        parameter,
                    } => {
                        if body_defined_registers.contains(&argument)
                            || body_defined_registers.contains(&parameter)
                        {
                            return None;
                        }
                    }
                    selected_instructions::SelectedValueTransport::Unused => {}
                }
            }
        }
        if block.id == header_id {
            // Confirm header only compares `induction_variable` and an invariant bound.
            for instruction in &block.instructions {
                for defined in instruction.vreg_defs() {
                    if body_defined_registers.contains(&defined) {
                        return None;
                    }
                }
            }
        }
    }

    let topology = if has_strided_access {
        LoopAccessTopology::Independent16
    } else {
        LoopAccessTopology::Contiguous32
    };
    Some((topology, destination_place, source_places))
}

fn resolve_base_place(
    function: &SelectedFunction,
    instruction_id: selected_instructions::SelectedInstructionId,
    base_register: VirtualRegisterId,
) -> Option<PlaceId> {
    if let Some(access) = function
        .memory_accesses
        .iter()
        .find(|access| access.instruction == instruction_id)
    {
        return Some(access.place);
    }
    let vreg = function.virtual_register(base_register)?;
    match vreg.origin {
        VirtualRegisterOrigin::StructuralParameter { place, .. }
        | VirtualRegisterOrigin::StructuralObservation { place, .. }
        | VirtualRegisterOrigin::AbiTransport { place, .. } => Some(place),
        VirtualRegisterOrigin::ActivationOwner
        | VirtualRegisterOrigin::InstructionScratch { .. }
        | VirtualRegisterOrigin::ScalarAbiAddress { .. }
        | VirtualRegisterOrigin::SpillAddress { .. }
        | VirtualRegisterOrigin::EntryParameter { .. }
        | VirtualRegisterOrigin::BlockParameter { .. }
        | VirtualRegisterOrigin::InstructionResult { .. } => None,
    }
}
