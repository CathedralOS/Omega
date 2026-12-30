// Full unrolling of constant-bound counted loops for `vector_promotion`.
// Linear, call-free iterations expose constant induction values to cleanup.
// Bound the entire expansion and its live values across the exit edge.

use super::strength_reduce::compute_flags_live_on_entry;
use super::*;
use selected_instruction_analyses::loop_optimization::legality::LoopVectorBank;
use selected_instructions::scratch::{StampMap, StampSet};
use selected_instructions::{
    SelectedAddressBase, SelectedCaseDispatchSource, SelectedCasePayloadTransport,
    SelectedMemoryAccess, SelectedStructuralTransport, SelectedSuccessor, SelectedValueTransport,
};

const MIN_UNROLL_TRIP_COUNT: usize = 2;
const UNROLL_INSTRUCTION_BUDGET: usize = 192;
const HOT_PGO_UNROLL_BUDGET_CAP: usize = 256;

#[derive(Clone, Copy, PartialEq, Eq)]
enum BoundComparison {
    UnsignedLessThan,
    UnsignedLessOrEqual,
    SignedLessThan,
}

#[derive(Clone, Copy)]
struct HeaderBranchMatch {
    induction_register: VirtualRegisterId, // header `BlockParameter` stepped on the backedge
    comparison: BoundComparison,
    limit_value: IntegerValue, // compile-time constant bound compared against `induction_register`
    header_mat_bound_reg: Option<VirtualRegisterId>, // bound vreg materialized inside header (deleted on unroll)
    body_block: SelectedBlockId,
    exit_block: SelectedBlockId,
    body_is_first_successor: bool, // tracks successor slot order so we clone the exact exit edge
}

fn match_constant_header_branch(
    header: &SelectedBlock,
    const_defs: &StampMap<IntegerValue>,
) -> Option<HeaderBranchMatch> {
    let (compare_instruction, setup_insts) = header.instructions.split_last()?;
    if compare_instruction.provenance.has_any_obligations()
        || !compare_instruction.provenance.work_slice().is_empty()
        || !compare_instruction.provenance.edges_slice().is_empty()
        || !compare_instruction.implicit_uses.is_empty()
        || compare_instruction.operands.iter().any(|operand| {
            operand.access != RegisterOperandAccess::Use
                || operand.fixed_view.is_some()
                || operand.tied_to.is_some()
                || operand.early_clobber
        })
    {
        return None;
    }

    // Extract `(first_successor, second_successor, comparison, reversed_operands)`
    // where `first_successor` is the taken branch when the condition holds.
    let (first_succ, second_succ, raw_cmp, swap_body_exit, reversed_operands) =
        match &header.terminator {
            SelectedTerminator::ConditionalBranchU64LessThan {
                when_less,
                when_not_less,
                ..
            } => (
                when_less,
                when_not_less,
                BoundComparison::UnsignedLessThan,
                false,
                false,
            ),
            SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
                when_not_less,
                when_less,
                ..
            } => (
                when_less,
                when_not_less,
                BoundComparison::UnsignedLessThan,
                true,
                false,
            ),
            SelectedTerminator::ConditionalBranchI64LessThan {
                when_less,
                when_not_less,
                ..
            } => (
                when_less,
                when_not_less,
                BoundComparison::SignedLessThan,
                false,
                false,
            ),
            SelectedTerminator::ConditionalBranchI64GreaterOrEqual {
                when_not_less,
                when_less,
                ..
            } => (
                when_less,
                when_not_less,
                BoundComparison::SignedLessThan,
                true,
                false,
            ),
            SelectedTerminator::ConditionalBranchU64LessOrEqual {
                when_less_or_equal,
                when_greater,
                ..
            } => (
                when_less_or_equal,
                when_greater,
                BoundComparison::UnsignedLessOrEqual,
                false,
                false,
            ),
            SelectedTerminator::ConditionalBranchU64GreaterThan {
                when_greater,
                when_less_or_equal,
                ..
            } => (
                when_greater,
                when_less_or_equal,
                BoundComparison::UnsignedLessThan,
                false,
                true,
            ),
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
            | SelectedTerminator::Return { .. }
            | SelectedTerminator::TailCall { .. } => return None,
        };

    let (induction_register, limit_value, header_mat_bound_reg) = match (
        compare_instruction.kind,
        compare_instruction.operands.as_slice(),
    ) {
        (SelectedInstructionKind::CompareI64Immediate { immediate }, [index_op])
            if !reversed_operands && setup_insts.is_empty() =>
        {
            (
                index_op.virtual_register,
                immediate.into_integer_value(),
                None,
            )
        }
        (SelectedInstructionKind::CompareI64, [left_op, right_op]) => {
            let (index_op, bound_op) = if reversed_operands {
                (right_op, left_op)
            } else {
                (left_op, right_op)
            };
            let bound_register = bound_op.virtual_register;
            let (bound_value, header_mat_register) = match setup_insts {
                [] => (*const_defs.get(bound_register.0)?, None),
                [mat_inst]
                    if !mat_inst.provenance.has_any_obligations()
                        && mat_inst.provenance.work_slice().is_empty()
                        && mat_inst.provenance.edges_slice().is_empty()
                        && mat_inst.implicit_uses.is_empty()
                        && mat_inst.implicit_defs.is_empty()
                        && mat_inst.clobbers.is_empty()
                        && mat_inst.operands.len() == 1
                        && mat_inst.operands[0].access == RegisterOperandAccess::Def
                        && mat_inst.operands[0].virtual_register == bound_register
                        && mat_inst.operands[0].fixed_view.is_none()
                        && mat_inst.operands[0].tied_to.is_none()
                        && !mat_inst.operands[0].early_clobber =>
                {
                    let SelectedInstructionKind::MaterializeI64 { value } = mat_inst.kind else {
                        return None;
                    };
                    (value.into_integer_value(), Some(bound_register))
                }
                _ => return None,
            };
            (index_op.virtual_register, bound_value, header_mat_register)
        }
        _ => return None,
    };

    Some(HeaderBranchMatch {
        induction_register,
        comparison: raw_cmp,
        limit_value,
        header_mat_bound_reg,
        body_block: first_succ.block,
        exit_block: second_succ.block,
        body_is_first_successor: !swap_body_exit,
    })
}

fn integer_value_as_unsigned(value: IntegerValue) -> Option<u64> {
    match value {
        IntegerValue::Unsigned(raw) => u64::try_from(raw).ok(),
        IntegerValue::Signed(raw) => u64::try_from(raw).ok(),
    }
}

fn integer_value_as_signed(value: IntegerValue) -> Option<i64> {
    match value {
        IntegerValue::Signed(raw) => i64::try_from(raw).ok(),
        IntegerValue::Unsigned(raw) => i64::try_from(raw).ok(),
    }
}

fn compute_exact_trip_count(
    comparison: BoundComparison,
    start_value: IntegerValue,
    limit_value: IntegerValue,
    step_value: u64,
) -> Option<(usize, IntegerValue)> {
    if step_value == 0 {
        return None;
    }
    // The distance can span the full signed domain, or 2^64 for an
    // inclusive bound. Compute it once even for enormous constant loops.
    let distance = match comparison {
        BoundComparison::UnsignedLessThan | BoundComparison::UnsignedLessOrEqual => {
            i128::from(integer_value_as_unsigned(limit_value)?)
                - i128::from(integer_value_as_unsigned(start_value)?)
        }
        BoundComparison::SignedLessThan => {
            i64::try_from(step_value).ok()?;
            i128::from(integer_value_as_signed(limit_value)?)
                - i128::from(integer_value_as_signed(start_value)?)
        }
    };
    let inclusive = comparison == BoundComparison::UnsignedLessOrEqual;
    let span = u128::try_from(distance + i128::from(inclusive)).ok()?;
    let count = usize::try_from(span.div_ceil(u128::from(step_value))).ok()?;
    if count < MIN_UNROLL_TRIP_COUNT {
        return None;
    }
    // A positive step is monotone only if the very last increment fits.
    let final_value = iteration_induction_value(comparison, start_value, step_value, count)?;
    Some((count, final_value))
}

fn iteration_induction_value(
    comparison: BoundComparison,
    start_value: IntegerValue,
    step_value: u64,
    iteration: usize,
) -> Option<IntegerValue> {
    let offset = u64::try_from(iteration).ok()?.checked_mul(step_value)?;
    match comparison {
        BoundComparison::UnsignedLessThan | BoundComparison::UnsignedLessOrEqual => {
            let start = integer_value_as_unsigned(start_value)?;
            Some(IntegerValue::Unsigned(u128::from(
                start.checked_add(offset)?,
            )))
        }
        BoundComparison::SignedLessThan => {
            let start = integer_value_as_signed(start_value)?;
            let value = i128::from(start) + i128::from(offset);
            i64::try_from(value).ok()?;
            Some(IntegerValue::Signed(value))
        }
    }
}

fn edge_is_plain(successor: &SelectedSuccessor) -> bool {
    successor.work.is_empty()
        && successor.structural_bindings.is_empty()
        && successor.structural_case.is_none()
        && successor.bindings.iter().all(|binding| {
            matches!(
                binding.transport,
                SelectedValueTransport::Unused | SelectedValueTransport::Registers { .. }
            )
        })
}

fn find_step_increment(
    body_blocks: &[usize],
    blocks: &SelectedBlocks,
    induction_register: VirtualRegisterId,
    next_induction_register: VirtualRegisterId,
    const_defs: &StampMap<IntegerValue>,
) -> Option<u64> {
    for &block_idx in body_blocks {
        for instruction in &blocks[block_idx].instructions {
            let defs_next = instruction.operands.iter().any(|operand| {
                operand.access == RegisterOperandAccess::Def
                    && operand.virtual_register == next_induction_register
            });
            if !defs_next {
                continue;
            }
            match (instruction.kind, instruction.operands.as_slice()) {
                (
                    SelectedInstructionKind::WrappingAddI64Immediate { offset },
                    [lhs, destination],
                ) if lhs.access == RegisterOperandAccess::Use
                    && lhs.virtual_register == induction_register
                    && destination.access == RegisterOperandAccess::Def
                    && destination.virtual_register == next_induction_register =>
                {
                    let step = u64::try_from(offset).ok()?;
                    return (step > 0).then_some(step);
                }
                (
                    SelectedInstructionKind::ExactAddI64Immediate { immediate, .. },
                    [lhs, destination],
                ) if lhs.access == RegisterOperandAccess::Use
                    && lhs.virtual_register == induction_register
                    && destination.access == RegisterOperandAccess::Def
                    && destination.virtual_register == next_induction_register =>
                {
                    let step = integer_value_as_unsigned(immediate.into_integer_value())?;
                    return (step > 0).then_some(step);
                }
                (
                    SelectedInstructionKind::WrappingAddI64
                    | SelectedInstructionKind::ExactAddI64 { .. },
                    [lhs, rhs, destination],
                ) if lhs.access == RegisterOperandAccess::Use
                    && rhs.access == RegisterOperandAccess::Use
                    && destination.access == RegisterOperandAccess::Def
                    && destination.virtual_register == next_induction_register =>
                {
                    if lhs.virtual_register == induction_register
                        && let Some(&step_val) = const_defs.get(rhs.virtual_register.0)
                    {
                        let step = integer_value_as_unsigned(step_val)?;
                        return (step > 0).then_some(step);
                    }
                    if rhs.virtual_register == induction_register
                        && let Some(&step_val) = const_defs.get(lhs.virtual_register.0)
                    {
                        let step = integer_value_as_unsigned(step_val)?;
                        return (step > 0).then_some(step);
                    }
                }
                _ => return None,
            }
        }
    }
    None
}

fn remap_register(
    register: VirtualRegisterId,
    remap: &StampMap<VirtualRegisterId>,
) -> VirtualRegisterId {
    remap.get(register.0).copied().unwrap_or(register)
}

fn rewrite_uses_in_block(block: &mut SelectedBlock, remap: &StampMap<VirtualRegisterId>) {
    for inst in &mut block.instructions {
        for operand in &mut inst.operands {
            if !matches!(operand.access, RegisterOperandAccess::Def) {
                operand.virtual_register = remap_register(operand.virtual_register, remap);
            }
        }
    }
    for operand in
        &mut selected_instructions::terminator_instruction_mut(&mut block.terminator).operands
    {
        if !matches!(operand.access, RegisterOperandAccess::Def) {
            operand.virtual_register = remap_register(operand.virtual_register, remap);
        }
    }
    match &mut block.terminator {
        SelectedTerminator::Jump { successor, .. } => {
            remap_successor_arguments(successor, remap);
        }
        SelectedTerminator::ConditionalBranch {
            when_nonzero: first,
            when_zero: second,
            ..
        }
        | SelectedTerminator::ConditionalBranchZero {
            when_zero: first,
            when_nonzero: second,
            ..
        }
        | SelectedTerminator::ConditionalBranchU64LessThan {
            when_less: first,
            when_not_less: second,
            ..
        }
        | SelectedTerminator::ConditionalBranchI64LessThan {
            when_less: first,
            when_not_less: second,
            ..
        }
        | SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
            when_not_less: first,
            when_less: second,
            ..
        }
        | SelectedTerminator::ConditionalBranchI64GreaterOrEqual {
            when_not_less: first,
            when_less: second,
            ..
        }
        | SelectedTerminator::ConditionalBranchU64LessOrEqual {
            when_less_or_equal: first,
            when_greater: second,
            ..
        }
        | SelectedTerminator::ConditionalBranchU64GreaterThan {
            when_greater: first,
            when_less_or_equal: second,
            ..
        } => {
            remap_successor_arguments(first, remap);
            remap_successor_arguments(second, remap);
        }
        SelectedTerminator::EliminateEmpty { .. }
        | SelectedTerminator::InvokeNoNormal { .. }
        | SelectedTerminator::OperationInvokeNoNormal { .. }
        | SelectedTerminator::OperationTrap { .. }
        | SelectedTerminator::Crash { .. }
        | SelectedTerminator::PrivilegeExit { .. }
        | SelectedTerminator::HostedExitProcess { .. }
        | SelectedTerminator::Return { .. }
        | SelectedTerminator::TailCall { .. } => {}
    }
}

fn remap_successor_arguments(
    successor: &mut SelectedSuccessor,
    remap: &StampMap<VirtualRegisterId>,
) {
    for binding in &mut successor.bindings {
        if let SelectedValueTransport::Registers { argument, .. } = &mut binding.transport {
            *argument = remap_register(*argument, remap);
        }
    }
    for structural_binding in &mut successor.structural_bindings {
        match &mut structural_binding.transport {
            selected_instructions::SelectedStructuralTransport::Unused => {}
            selected_instructions::SelectedStructuralTransport::WholeValue { argument, .. } => {
                *argument = remap_register(*argument, remap);
            }
            selected_instructions::SelectedStructuralTransport::ScalarReference {
                base, ..
            }
            | selected_instructions::SelectedStructuralTransport::Address { base, .. } => {
                if let selected_instructions::SelectedAddressBase::Register(register) = base {
                    *register = remap_register(*register, remap);
                }
            }
        }
    }
    if let Some(case_edge) = &mut successor.structural_case {
        if let selected_instructions::SelectedCaseDispatchSource::Borrowed { pointer, .. } =
            &mut case_edge.source
        {
            *pointer = remap_register(*pointer, remap);
        }
        for payload in &mut case_edge.payloads {
            if let selected_instructions::SelectedCasePayloadTransport::Registers {
                argument, ..
            } = &mut payload.transport
            {
                *argument = remap_register(*argument, remap);
            }
        }
    }
}

/// Collect only the registers live into the exit block, including values
/// untouched by the loop which still occupy a register across every iteration.
/// Walk backwards from upward-exposed uses to definitions, one value at a
/// time. Scratch space is linear in operand occurrences and CFG size.
fn exit_live_in(
    function: &SelectedFunction,
    predecessors: &[Vec<usize>],
    block_index_by_id: &StampMap<usize>,
    exit: SelectedBlockId,
) -> Option<Vec<VirtualRegisterId>> {
    let exit_index = *block_index_by_id.get(exit.0)?;
    let mut parameters = vec![Vec::new(); function.blocks.len()];
    for block in &function.blocks {
        for edge in terminator_successors(&block.terminator) {
            let destination = *block_index_by_id.get(edge.block.0)?;
            successor_registers(edge, |role, register| {
                if matches!(role, EdgeRegister::Parameter | EdgeRegister::CaseParameter) {
                    parameters[destination].push(register);
                }
            });
        }
    }
    let mut references = Vec::new();
    let mut defined = StampSet::new();
    for (block_index, block) in function.blocks.iter().enumerate() {
        defined.clear();
        for &parameter in &parameters[block_index] {
            if defined.insert(parameter.0) {
                references.push((parameter, block_index, RegisterOperandAccess::Def));
            }
        }
        for instruction in block_instructions(block) {
            for register in instruction.vreg_uses() {
                if !defined.contains(register.0) {
                    references.push((register, block_index, RegisterOperandAccess::Use));
                }
            }
            for register in instruction.vreg_defs() {
                if defined.insert(register.0) {
                    references.push((register, block_index, RegisterOperandAccess::Def));
                }
            }
        }
        for edge in terminator_successors(&block.terminator) {
            successor_registers(edge, |role, register| {
                if matches!(
                    role,
                    EdgeRegister::Argument | EdgeRegister::Structural | EdgeRegister::Case
                ) && !defined.contains(register.0)
                {
                    references.push((register, block_index, RegisterOperandAccess::Use));
                }
            });
        }
    }

    references.sort_unstable_by_key(|reference| reference.0);
    let mut live = Vec::new();
    let mut visited = vec![None; function.blocks.len()];
    let mut pending = Vec::new();
    for sites in references.chunk_by(|left, right| left.0 == right.0) {
        let register = sites[0].0;
        pending.clear();
        for &(_, block_index, access) in sites {
            // A block may both read an incoming value and then replace it.
            // Start at that use, but never propagate through the definition.
            if access.reads() {
                pending.push(block_index);
            }
            visited[block_index] = Some(register);
        }
        while let Some(block_index) = pending.pop() {
            if block_index == exit_index {
                live.push(register);
                break;
            }
            for &predecessor in &predecessors[block_index] {
                if visited[predecessor] != Some(register) {
                    visited[predecessor] = Some(register);
                    pending.push(predecessor);
                }
            }
        }
    }
    Some(live)
}

/// Simulate the proposed straight-line instruction stream, including the
/// final values of loop-carried parameters on and beyond the exit edge.
fn expansion_fits(
    instructions: &[SelectedInstruction],
    live_out: &[(VirtualRegisterId, RegisterClassId)],
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    gpr_class: RegisterClassId,
    instruction_budget: usize,
) -> bool {
    let (general_limit, vector_limit) =
        crate::pressure_order::scheduling_limits(environment.target());
    let (general_units, vector_units) =
        LoopVectorBank::Baseline.capacities(environment.physical(), environment.reservations());
    let limits = [
        general_limit.min(general_units),
        vector_limit.min(vector_units),
    ];
    let vector_classes = [
        keys.packed_load_128,
        keys.packed_load_256,
        keys.packed_load_512,
    ]
    .map(|key| Some(environment.constraint(key?)?.operands.get(1)?.class));
    let mut live = StampMap::new();
    let mut counts = [0u16; 2];
    let add_live =
        |live: &mut StampMap<usize>, counts: &mut [u16; 2], register: VirtualRegisterId, class| {
            let bank = if class == gpr_class {
                0
            } else if vector_classes.contains(&Some(class)) {
                1
            } else {
                return false;
            };
            if let Some(previous) = live.insert(register.0, bank) {
                return previous == bank;
            }
            counts[bank] += 1;
            counts[bank] <= limits[bank]
        };
    for &(register, class) in live_out {
        if !add_live(&mut live, &mut counts, register, class) {
            return false;
        }
    }

    let mut cost = 0;
    for instruction in instructions.iter().rev() {
        // Cleanup removes dead, pure induction steps whose only consumer
        // was the back edge. Charge the materialization that replaces them.
        let dead_add = matches!(
            instruction.kind,
            SelectedInstructionKind::WrappingAddI64
                | SelectedInstructionKind::WrappingAddI64Immediate { .. }
        ) && instruction.implicit_defs.is_empty()
            && instruction.clobbers.is_empty()
            && instruction
                .vreg_defs()
                .all(|register| !live.contains_key(register.0));
        if !dead_add {
            cost += 1;
            if cost > instruction_budget {
                return false;
            }
        }
        for operand in &instruction.operands {
            if operand.access.writes()
                && !add_live(
                    &mut live,
                    &mut counts,
                    operand.virtual_register,
                    operand.class,
                )
            {
                return false;
            }
        }
        for register in instruction.vreg_defs() {
            if let Some(bank) = live.remove(register.0) {
                counts[bank] -= 1;
            }
        }
        for operand in &instruction.operands {
            if operand.access.reads()
                && !add_live(
                    &mut live,
                    &mut counts,
                    operand.virtual_register,
                    operand.class,
                )
            {
                return false;
            }
        }
    }
    true
}

#[cfg(test)]
pub(super) fn unroll_tiny_constant_loops(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    gpr64_class: RegisterClassId,
) -> bool {
    unroll_with_ranges(function, environment, keys, gpr64_class, &mut None)
}

#[cfg(test)]
pub(super) fn unroll_with_ranges(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    gpr64_class: RegisterClassId,
    ranges: &mut Option<Arc<SelectedValueRanges>>,
) -> bool {
    unroll_with_hotness(function, environment, keys, gpr64_class, ranges, None, None)
}

pub(super) fn unroll_with_hotness(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    gpr64_class: RegisterClassId,
    ranges: &mut Option<Arc<SelectedValueRanges>>,
    hotness: Option<&selected_instruction_analyses::BlockHotness>,
    microarch: Option<&selected_instruction_analyses::simd_cost::SimdProfile>,
) -> bool {
    if function.blocks.len() < 2 {
        return false;
    }
    let Some(mat_row) = environment.constraint(keys.materialize_i64) else {
        return false;
    };
    let Some(jump_row) = environment.constraint(keys.jump) else {
        return false;
    };

    let mut any_changed = false;
    // Each successful rewrite deletes at least one body block. Recompute
    // predecessor and definition facts before considering another loop.
    loop {
        let mut block_index_by_id: StampMap<usize> = StampMap::with_capacity(function.blocks.len());
        for (index, block) in function.blocks.iter().enumerate() {
            block_index_by_id.insert(block.id.0, index);
        }

        // Build predecessor lists for each block index.
        let mut predecessors: Vec<Vec<usize>> = vec![Vec::new(); function.blocks.len()];
        for (pred_index, block) in function.blocks.iter().enumerate() {
            for succ in terminator_successors(&block.terminator) {
                if let Some(&succ_idx) = block_index_by_id.get(succ.block.0) {
                    predecessors[succ_idx].push(pred_index);
                }
            }
        }

        // Fast CFG pre-check: only build `OriginInstructionIndex` and register
        // tables if at least one non-entry 2-predecessor header has a
        // single-predecessor body chain looping back to it.
        let has_candidate_loop = (0..function.blocks.len()).any(|header_idx| {
            let header_id = function.blocks[header_idx].id;
            if header_id == function.entry_block || predecessors[header_idx].len() != 2 {
                return false;
            }
            let successors = terminator_successors(&function.blocks[header_idx].terminator);
            if successors.len() != 2 {
                return false;
            }
            successors.iter().any(|succ| {
                let Some(&body_start) = block_index_by_id.get(succ.block.0) else {
                    return false;
                };
                if body_start == header_idx {
                    return false;
                }
                let mut current_block = body_start;
                let mut expected_pred = header_idx;
                for _ in 0..function.blocks.len() {
                    if predecessors[current_block].len() != 1
                        || predecessors[current_block][0] != expected_pred
                    {
                        return false;
                    }
                    let SelectedTerminator::Jump { successor, .. } =
                        &function.blocks[current_block].terminator
                    else {
                        return false;
                    };
                    let Some(&next) = block_index_by_id.get(successor.block.0) else {
                        return false;
                    };
                    if next == header_idx {
                        return true;
                    }
                    expected_pred = current_block;
                    current_block = next;
                }
                false
            })
        });
        if !has_candidate_loop {
            break;
        }

        // Collect single-def counts and constant materializations across the function.
        let origin_index =
            selected_instructions::compaction::OriginInstructionIndex::from_function(function);
        let mut def_counts: StampMap<u32> =
            StampMap::with_capacity(function.virtual_registers.len());
        let mut block_entry_param_seen = StampSet::new();
        let mut const_defs: StampMap<IntegerValue> = StampMap::new();
        let mut vreg_meta: StampMap<usize> =
            StampMap::with_capacity(function.virtual_registers.len());
        let mut forbidden_vregs = StampSet::new();
        for (index, reg) in function.virtual_registers.iter().enumerate() {
            vreg_meta.insert(reg.id.0, index);
            if reg.origin.is_entry_defined()
                || reg.entry_fixed_view.is_some()
                || (matches!(reg.origin, VirtualRegisterOrigin::BlockParameter { .. })
                    && block_entry_param_seen.insert(reg.id.0))
            {
                let count = def_counts.get_or_insert_with(reg.id.0, || 0);
                *count = count.saturating_add(1);
            }
            if let VirtualRegisterOrigin::SpillAddress { register, .. } = reg.origin {
                forbidden_vregs.insert(register.0);
                forbidden_vregs.insert(reg.id.0);
            }
        }
        for slot in &function.local_storage_slots {
            if let LocalStorageSlotId::Spill { register } = slot.id {
                forbidden_vregs.insert(register.0);
            }
        }
        for block in function.blocks.iter() {
            for inst in &block.instructions {
                for operand in &inst.operands {
                    if matches!(
                        operand.access,
                        RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                    ) {
                        let count = def_counts.get_or_insert_with(operand.virtual_register.0, || 0);
                        *count = count.saturating_add(1);
                    }
                }
            }
            for operand in &terminator_instruction(&block.terminator).operands {
                if matches!(
                    operand.access,
                    RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                ) {
                    let count = def_counts.get_or_insert_with(operand.virtual_register.0, || 0);
                    *count = count.saturating_add(1);
                }
            }
            for succ in terminator_successors(&block.terminator) {
                successor_registers(succ, |role, reg| {
                    if matches!(role, EdgeRegister::Parameter | EdgeRegister::CaseParameter)
                        && block_entry_param_seen.insert(reg.0)
                    {
                        let count = def_counts.get_or_insert_with(reg.0, || 0);
                        *count = count.saturating_add(1);
                    }
                });
            }
        }
        for block in function.blocks.iter() {
            for inst in &block.instructions {
                if let SelectedInstructionKind::MaterializeI64 { value } = inst.kind
                    && inst.operands.len() == 1
                    && inst.operands[0].access == RegisterOperandAccess::Def
                    && inst.operands[0].fixed_view.is_none()
                    && inst.operands[0].tied_to.is_none()
                    && def_counts.get(inst.operands[0].virtual_register.0).copied() == Some(1)
                {
                    const_defs.insert(
                        inst.operands[0].virtual_register.0,
                        value.into_integer_value(),
                    );
                }
            }
        }

        let first_instruction = function
            .blocks
            .iter()
            .flat_map(|block| {
                block
                    .instructions
                    .iter()
                    .map(|inst| inst.id.0)
                    .chain(std::iter::once(
                        terminator_instruction(&block.terminator).id.0,
                    ))
            })
            .max()
            .map_or(0, |max_id| max_id + 1);
        let first_new_vreg_id = function
            .virtual_registers
            .iter()
            .map(|reg| reg.id.0)
            .max()
            .map_or(0, |max_id| max_id + 1);

        let mut unrolled_this_pass = false;
        let mut removed_blocks = vec![false; function.blocks.len()];
        let mut body_members = StampSet::new();
        let mut body_indices = Vec::new();

        'header_loop: for header_idx in 0..function.blocks.len() {
            if removed_blocks[header_idx] {
                continue;
            }
            if hotness.is_some_and(|profile| {
                profile.has_empirical_profile() && profile.is_cold(header_idx)
            }) {
                continue;
            }
            let effective_budget = if hotness.is_some_and(|profile| {
                profile.has_empirical_profile() && profile.is_hot(header_idx)
            }) {
                microarch.map_or(UNROLL_INSTRUCTION_BUDGET, |model| {
                    (model.frontend.hot_loop_op_limit as usize)
                        .clamp(UNROLL_INSTRUCTION_BUDGET, HOT_PGO_UNROLL_BUDGET_CAP)
                })
            } else {
                UNROLL_INSTRUCTION_BUDGET
            };
            let header_id = function.blocks[header_idx].id;
            if header_id == function.entry_block || predecessors[header_idx].len() != 2 {
                continue;
            }
            if function
                .boundary_settlements
                .iter()
                .any(|settlement| settlement.block == header_id)
            {
                continue;
            }
            let Some(branch_match) =
                match_constant_header_branch(&function.blocks[header_idx], &const_defs)
            else {
                continue;
            };
            if branch_match.body_block == header_id
                || branch_match.exit_block == header_id
                || branch_match.body_block == branch_match.exit_block
                || forbidden_vregs.contains(branch_match.induction_register.0)
            {
                continue;
            }
            let Some(&body_start_idx) = block_index_by_id.get(branch_match.body_block.0) else {
                continue;
            };
            if removed_blocks[body_start_idx] {
                continue;
            }

            // Walk the linear body chain `body_start -> ... -> latch -> header`.
            body_members.clear();
            body_indices.clear();
            let mut current_block_index = body_start_idx;
            let mut expected_pred = header_idx;
            let mut body_instruction_count = 0;
            loop {
                if !body_members.insert(function.blocks[current_block_index].id.0)
                    || predecessors[current_block_index].len() != 1
                    || predecessors[current_block_index][0] != expected_pred
                {
                    continue 'header_loop;
                }
                let cur_block = &function.blocks[current_block_index];
                body_instruction_count += cur_block.instructions.len();
                if body_instruction_count > effective_budget / MIN_UNROLL_TRIP_COUNT {
                    continue 'header_loop;
                }
                if function
                    .boundary_settlements
                    .iter()
                    .any(|settlement| settlement.block == cur_block.id)
                {
                    continue 'header_loop;
                }
                let SelectedTerminator::Jump {
                    instruction: jump_inst,
                    successor,
                } = &cur_block.terminator
                else {
                    continue 'header_loop;
                };
                if !jump_inst.provenance.work_slice().is_empty()
                    || jump_inst.provenance.has_any_obligations()
                    || !edge_is_plain(successor)
                {
                    continue 'header_loop;
                }
                body_indices.push(current_block_index);
                if successor.block == header_id {
                    break;
                }
                // Internal body jumps are flattened straight-line without edge
                // copies, so they must not bind block parameters on the next body block.
                if successor
                    .bindings
                    .iter()
                    .any(|binding| binding.transport != SelectedValueTransport::Unused)
                {
                    continue 'header_loop;
                }
                if successor.block == branch_match.exit_block {
                    continue 'header_loop;
                }
                let Some(&next_idx) = block_index_by_id.get(successor.block.0) else {
                    continue 'header_loop;
                };
                expected_pred = current_block_index;
                current_block_index = next_idx;
            }
            let latch_index = *body_indices.last().expect("non-empty body chain");
            let preheader_index = if predecessors[header_idx][0] == latch_index {
                predecessors[header_idx][1]
            } else if predecessors[header_idx][1] == latch_index {
                predecessors[header_idx][0]
            } else {
                continue;
            };
            if preheader_index == header_idx
                || body_members.contains(function.blocks[preheader_index].id.0)
            {
                continue;
            }

            // Verify header's own edges and entry edge from preheader are plain.
            let header_succs = terminator_successors(&function.blocks[header_idx].terminator);
            let header_term_prov =
                &terminator_instruction(&function.blocks[header_idx].terminator).provenance;
            if header_succs.len() != 2
                || !edge_is_plain(header_succs[0])
                || !edge_is_plain(header_succs[1])
                || !header_term_prov.work_slice().is_empty()
                || header_term_prov.has_any_obligations()
            {
                continue;
            }
            let (body_edge_ref, exit_edge_ref) = if branch_match.body_is_first_successor {
                (header_succs[0], header_succs[1])
            } else {
                (header_succs[1], header_succs[0])
            };
            // Body edge from header to body_start must not pass new block parameters
            // (canonical single-pred body blocks have empty bindings).
            if body_edge_ref
                .bindings
                .iter()
                .any(|binding| binding.transport != SelectedValueTransport::Unused)
            {
                continue;
            }
            // Find the single edge from preheader to header.
            let preheader_edges: Vec<&SelectedSuccessor> =
                terminator_successors(&function.blocks[preheader_index].terminator)
                    .into_iter()
                    .filter(|succ| succ.block == header_id)
                    .collect();
            if preheader_edges.len() != 1 || !edge_is_plain(preheader_edges[0]) {
                continue;
            }
            let entry_edge_ref = preheader_edges[0];
            let SelectedTerminator::Jump {
                successor: back_edge_ref,
                ..
            } = &function.blocks[latch_index].terminator
            else {
                continue;
            };

            // Extract start value of `induction_register` from `entry_edge` and
            // next value from `back_edge`.
            let mut start_value = None;
            for binding in &entry_edge_ref.bindings {
                if let SelectedValueTransport::Registers {
                    argument,
                    parameter,
                } = binding.transport
                    && parameter == branch_match.induction_register
                {
                    start_value = const_defs.get(argument.0).copied();
                    break;
                }
            }
            let Some(start_value) = start_value else {
                continue;
            };

            let mut next_induction_register = None;
            for binding in &back_edge_ref.bindings {
                if let SelectedValueTransport::Registers {
                    argument,
                    parameter,
                } = binding.transport
                    && parameter == branch_match.induction_register
                {
                    next_induction_register = Some(argument);
                    break;
                }
            }
            let Some(next_induction_register) = next_induction_register else {
                continue;
            };

            let Some(step_value) = find_step_increment(
                &body_indices,
                &function.blocks,
                branch_match.induction_register,
                next_induction_register,
                &const_defs,
            ) else {
                continue;
            };

            let Some((trip_count, final_induction_value)) = compute_exact_trip_count(
                branch_match.comparison,
                start_value,
                branch_match.limit_value,
                step_value,
            ) else {
                continue;
            };
            // Include every cloned row (even copies) in the expansion bound
            // before allocating or iterating. Check any additional induction
            // materializations against the same budget after remapping.
            if body_instruction_count == 0 || body_instruction_count > effective_budget / trip_count
            {
                continue;
            }

            // Coordinate with `SelectedLoopOptimization`: defer tiny constant-bound
            // 128-bit vector loops that can be widened to 256-bit AVX2 so early full
            // expansion does not destroy the widening opportunity.
            if crate::selected_rewrites::loop_optimization::scalar_loop::should_defer_tiny_unroll_to_loop_optimization(
                function,
                &body_indices,
                trip_count,
                environment,
            ) {
                continue;
            }

            let mut body_defined_vregs = StampSet::new();
            let mut induction_used_in_body = false;
            for &body_idx in &body_indices {
                for inst in &function.blocks[body_idx].instructions {
                    if is_call_like_inst(&inst.kind)
                        || inst.kind.is_call_or_barrier()
                        || inst.kind.effect().may_trap
                        || !inst.provenance.work_slice().is_empty()
                        || inst.provenance.has_any_obligations()
                        || !inst.provenance.edges_slice().is_empty()
                        || inst.operands.iter().any(|operand| {
                            operand.access == RegisterOperandAccess::UseDef
                                || operand.fixed_view.is_some()
                                || operand.tied_to.is_some()
                                || operand.early_clobber
                                || forbidden_vregs.contains(operand.virtual_register.0)
                        })
                    {
                        continue 'header_loop;
                    }
                    for operand in &inst.operands {
                        if !matches!(operand.access, RegisterOperandAccess::Def)
                            && operand.virtual_register == branch_match.induction_register
                        {
                            induction_used_in_body = true;
                        }
                        if matches!(
                            operand.access,
                            RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                        ) {
                            // Require single-def SSA registers inside the body.
                            if def_counts.get(operand.virtual_register.0).copied() != Some(1) {
                                continue 'header_loop;
                            }
                            body_defined_vregs.insert(operand.virtual_register.0);
                        }
                    }
                }
            }

            // If the header materialized the loop bound constant locally, that
            // instruction is deleted when unrolling; ensure no body or post-loop
            // operation uses that register.
            if let Some(bound_reg) = branch_match.header_mat_bound_reg {
                let mut bound_used_outside_compare = false;
                successor_registers(exit_edge_ref, |role, reg| {
                    if matches!(
                        role,
                        EdgeRegister::Argument | EdgeRegister::Structural | EdgeRegister::Case
                    ) && reg == bound_reg
                    {
                        bound_used_outside_compare = true;
                    }
                });
                if !bound_used_outside_compare {
                    'scan_bound: for (blk_idx, block) in function.blocks.iter().enumerate() {
                        if blk_idx == header_idx || removed_blocks[blk_idx] {
                            continue;
                        }
                        if block.instructions.iter().any(|inst| {
                            inst.operands
                                .iter()
                                .any(|operand| operand.virtual_register == bound_reg)
                        }) || terminator_instruction(&block.terminator)
                            .operands
                            .iter()
                            .any(|operand| operand.virtual_register == bound_reg)
                        {
                            bound_used_outside_compare = true;
                            break 'scan_bound;
                        }
                        for succ in terminator_successors(&block.terminator) {
                            successor_registers(succ, |role, reg| {
                                if matches!(
                                    role,
                                    EdgeRegister::Argument
                                        | EdgeRegister::Structural
                                        | EdgeRegister::Case
                                ) && reg == bound_reg
                                {
                                    bound_used_outside_compare = true;
                                }
                            });
                            if bound_used_outside_compare {
                                break 'scan_bound;
                            }
                        }
                    }
                }
                if bound_used_outside_compare {
                    continue 'header_loop;
                }
            }

            // Unrolling replaces the header compare + conditional branch with
            // straight-line iterations + unconditional jump; refuse if either
            // the loop body or exit block expects live-on-entry flags from the
            // header compare.
            if let Some(compare_inst) = function.blocks[header_idx].instructions.last()
                && !compare_inst.implicit_defs.is_empty()
                && let Some(&exit_idx) = block_index_by_id.get(branch_match.exit_block.0)
            {
                let flags_live_on_entry =
                    compute_flags_live_on_entry(&function.blocks, &compare_inst.implicit_defs);
                if flags_live_on_entry.get(exit_idx) != Some(&false)
                    || flags_live_on_entry.get(body_start_idx) != Some(&false)
                {
                    continue 'header_loop;
                }
            }

            // Ensure no body-defined vreg is used outside `body_indices` (except
            // via `back_edge_ref.bindings`, which is on `latch_idx`).
            for (blk_idx, block) in function.blocks.iter().enumerate() {
                if removed_blocks[blk_idx] || body_members.contains(block.id.0) {
                    continue;
                }
                for inst in &block.instructions {
                    if inst
                        .operands
                        .iter()
                        .any(|operand| body_defined_vregs.contains(operand.virtual_register.0))
                    {
                        continue 'header_loop;
                    }
                }
                if terminator_instruction(&block.terminator)
                    .operands
                    .iter()
                    .any(|operand| body_defined_vregs.contains(operand.virtual_register.0))
                {
                    continue 'header_loop;
                }
                let mut escapes = false;
                for succ in terminator_successors(&block.terminator) {
                    successor_registers(succ, |role, reg| {
                        if matches!(
                            role,
                            EdgeRegister::Argument | EdgeRegister::Structural | EdgeRegister::Case
                        ) && body_defined_vregs.contains(reg.0)
                        {
                            escapes = true;
                        }
                    });
                }
                if escapes {
                    continue 'header_loop;
                }
            }

            // Collect header block parameters updated on the backedge.
            let back_bindings: Vec<(VirtualRegisterId, VirtualRegisterId)> = back_edge_ref
                .bindings
                .iter()
                .filter_map(|binding| match binding.transport {
                    SelectedValueTransport::Registers {
                        argument,
                        parameter,
                    } => Some((parameter, argument)),
                    SelectedValueTransport::Unused => None,
                })
                .collect();

            // Verify every backedge-updated parameter is a single-def, non-forbidden
            // BlockParameter owned by `header_id`.
            for &(param, _) in &back_bindings {
                if forbidden_vregs.contains(param.0) || def_counts.get(param.0).copied() != Some(1)
                {
                    continue 'header_loop;
                }
                let Some(&meta_idx) = vreg_meta.get(param.0) else {
                    continue 'header_loop;
                };
                if !matches!(
                    function.virtual_registers[meta_idx].origin,
                    VirtualRegisterOrigin::BlockParameter { block, .. } if block == header_id
                ) {
                    continue 'header_loop;
                }
            }

            // Verify no surviving virtual register anchors its origin to any deleted
            // header or body instruction or terminator.
            if origin_index
                .has_any(terminator_instruction(&function.blocks[header_idx].terminator).id)
            {
                continue 'header_loop;
            }
            for inst in &function.blocks[header_idx].instructions {
                let anchored = if let Some(bound_reg) = branch_match.header_mat_bound_reg
                    && inst.operands.len() == 1
                    && inst.operands[0].access == RegisterOperandAccess::Def
                    && inst.operands[0].virtual_register == bound_reg
                {
                    origin_index.has_other(inst.id, bound_reg)
                } else {
                    origin_index.has_any(inst.id)
                };
                if anchored {
                    continue 'header_loop;
                }
            }
            for &body_idx in &body_indices {
                if origin_index
                    .has_any(terminator_instruction(&function.blocks[body_idx].terminator).id)
                {
                    continue 'header_loop;
                }
                for inst in &function.blocks[body_idx].instructions {
                    if origin_index.has_matching(inst.id, |reg| !body_defined_vregs.contains(reg.0))
                    {
                        continue 'header_loop;
                    }
                }
            }

            // Collect memory accesses belonging to the body.
            let mut body_inst_ids = StampSet::new();
            for &body_idx in &body_indices {
                for inst in &function.blocks[body_idx].instructions {
                    body_inst_ids.insert(inst.id.0);
                }
            }
            let mut header_inst_ids = StampSet::new();
            for inst in &function.blocks[header_idx].instructions {
                header_inst_ids.insert(inst.id.0);
            }
            // Refuse if header has any memory accesses (header should only be compare).
            if function
                .memory_accesses
                .iter()
                .any(|access| header_inst_ids.contains(access.instruction.0))
            {
                continue;
            }

            let body_mem_accesses: Vec<SelectedMemoryAccess> = function
                .memory_accesses
                .iter()
                .filter(|access| body_inst_ids.contains(access.instruction.0))
                .cloned()
                .collect();

            let mut merged_jump_prov =
                terminator_instruction(&function.blocks[header_idx].terminator)
                    .provenance
                    .clone();
            for inst in &function.blocks[header_idx].instructions {
                merged_jump_prov.merge_in_order(&inst.provenance);
            }
            for &block_index in &body_indices {
                merged_jump_prov.merge_in_order(
                    &terminator_instruction(&function.blocks[block_index].terminator).provenance,
                );
            }
            if !merged_jump_prov.work_settles_only_claimed_sites() {
                continue 'header_loop;
            }
            let mut new_exit_edge = exit_edge_ref.clone();

            // Perform the `trip_count`-way full unroll into `unrolled_insts`.
            let mut unrolled_insts: Vec<SelectedInstruction> =
                Vec::with_capacity(body_instruction_count * trip_count + trip_count);
            let mut new_mem_accesses: Vec<SelectedMemoryAccess> =
                Vec::with_capacity(body_mem_accesses.len() * trip_count);
            let mut new_vregs: Vec<VirtualRegister> = Vec::new();
            let mut next_vreg_id = first_new_vreg_id;
            let mut next_inst_id = first_instruction;

            // `current_param_values` maps each header BlockParameter to its value
            // entering the current iteration. On iteration 0, each parameter maps
            // to itself (already bound by `entry_edge`).
            let mut current_param_values: StampMap<VirtualRegisterId> = StampMap::new();
            for &(param, _) in &back_bindings {
                current_param_values.insert(param.0, param);
            }

            let iv_scalar_type = vreg_meta
                .get(branch_match.induction_register.0)
                .map(|&vreg_index| function.virtual_registers[vreg_index].scalar_type)
                .unwrap_or_else(|| {
                    ScalarType::Integer(
                        IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 scalar type"),
                    )
                });

            for iteration in 0..trip_count {
                let mut iter_remap: StampMap<VirtualRegisterId> = StampMap::new();
                for &(param, _) in &back_bindings {
                    if let Some(&cur_val) = current_param_values.get(param.0) {
                        iter_remap.insert(param.0, cur_val);
                    }
                }

                if induction_used_in_body {
                    let Some(iter_iv_val) = iteration_induction_value(
                        branch_match.comparison,
                        start_value,
                        step_value,
                        iteration,
                    ) else {
                        continue 'header_loop;
                    };
                    let iter_iv_register = VirtualRegisterId(next_vreg_id);
                    next_vreg_id += 1;
                    let iter_iv_inst_id = SelectedInstructionId(next_inst_id);
                    next_inst_id += 1;
                    new_vregs.push(VirtualRegister {
                        id: iter_iv_register,
                        class: gpr64_class,
                        scalar_type: iv_scalar_type,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: iter_iv_inst_id,
                            operand: 0,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    });
                    unrolled_insts.push(SelectedInstruction {
                        id: iter_iv_inst_id,
                        kind: SelectedInstructionKind::MaterializeI64 {
                            value:
                                selected_instructions::SelectedInt64Immediate::from_integer_value(
                                    iter_iv_val,
                                )
                                .expect("selected immediate fits 64 bits"),
                        },
                        constraint: keys.materialize_i64,
                        operands: (vec![SelectedOperand {
                            operand: 0,
                            virtual_register: iter_iv_register,
                            access: RegisterOperandAccess::Def,
                            class: gpr64_class,
                            fixed_view: None,
                            tied_to: None,
                            early_clobber: false,
                        }])
                        .into(),
                        implicit_uses: (mat_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (mat_row.implicit_defs.as_slice()).into(),
                        clobbers: (mat_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    });
                    iter_remap.insert(branch_match.induction_register.0, iter_iv_register);
                }

                let mut instruction_id_remap: StampMap<SelectedInstructionId> = StampMap::new();
                for &block_index in &body_indices {
                    for orig_inst in &function.blocks[block_index].instructions {
                        let new_inst_id = SelectedInstructionId(next_inst_id);
                        next_inst_id += 1;
                        instruction_id_remap.insert(orig_inst.id.0, new_inst_id);

                        let mut cloned = orig_inst.clone();
                        cloned.id = new_inst_id;
                        // Remap uses first, then allocate fresh defs.
                        for operand in &mut cloned.operands {
                            if !matches!(operand.access, RegisterOperandAccess::Def) {
                                operand.virtual_register =
                                    remap_register(operand.virtual_register, &iter_remap);
                            }
                        }
                        for operand in &mut cloned.operands {
                            if matches!(
                                operand.access,
                                RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                            ) {
                                let old_def = operand.virtual_register;
                                let fresh_def = VirtualRegisterId(next_vreg_id);
                                next_vreg_id += 1;
                                let meta = vreg_meta
                                    .get(old_def.0)
                                    .map(|&vreg_index| &function.virtual_registers[vreg_index]);
                                new_vregs.push(VirtualRegister {
                                    id: fresh_def,
                                    class: meta.map_or(operand.class, |reg| reg.class),
                                    scalar_type: meta.map_or(iv_scalar_type, |reg| reg.scalar_type),
                                    origin: VirtualRegisterOrigin::InstructionScratch {
                                        instruction: new_inst_id,
                                        operand: operand.operand,
                                    },
                                    definition_site: meta.and_then(|reg| reg.definition_site),
                                    entry_fixed_view: None,
                                });
                                iter_remap.insert(old_def.0, fresh_def);
                                operand.virtual_register = fresh_def;
                            }
                        }
                        unrolled_insts.push(cloned);
                    }
                }

                for orig_access in &body_mem_accesses {
                    if let Some(&mapped_inst_id) =
                        instruction_id_remap.get(orig_access.instruction.0)
                    {
                        let mut cloned_access = orig_access.clone();
                        cloned_access.instruction = mapped_inst_id;
                        new_mem_accesses.push(cloned_access);
                    }
                }

                // Advance loop-carried parameter values for the next iteration.
                let mut next_param_values: StampMap<VirtualRegisterId> = StampMap::new();
                for &(param, back_arg) in &back_bindings {
                    let mapped_argument = remap_register(back_arg, &iter_remap);
                    next_param_values.insert(param.0, mapped_argument);
                }
                current_param_values = next_param_values;
            }

            // Build final remap for exit edge and post-loop uses of header parameters.
            // Materialize the final induction value if `induction_register` is used on
            // the exit edge or anywhere outside the loop.
            let Some(mut live_on_exit) = exit_live_in(
                function,
                &predecessors,
                &block_index_by_id,
                branch_match.exit_block,
            ) else {
                continue 'header_loop;
            };
            successor_registers(exit_edge_ref, |role, register| {
                if matches!(
                    role,
                    EdgeRegister::Argument | EdgeRegister::Structural | EdgeRegister::Case
                ) {
                    live_on_exit.push(register);
                }
            });
            if live_on_exit.contains(&branch_match.induction_register) {
                let final_iv_register = VirtualRegisterId(next_vreg_id);
                let final_iv_inst_id = SelectedInstructionId(next_inst_id);
                next_inst_id += 1;
                new_vregs.push(VirtualRegister {
                    id: final_iv_register,
                    class: gpr64_class,
                    scalar_type: iv_scalar_type,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: final_iv_inst_id,
                        operand: 0,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                });
                unrolled_insts.push(SelectedInstruction {
                    id: final_iv_inst_id,
                    kind: SelectedInstructionKind::MaterializeI64 {
                        value: selected_instructions::SelectedInt64Immediate::from_integer_value(
                            final_induction_value,
                        )
                        .expect("selected immediate fits 64 bits"),
                    },
                    constraint: keys.materialize_i64,
                    operands: (vec![SelectedOperand {
                        operand: 0,
                        virtual_register: final_iv_register,
                        access: RegisterOperandAccess::Def,
                        class: gpr64_class,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    }])
                    .into(),
                    implicit_uses: (mat_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (mat_row.implicit_defs.as_slice()).into(),
                    clobbers: (mat_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                });
                current_param_values.insert(branch_match.induction_register.0, final_iv_register);
            }

            // Only remap parameters whose final value differs from the parameter itself.
            let mut post_loop_remap: StampMap<VirtualRegisterId> = StampMap::new();
            let mut has_post_loop_remap = false;
            for &(param, _) in &back_bindings {
                if let Some(&final_val) = current_param_values.get(param.0)
                    && final_val != param
                {
                    post_loop_remap.insert(param.0, final_val);
                    has_post_loop_remap = true;
                }
            }

            if has_post_loop_remap {
                // `edge_values::validate_transports` requires every register bound in
                // `SelectedValueTransport::Registers` to carry a `EntryParameter`,
                // `BlockParameter`, or `InstructionResult` origin whose `source_value`
                // matches `binding.semantic.argument`, with matching `scalar_type` and
                // `class`. Upgrade freshly-created `InstructionScratch` defs to
                // `InstructionResult` when uniquely compatible, and refuse unrolling
                // when any surviving edge transport cannot preserve valid origins.
                let validate_edge_remap = |edge: &SelectedSuccessor,
                                           new_vregs: &mut [VirtualRegister]|
                 -> bool {
                    for sb in &edge.structural_bindings {
                        let used = match sb.transport {
                            SelectedStructuralTransport::Address {
                                base: SelectedAddressBase::Register(reg),
                                ..
                            }
                            | SelectedStructuralTransport::ScalarReference {
                                base: SelectedAddressBase::Register(reg),
                                ..
                            }
                            | SelectedStructuralTransport::WholeValue { argument: reg, .. } => {
                                Some(reg)
                            }
                            SelectedStructuralTransport::Address { .. }
                            | SelectedStructuralTransport::ScalarReference { .. }
                            | SelectedStructuralTransport::Unused => None,
                        };
                        if used.is_some_and(|reg| post_loop_remap.contains_key(reg.0)) {
                            return false;
                        }
                    }
                    if let Some(case) = &edge.structural_case {
                        if let SelectedCaseDispatchSource::Borrowed { pointer, .. } = case.source
                            && post_loop_remap.contains_key(pointer.0)
                        {
                            return false;
                        }
                        for payload in &case.payloads {
                            if let SelectedCasePayloadTransport::Registers { argument, .. } =
                                payload.transport
                                && post_loop_remap.contains_key(argument.0)
                            {
                                return false;
                            }
                        }
                    }
                    for binding in &edge.bindings {
                        let SelectedValueTransport::Registers {
                            argument,
                            parameter,
                        } = binding.transport
                        else {
                            continue;
                        };
                        let Some(&final_val) = post_loop_remap.get(argument.0) else {
                            continue;
                        };
                        let Some(&dest_idx) = vreg_meta.get(parameter.0) else {
                            return false;
                        };
                        let dest_class = function.virtual_registers[dest_idx].class;
                        let expected_source_value = binding.semantic.argument;
                        let expected_scalar_type = binding.semantic.scalar_type;
                        if final_val.0 >= first_new_vreg_id {
                            let new_index = (final_val.0 - first_new_vreg_id) as usize;
                            let Some(vreg) = new_vregs.get_mut(new_index) else {
                                return false;
                            };
                            if vreg.scalar_type != expected_scalar_type || vreg.class != dest_class
                            {
                                return false;
                            }
                            match vreg.origin {
                                VirtualRegisterOrigin::InstructionScratch {
                                    instruction, ..
                                } => {
                                    vreg.origin = VirtualRegisterOrigin::InstructionResult {
                                        instruction,
                                        source_value: expected_source_value,
                                    };
                                }
                                VirtualRegisterOrigin::InstructionResult {
                                    source_value, ..
                                } if source_value == expected_source_value => {}
                                VirtualRegisterOrigin::ActivationOwner
                                | VirtualRegisterOrigin::StructuralParameter { .. }
                                | VirtualRegisterOrigin::SpillAddress { .. }
                                | VirtualRegisterOrigin::StructuralObservation { .. }
                                | VirtualRegisterOrigin::ScalarAbiAddress { .. }
                                | VirtualRegisterOrigin::AbiTransport { .. }
                                | VirtualRegisterOrigin::EntryParameter { .. }
                                | VirtualRegisterOrigin::BlockParameter { .. }
                                | VirtualRegisterOrigin::InstructionResult { .. } => {
                                    return false;
                                }
                            }
                        } else {
                            let Some(&existing_idx) = vreg_meta.get(final_val.0) else {
                                return false;
                            };
                            let existing = &function.virtual_registers[existing_idx];
                            if existing.scalar_type != expected_scalar_type
                                || existing.class != dest_class
                            {
                                return false;
                            }
                            let origin_matches = matches!(
                                existing.origin,
                                VirtualRegisterOrigin::EntryParameter { source_value, .. }
                                    | VirtualRegisterOrigin::BlockParameter { source_value, .. }
                                    | VirtualRegisterOrigin::InstructionResult {
                                        source_value,
                                        ..
                                    }
                                    if source_value == expected_source_value
                            );
                            if !origin_matches {
                                return false;
                            }
                        }
                    }
                    true
                };

                if !validate_edge_remap(&new_exit_edge, &mut new_vregs) {
                    continue 'header_loop;
                }
                for (blk_idx, block) in function.blocks.iter().enumerate() {
                    if blk_idx == header_idx
                        || removed_blocks[blk_idx]
                        || body_members.contains(block.id.0)
                    {
                        continue;
                    }
                    for succ in terminator_successors(&block.terminator) {
                        if !validate_edge_remap(succ, &mut new_vregs) {
                            continue 'header_loop;
                        }
                    }
                }

                remap_successor_arguments(&mut new_exit_edge, &post_loop_remap);
            }

            let mut live_out = Vec::with_capacity(live_on_exit.len());
            for original in live_on_exit {
                let Some(&position) = vreg_meta.get(original.0) else {
                    continue 'header_loop;
                };
                live_out.push((
                    remap_register(original, &post_loop_remap),
                    function.virtual_registers[position].class,
                ));
            }
            if !expansion_fits(
                &unrolled_insts,
                &live_out,
                environment,
                keys,
                gpr64_class,
                effective_budget,
            ) {
                continue 'header_loop;
            }

            let jump_inst_id = SelectedInstructionId(next_inst_id);

            // Commit the transformation to `function`.
            function.virtual_registers.extend(new_vregs);
            function
                .memory_accesses
                .retain(|access| !body_inst_ids.contains(access.instruction.0));
            function.memory_accesses.extend(new_mem_accesses);

            function.blocks[header_idx].instructions = unrolled_insts;
            function.blocks[header_idx].terminator = SelectedTerminator::Jump {
                instruction: SelectedInstruction {
                    id: jump_inst_id,
                    kind: SelectedInstructionKind::Jump,
                    constraint: keys.jump,
                    operands: Default::default(),
                    implicit_uses: (jump_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (jump_row.implicit_defs.as_slice()).into(),
                    clobbers: (jump_row.clobbers.as_slice()).into(),
                    provenance: merged_jump_prov,
                },
                successor: new_exit_edge,
            };

            for &body_idx in &body_indices {
                removed_blocks[body_idx] = true;
            }
            if has_post_loop_remap {
                for (blk_idx, block) in function.blocks.iter_mut().enumerate() {
                    if blk_idx != header_idx && !removed_blocks[blk_idx] {
                        rewrite_uses_in_block(block, &post_loop_remap);
                    }
                }
            }

            unrolled_this_pass = true;
            any_changed = true;
            // Break after one unroll per pass so predecessor/def tables rebuild cleanly.
            break;
        }

        if !unrolled_this_pass {
            break;
        }

        function
            .blocks
            .retain_indexed(|block_index, _| !removed_blocks[block_index]);
        crate::selected_rewrites::cfg_cleanup::thread_trivial_jump_blocks(function);
        crate::selected_rewrites::cfg_cleanup::merge_single_predecessor_blocks(function);
        selected_instructions::compaction::compact_with_ranges(
            function,
            ranges.as_mut().map(Arc::make_mut),
        );
    }

    any_changed
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::selected_rewrites::vector_promotion::fixtures::*;
    use operation_operands::values::ValueBinding;
    use register_model::{RegisterConstraintKey, RegisterInstructionConstraint};
    use selected_instructions::{
        SelectedBlocks, SelectedFunctionContracts, SelectedOperand, SelectedSuccessor,
        SelectedSuccessorRole, SelectedValueBinding, SelectedValueTransport,
    };
    use semantic_vocabulary::{BlockId, EdgeId, MachineId, ValueId};
    use std::sync::Arc;
    use target::NativeTarget;
    use target_vocabulary::TerminalPsiProvenance;

    struct LoopFixture {
        env: ValidatedTargetRegisterEnvironment,
        keys: SelectedConstraintKeys,
        gpr_class: RegisterClassId,
        u64_ty: ScalarType,
    }

    impl LoopFixture {
        fn new() -> Self {
            let env = register_environment::baseline_target_register_environment(
                NativeTarget::linux_arm64(),
            )
            .unwrap();
            let keys = env.selected_keys();
            let gpr_class = env.constraint(keys.copy_i64).unwrap().operands[0].class;
            let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
            Self {
                env,
                keys,
                gpr_class,
                u64_ty,
            }
        }

        fn vreg(&self, id: u32, origin: VirtualRegisterOrigin) -> VirtualRegister {
            plain_virtual_register(VirtualRegisterId(id), self.gpr_class, self.u64_ty, origin)
        }

        fn inst(
            &self,
            id: u32,
            kind: SelectedInstructionKind,
            key: RegisterConstraintKey,
            ops: &[VirtualRegisterId],
        ) -> SelectedInstruction {
            let row: &RegisterInstructionConstraint = self.env.constraint(key).unwrap();
            instruction_from_constraint_row(
                SelectedInstructionId(id),
                kind,
                key,
                ops.iter()
                    .enumerate()
                    .map(|(index, &reg)| SelectedOperand {
                        operand: row.operands[index].operand,
                        virtual_register: reg,
                        access: row.operands[index].access,
                        class: row.operands[index].class,
                        fixed_view: row.operands[index].fixed_view,
                        tied_to: row.operands[index].tied_to,
                        early_clobber: row.operands[index].early_clobber,
                    })
                    .collect(),
                row,
            )
        }

        fn binding(&self, argument: u32, parameter: u32) -> SelectedValueBinding {
            SelectedValueBinding {
                semantic: ValueBinding {
                    argument: ValueId::new(u64::from(argument) + 1).unwrap(),
                    parameter: ValueId::new(u64::from(parameter) + 1).unwrap(),
                    scalar_type: self.u64_ty,
                },
                transport: SelectedValueTransport::Registers {
                    argument: VirtualRegisterId(argument),
                    parameter: VirtualRegisterId(parameter),
                },
            }
        }

        fn succ(
            &self,
            block: u32,
            source: u64,
            edge: u64,
            bindings: Vec<SelectedValueBinding>,
        ) -> SelectedSuccessor {
            SelectedSuccessor {
                block: SelectedBlockId(block),
                role: SelectedSuccessorRole::Semantic,
                source_target: BlockId::new(source).unwrap(),
                psi_edge: Some(EdgeId::new(edge).unwrap()),
                bindings,
                structural_bindings: Vec::new(),
                structural_case: None,
                work: Vec::new(),
            }
        }

        /// Builds a 4-iteration counted loop (`iv = 0..4`, `acc += iv`) where
        /// `header` materializes the bound `v_bound = 4` locally before `CompareI64(iv, v_bound)`.
        fn build_loop_with_header_bound(&self, use_bound_in_exit: bool) -> SelectedFunction {
            // v0 = init_iv (0), v1 = init_acc (0), v2 = iv_param, v3 = acc_param,
            // v4 = header bound (4), v5 = acc_next, v6 = iv_next, v7 = exit_result.
            let virtual_registers = vec![
                self.vreg(0, scratch_origin(1, 0)),
                self.vreg(1, scratch_origin(2, 0)),
                self.vreg(
                    2,
                    VirtualRegisterOrigin::BlockParameter {
                        block: SelectedBlockId(1),
                        source_value: ValueId::new(3).unwrap(),
                        parameter_index: 0,
                    },
                ),
                self.vreg(
                    3,
                    VirtualRegisterOrigin::BlockParameter {
                        block: SelectedBlockId(1),
                        source_value: ValueId::new(4).unwrap(),
                        parameter_index: 1,
                    },
                ),
                self.vreg(4, scratch_origin(4, 0)),
                self.vreg(5, scratch_origin(7, 2)),
                self.vreg(6, scratch_origin(8, 1)),
                self.vreg(7, scratch_origin(10, 2)),
            ];
            let entry = block_from_raw_ids(
                0,
                1,
                vec![
                    self.inst(
                        1,
                        SelectedInstructionKind::MaterializeI64 {
                            value: selected_instructions::SelectedInt64Immediate::unsigned(0),
                        },
                        self.keys.materialize_i64,
                        &[VirtualRegisterId(0)],
                    ),
                    self.inst(
                        2,
                        SelectedInstructionKind::MaterializeI64 {
                            value: selected_instructions::SelectedInt64Immediate::unsigned(0),
                        },
                        self.keys.materialize_i64,
                        &[VirtualRegisterId(1)],
                    ),
                ],
                SelectedTerminator::Jump {
                    instruction: self.inst(3, SelectedInstructionKind::Jump, self.keys.jump, &[]),
                    successor: self.succ(1, 2, 1, vec![self.binding(0, 2), self.binding(1, 3)]),
                },
            );
            let header = block_from_raw_ids(
                1,
                2,
                vec![
                    self.inst(
                        4,
                        SelectedInstructionKind::MaterializeI64 {
                            value: selected_instructions::SelectedInt64Immediate::unsigned(4),
                        },
                        self.keys.materialize_i64,
                        &[VirtualRegisterId(4)],
                    ),
                    self.inst(
                        5,
                        SelectedInstructionKind::CompareI64,
                        self.keys.compare_i64,
                        &[VirtualRegisterId(2), VirtualRegisterId(4)],
                    ),
                ],
                SelectedTerminator::ConditionalBranchU64LessThan {
                    instruction: self.inst(
                        6,
                        SelectedInstructionKind::ConditionalBranchU64LessThan,
                        self.keys.conditional_branch,
                        &[],
                    ),
                    when_less: self.succ(2, 3, 2, Vec::new()),
                    when_not_less: self.succ(3, 4, 3, Vec::new()),
                },
            );
            let body = block_from_raw_ids(
                2,
                3,
                vec![
                    self.inst(
                        7,
                        SelectedInstructionKind::WrappingAddI64,
                        self.keys.add_i64,
                        &[
                            VirtualRegisterId(3),
                            VirtualRegisterId(2),
                            VirtualRegisterId(5),
                        ],
                    ),
                    self.inst(
                        8,
                        SelectedInstructionKind::WrappingAddI64Immediate { offset: 1 },
                        self.keys.add_i64_immediate,
                        &[VirtualRegisterId(2), VirtualRegisterId(6)],
                    ),
                ],
                SelectedTerminator::Jump {
                    instruction: self.inst(9, SelectedInstructionKind::Jump, self.keys.jump, &[]),
                    successor: self.succ(1, 2, 4, vec![self.binding(6, 2), self.binding(5, 3)]),
                },
            );
            let exit_insts = if use_bound_in_exit {
                vec![self.inst(
                    10,
                    SelectedInstructionKind::WrappingAddI64,
                    self.keys.add_i64,
                    &[
                        VirtualRegisterId(3),
                        VirtualRegisterId(4),
                        VirtualRegisterId(7),
                    ],
                )]
            } else {
                Vec::new()
            };
            let ret_vreg = if use_bound_in_exit {
                VirtualRegisterId(7)
            } else {
                VirtualRegisterId(3)
            };
            let exit = block_from_raw_ids(
                3,
                4,
                exit_insts,
                return_terminator(
                    self.inst(
                        11,
                        SelectedInstructionKind::ReturnScalar,
                        self.keys.return_i64,
                        &[ret_vreg],
                    ),
                    5,
                ),
            );
            SelectedFunction {
                contracts: Arc::new(SelectedFunctionContracts {
                    provenance: TerminalPsiProvenance {
                        operations: std::sync::Arc::from([]),
                        edges: std::sync::Arc::from([]),
                    },
                    ..empty_contracts(MachineId::new(1).unwrap(), virtual_registers)
                }),
                entry_block: SelectedBlockId(0),
                blocks: SelectedBlocks::from(vec![entry, header, body, exit]),
            }
        }
    }

    impl LoopFixture {
        fn counted_body(&self, limit: u128, instruction_count: u32) -> SelectedFunction {
            let mut function = self.build_loop_with_header_bound(false);
            function.blocks[1].instructions[0].kind = SelectedInstructionKind::MaterializeI64 {
                value: selected_instructions::SelectedInt64Immediate::from_integer_value(
                    IntegerValue::Unsigned(limit),
                )
                .expect("selected immediate fits 64 bits"),
            };
            let step = function.blocks[2].instructions.pop().unwrap();
            let mut accumulator = 5;
            for index in 0..instruction_count - 2 {
                let destination = 8 + index;
                let instruction = 12 + index;
                function
                    .virtual_registers
                    .push(self.vreg(destination, scratch_origin(instruction, 2)));
                function.blocks[2].instructions.push(self.inst(
                    instruction,
                    SelectedInstructionKind::WrappingAddI64,
                    self.keys.add_i64,
                    &[
                        VirtualRegisterId(accumulator),
                        VirtualRegisterId(2),
                        VirtualRegisterId(destination),
                    ],
                ));
                accumulator = destination;
            }
            function.blocks[2].instructions.push(step);
            let SelectedTerminator::Jump { successor, .. } = &mut function.blocks[2].terminator
            else {
                unreachable!()
            };
            successor.bindings[1] = self.binding(accumulator, 3);
            function
        }

        fn unroll(&self, function: &mut SelectedFunction) -> bool {
            unroll_tiny_constant_loops(function, &self.env, &self.keys, self.gpr_class)
        }
    }

    #[test]
    fn unrolls_by_total_cost_across_trip_counts_and_body_sizes() {
        let fixture = LoopFixture::new();
        for (trips, body_size) in [(16, 12), (4, 32), (31, 3)] {
            let mut function = fixture.counted_body(trips, body_size);
            assert!(fixture.unroll(&mut function));
            let additions = function
                .blocks
                .iter()
                .flat_map(|block| &block.instructions)
                .filter(|instruction| instruction.kind == SelectedInstructionKind::WrappingAddI64)
                .count();
            assert_eq!(additions as u128, trips * u128::from(body_size - 1));
            assert_eq!(
                selected_instructions::invariants::verify_selected_function_invariants(&function),
                Ok(())
            );
        }
        for (trips, body_size) in [(16, 13), (4, 49), (u128::from(u64::MAX), 2)] {
            let mut function = fixture.counted_body(trips, body_size);
            let original = function.clone();
            assert!(!fixture.unroll(&mut function));
            assert_eq!(function, original);
        }
    }

    #[test]
    fn flattened_jump_chain_costs_only_its_instructions() {
        let fixture = LoopFixture::new();
        let mut function = fixture.counted_body(16, 6);
        let mut blocks: Vec<_> = function.blocks.iter().cloned().collect();
        for block_id in 4..=7 {
            let previous = if block_id == 4 {
                2
            } else {
                block_id as usize - 1
            };
            let remaining = blocks[previous].instructions.split_off(1);
            let backedge = std::mem::replace(
                &mut blocks[previous].terminator,
                SelectedTerminator::Jump {
                    instruction: fixture.inst(
                        20 + block_id,
                        SelectedInstructionKind::Jump,
                        fixture.keys.jump,
                        &[],
                    ),
                    successor: fixture.succ(
                        block_id,
                        u64::from(block_id) + 1,
                        u64::from(block_id) + 2,
                        Vec::new(),
                    ),
                },
            );
            blocks.push(block_from_raw_ids(
                block_id,
                u64::from(block_id) + 1,
                remaining,
                backedge,
            ));
        }
        function.blocks = SelectedBlocks::from(blocks);
        assert!(fixture.unroll(&mut function));
        assert_eq!(function.blocks.len(), 2);
    }

    #[test]
    fn live_through_values_can_exhaust_the_register_budget() {
        let fixture = LoopFixture::new();
        let mut function = fixture.counted_body(16, 8);
        let mut accumulator = VirtualRegisterId(3);
        for index in 0..29 {
            let input = 14 + index;
            let output = 43 + index;
            function
                .virtual_registers
                .push(fixture.vreg(input, scratch_origin(30 + index, 0)));
            function.blocks[0].instructions.push(fixture.inst(
                30 + index,
                SelectedInstructionKind::MaterializeI64 {
                    value: selected_instructions::SelectedInt64Immediate::unsigned(index.into()),
                },
                fixture.keys.materialize_i64,
                &[VirtualRegisterId(input)],
            ));
            function.blocks[3].instructions.push(fixture.inst(
                60 + index,
                SelectedInstructionKind::WrappingAddI64,
                fixture.keys.add_i64,
                &[
                    accumulator,
                    VirtualRegisterId(input),
                    VirtualRegisterId(output),
                ],
            ));
            accumulator = VirtualRegisterId(output);
        }
        for index in 0..29 {
            function
                .virtual_registers
                .push(fixture.vreg(43 + index, scratch_origin(60 + index, 2)));
        }
        selected_instructions::terminator_instruction_mut(&mut function.blocks[3].terminator)
            .operands[0]
            .virtual_register = accumulator;
        let original = function.clone();
        assert!(!fixture.unroll(&mut function));
        assert_eq!(function, original);
    }

    #[test]
    fn trip_count_rejects_last_step_wrap_in_both_domains() {
        assert!(
            compute_exact_trip_count(
                BoundComparison::UnsignedLessOrEqual,
                IntegerValue::Unsigned(u128::from(u64::MAX - 15)),
                IntegerValue::Unsigned(u128::from(u64::MAX)),
                1,
            )
            .is_none()
        );
        assert!(
            compute_exact_trip_count(
                BoundComparison::SignedLessThan,
                IntegerValue::Signed(i128::from(i64::MAX - 31)),
                IntegerValue::Signed(i128::from(i64::MAX)),
                2,
            )
            .is_none()
        );
        assert_eq!(
            compute_exact_trip_count(
                BoundComparison::SignedLessThan,
                IntegerValue::Signed(-30),
                IntegerValue::Signed(1),
                2,
            ),
            Some((16, IntegerValue::Signed(2)))
        );
    }

    #[test]
    fn refuses_unrolling_when_header_materialized_bound_is_used_after_loop() {
        let fixture = LoopFixture::new();
        let mut dead_bound = fixture.build_loop_with_header_bound(false);
        assert!(
            unroll_tiny_constant_loops(
                &mut dead_bound,
                &fixture.env,
                &fixture.keys,
                fixture.gpr_class
            ),
            "loop whose header-materialized bound is dead outside compare should unroll"
        );

        let mut live_bound = fixture.build_loop_with_header_bound(true);
        let before = live_bound.clone();
        assert!(
            !unroll_tiny_constant_loops(
                &mut live_bound,
                &fixture.env,
                &fixture.keys,
                fixture.gpr_class
            ),
            "deleting header-materialized bound still used in exit block must refuse unrolling"
        );
        assert_eq!(live_bound, before);
    }

    #[test]
    fn refuses_unrolling_multi_block_body_with_intermediate_block_parameter_bindings() {
        let fixture = LoopFixture::new();
        let mut func = fixture.build_loop_with_header_bound(false);
        // Split body (block 2) into block 2 -> block 4 -> header (block 1) with
        // a block-parameter binding on the intermediate jump `2 -> 4`.
        func.virtual_registers.push(fixture.vreg(
            8,
            VirtualRegisterOrigin::BlockParameter {
                block: SelectedBlockId(4),
                source_value: ValueId::new(9).unwrap(),
                parameter_index: 0,
            },
        ));
        let body2_step = func.blocks[2].instructions.pop().unwrap();
        func.blocks[2].terminator = SelectedTerminator::Jump {
            instruction: fixture.inst(9, SelectedInstructionKind::Jump, fixture.keys.jump, &[]),
            successor: fixture.succ(4, 5, 6, vec![fixture.binding(5, 8)]),
        };
        let latch = block_from_raw_ids(
            4,
            5,
            vec![body2_step],
            SelectedTerminator::Jump {
                instruction: fixture.inst(
                    12,
                    SelectedInstructionKind::Jump,
                    fixture.keys.jump,
                    &[],
                ),
                successor: fixture.succ(
                    1,
                    2,
                    7,
                    vec![fixture.binding(6, 2), fixture.binding(8, 3)],
                ),
            },
        );
        let mut blocks: Vec<SelectedBlock> = func.blocks.iter().cloned().collect();
        blocks.push(latch);
        func.blocks = SelectedBlocks::from(blocks);

        let before = func.clone();
        assert!(
            !unroll_tiny_constant_loops(&mut func, &fixture.env, &fixture.keys, fixture.gpr_class),
            "intermediate body block-parameter bindings must refuse straight-line unrolling"
        );
        assert_eq!(func, before);
    }

    #[test]
    fn refuses_unrolling_when_body_contains_use_def_operand() {
        let fixture = LoopFixture::new();
        let mut func = fixture.build_loop_with_header_bound(false);
        func.blocks[2].instructions[0].operands[2].access = RegisterOperandAccess::UseDef;
        let before = func.clone();
        assert!(
            !unroll_tiny_constant_loops(&mut func, &fixture.env, &fixture.keys, fixture.gpr_class),
            "two-address UseDef operand in loop body must refuse unrolling"
        );
        assert_eq!(func, before);
    }

    #[test]
    fn refuses_unrolling_when_exit_block_reads_live_flags_from_header_compare() {
        let fixture = LoopFixture::new();
        let mut func = fixture.build_loop_with_header_bound(false);
        // Exit block reads NZCV produced by header's CompareI64 via SelectI64.
        let select_key = fixture.keys.select_i64.unwrap();
        func.blocks[3].instructions.push(fixture.inst(
            13,
            SelectedInstructionKind::SelectI64 {
                condition: selected_instructions::SelectI64Condition::Equal,
            },
            select_key,
            &[
                VirtualRegisterId(3),
                VirtualRegisterId(0),
                VirtualRegisterId(7),
            ],
        ));
        let before = func.clone();
        assert!(
            !unroll_tiny_constant_loops(&mut func, &fixture.env, &fixture.keys, fixture.gpr_class),
            "exit block reading live-on-entry flags from deleted header compare must refuse unrolling"
        );
        assert_eq!(func, before);
    }

    #[test]
    fn refuses_unrolling_when_origin_anchors_to_deleted_instruction_or_backedge_param_not_header() {
        let fixture = LoopFixture::new();

        // Case 1: surviving vreg anchored to header CompareI64 (instruction id 5).
        let mut anchored = fixture.build_loop_with_header_bound(false);
        anchored
            .virtual_registers
            .push(fixture.vreg(8, scratch_origin(5, 0)));
        anchored.blocks[3].instructions.push(fixture.inst(
            13,
            SelectedInstructionKind::CopyI64,
            fixture.keys.copy_i64,
            &[VirtualRegisterId(8), VirtualRegisterId(7)],
        ));
        let before = anchored.clone();
        assert!(
            !unroll_tiny_constant_loops(
                &mut anchored,
                &fixture.env,
                &fixture.keys,
                fixture.gpr_class
            ),
            "surviving vreg anchored to deleted header compare must refuse unrolling"
        );
        assert_eq!(anchored, before);

        // Case 2: backedge-updated parameter whose origin belongs to a different block.
        let mut foreign_param = fixture.build_loop_with_header_bound(false);
        foreign_param.virtual_registers[3].origin = VirtualRegisterOrigin::BlockParameter {
            block: SelectedBlockId(0),
            source_value: ValueId::new(4).unwrap(),
            parameter_index: 1,
        };
        let before_foreign = foreign_param.clone();
        assert!(
            !unroll_tiny_constant_loops(
                &mut foreign_param,
                &fixture.env,
                &fixture.keys,
                fixture.gpr_class
            ),
            "backedge parameter not owned by loop header must refuse unrolling"
        );
        assert_eq!(foreign_param, before_foreign);
    }

    #[test]
    fn remap_successor_arguments_remaps_borrowed_case_pointer() {
        let fixture = LoopFixture::new();
        let mut succ = fixture.succ(3, 4, 3, Vec::new());
        succ.structural_case = Some(selected_instructions::SelectedStructuralCaseEdge {
            source: selected_instructions::SelectedCaseDispatchSource::Borrowed {
                place: semantic_vocabulary::PlaceId::new(1).unwrap(),
                pointer: VirtualRegisterId(3),
                byte_size: 16,
            },
            case: semantic_vocabulary::StructuralCaseId::new(1).unwrap(),
            case_tag: 0,
            payloads: Vec::new(),
            cleanup_actions: Vec::new(),
        });
        let mut remap = StampMap::new();
        remap.insert(3, VirtualRegisterId(9));
        remap_successor_arguments(&mut succ, &remap);
        assert!(matches!(
            succ.structural_case.as_ref().map(|edge| edge.source),
            Some(
                selected_instructions::SelectedCaseDispatchSource::Borrowed {
                    pointer: VirtualRegisterId(9),
                    ..
                }
            )
        ));
    }

    #[test]
    fn unroll_guards_inlined_obligations_header_terminator_and_trapping_body_ops() {
        let mut facts = selected_instructions::SelectedPayloads::default();
        let fixture = LoopFixture::new();

        // Positive baseline: clean loop unrolls.
        let mut clean = fixture.build_loop_with_header_bound(false);
        assert!(
            unroll_tiny_constant_loops(&mut clean, &fixture.env, &fixture.keys, fixture.gpr_class),
            "clean constant-bound loop should unroll"
        );

        // Negative 1: header terminator carrying an obligation must refuse unrolling.
        let mut header_term_obl = fixture.build_loop_with_header_bound(false);
        super::cleanup::term_prov_mut(&mut header_term_obl.blocks[1].terminator)
            .push_obligation(semantic_vocabulary::ObligationId::new(1).unwrap());
        assert!(
            !unroll_tiny_constant_loops(
                &mut header_term_obl,
                &fixture.env,
                &fixture.keys,
                fixture.gpr_class
            ),
            "header terminator carrying obligations must refuse unrolling"
        );

        // Negative 2: header compare carrying `inlined_obligations` must refuse unrolling.
        let mut cmp_inlined_obl = fixture.build_loop_with_header_bound(false);
        cmp_inlined_obl.blocks[1]
            .instructions
            .last_mut()
            .expect("header compare")
            .provenance
            .push_inlined_obligation(
                semantic_vocabulary::MachineId::new(9).unwrap(),
                semantic_vocabulary::ObligationId::new(2).unwrap(),
            );
        assert!(
            !unroll_tiny_constant_loops(
                &mut cmp_inlined_obl,
                &fixture.env,
                &fixture.keys,
                fixture.gpr_class
            ),
            "header compare carrying inlined_obligations must refuse unrolling"
        );

        // Negative 3: body instruction carrying `inlined_obligations` must refuse unrolling.
        let mut body_inlined_obl = fixture.build_loop_with_header_bound(false);
        body_inlined_obl.blocks[2].instructions[0]
            .provenance
            .push_inlined_obligation(
                semantic_vocabulary::MachineId::new(9).unwrap(),
                semantic_vocabulary::ObligationId::new(3).unwrap(),
            );
        assert!(
            !unroll_tiny_constant_loops(
                &mut body_inlined_obl,
                &fixture.env,
                &fixture.keys,
                fixture.gpr_class
            ),
            "body instruction carrying inlined_obligations must refuse unrolling"
        );

        // Negative 4: trapping body instruction (`ExactRemainderI64`) must refuse unrolling.
        let mut trap_body = fixture.build_loop_with_header_bound(false);
        trap_body
            .virtual_registers
            .push(fixture.vreg(9, scratch_origin(90, 2)));
        trap_body.blocks[2].instructions.insert(
            0,
            fixture.inst(
                90,
                SelectedInstructionKind::ExactRemainderI64 {
                    obligation: semantic_vocabulary::ObligationId::new(4).unwrap(),
                    accepted_fact: facts.exact_facts.push(
                        optimization_core::AcceptedObligationFactIdentity::from_bytes([1; 32]),
                    ),
                },
                fixture.keys.add_i64,
                &[
                    VirtualRegisterId(2),
                    VirtualRegisterId(3),
                    VirtualRegisterId(9),
                ],
            ),
        );
        assert!(
            !unroll_tiny_constant_loops(
                &mut trap_body,
                &fixture.env,
                &fixture.keys,
                fixture.gpr_class
            ),
            "trapping body instruction must refuse unrolling"
        );
    }

    #[test]
    fn unroll_upgrades_exit_edge_origins_and_guards_conflicting_edge_remaps_and_early_clobber() {
        let fixture = LoopFixture::new();
        let make_liveness_valid_loop = |bind_exit_param: bool, bind_conflicting_param: bool| {
            let mut func = fixture.build_loop_with_header_bound(false);
            let contracts = Arc::make_mut(&mut func.contracts);
            // Give entry constants `InstructionResult` origins matching `binding(0, 2)` and
            // `binding(1, 3)` (`ValueId(1)` and `ValueId(2)`), and populate `definition_site`
            // on block parameters so `analyze_liveness` validates the full function.
            contracts.virtual_registers[0].origin = result_origin(1, 1);
            contracts.virtual_registers[1].origin = result_origin(2, 2);
            contracts.virtual_registers[2].definition_site = Some(
                operation_evidence::provenance::ValueDefinitionSite::BlockParameter {
                    block: BlockId::new(2).unwrap(),
                    position: 0,
                },
            );
            contracts.virtual_registers[3].definition_site = Some(
                operation_evidence::provenance::ValueDefinitionSite::BlockParameter {
                    block: BlockId::new(2).unwrap(),
                    position: 1,
                },
            );
            contracts.virtual_registers[5].origin = result_origin(7, 6);
            contracts.virtual_registers[6].origin = result_origin(8, 7);

            if bind_exit_param {
                let exit_parameter = VirtualRegisterId(8);
                contracts.virtual_registers.push(VirtualRegister {
                    id: exit_parameter,
                    class: fixture.gpr_class,
                    scalar_type: fixture.u64_ty,
                    origin: VirtualRegisterOrigin::BlockParameter {
                        block: SelectedBlockId(3),
                        source_value: ValueId::new(9).unwrap(),
                        parameter_index: 0,
                    },
                    definition_site: Some(
                        operation_evidence::provenance::ValueDefinitionSite::BlockParameter {
                            block: BlockId::new(4).unwrap(),
                            position: 0,
                        },
                    ),
                    entry_fixed_view: None,
                });
                if let SelectedTerminator::ConditionalBranchU64LessThan { when_not_less, .. } =
                    &mut func.blocks[1].terminator
                {
                    when_not_less.bindings.push(fixture.binding(3, 8));
                }
                if let SelectedTerminator::Return { instruction, .. } =
                    &mut func.blocks[3].terminator
                {
                    instruction.operands[0].virtual_register = exit_parameter;
                }
            }

            if bind_conflicting_param {
                // Add a second header parameter `v9` (`ValueId(10)`) initialized to `v1` and
                // updated on the backedge to the SAME `v5` (`acc_next`) as `v3`, then pass BOTH
                // `v3` (`ValueId(4)`) and `v9` (`ValueId(10)`) to exit block parameters `v8` and
                // `v10`. One fresh unrolled vreg cannot simultaneously carry two distinct
                // `source_value`s on the exit edge, so unrolling must refuse.
                let extra_header_parameter = VirtualRegisterId(9);
                let extra_exit_parameter = VirtualRegisterId(10);
                let contracts = Arc::make_mut(&mut func.contracts);
                contracts.virtual_registers.push(VirtualRegister {
                    id: extra_header_parameter,
                    class: fixture.gpr_class,
                    scalar_type: fixture.u64_ty,
                    origin: VirtualRegisterOrigin::BlockParameter {
                        block: SelectedBlockId(1),
                        source_value: ValueId::new(10).unwrap(),
                        parameter_index: 2,
                    },
                    definition_site: Some(
                        operation_evidence::provenance::ValueDefinitionSite::BlockParameter {
                            block: BlockId::new(2).unwrap(),
                            position: 2,
                        },
                    ),
                    entry_fixed_view: None,
                });
                contracts.virtual_registers.push(VirtualRegister {
                    id: extra_exit_parameter,
                    class: fixture.gpr_class,
                    scalar_type: fixture.u64_ty,
                    origin: VirtualRegisterOrigin::BlockParameter {
                        block: SelectedBlockId(3),
                        source_value: ValueId::new(11).unwrap(),
                        parameter_index: 1,
                    },
                    definition_site: Some(
                        operation_evidence::provenance::ValueDefinitionSite::BlockParameter {
                            block: BlockId::new(4).unwrap(),
                            position: 1,
                        },
                    ),
                    entry_fixed_view: None,
                });
                if let SelectedTerminator::Jump { successor, .. } = &mut func.blocks[0].terminator {
                    successor.bindings.push(fixture.binding(1, 9));
                }
                if let SelectedTerminator::Jump { successor, .. } = &mut func.blocks[2].terminator {
                    successor.bindings.push(fixture.binding(5, 9));
                }
                if let SelectedTerminator::ConditionalBranchU64LessThan { when_not_less, .. } =
                    &mut func.blocks[1].terminator
                {
                    when_not_less.bindings.push(fixture.binding(9, 10));
                }
            }

            func
        };

        let make_program = |func: SelectedFunction| {
            let work_schedule = semantic_vocabulary::WorkScheduleIdentity::new(2).unwrap();
            selected_instructions::SelectedProgram {
                plan: Arc::new(selected_instructions::SelectedInstructionPlan {
                    contracts: Arc::new(selected_instructions::SelectedProgramContracts::default()),
                    psi: terminal_psi::TerminalPsiIdentity {
                        vocabulary_marker: terminal_psi::VocabularyMarker::CURRENT,
                        program_fingerprint: terminal_psi::SemanticFingerprint::from_bytes([1; 32]),
                    },
                    work_schedule,
                    target: NativeTarget::linux_arm64(),
                    entry: func.machine,
                    functions: selected_instructions::SelectedFunctions::from(vec![func]),
                }),
                optimization_unit: optimization_core::OptimizationUnitIdentity::from_bytes([3; 32]),
                work_schedule,
            }
        };

        // Positive: unrolling with a remapped header parameter bound on the exit edge upgrades
        // the unrolled accumulator def to `InstructionResult` and passes both structural
        // invariants and `analyze_liveness`.
        let mut with_exit_binding = make_liveness_valid_loop(true, false);
        assert!(
            selected_instruction_analyses::liveness::analyze_liveness(&make_program(
                with_exit_binding.clone()
            ))
            .is_ok(),
            "baseline fixture must pass analyze_liveness before unrolling"
        );
        assert!(
            unroll_tiny_constant_loops(
                &mut with_exit_binding,
                &fixture.env,
                &fixture.keys,
                fixture.gpr_class
            ),
            "loop with exit-edge register binding should unroll cleanly"
        );
        assert_eq!(
            selected_instructions::invariants::verify_selected_function_invariants(
                &with_exit_binding
            ),
            Ok(()),
            "unrolled function must satisfy selected-function invariants"
        );
        assert!(
            selected_instruction_analyses::liveness::analyze_liveness(&make_program(
                with_exit_binding
            ))
            .is_ok(),
            "unrolled function with exit-edge binding must pass analyze_liveness"
        );

        // Negative 1: two remapped header parameters sharing one fresh final vreg with distinct
        // exit-edge `source_value`s must refuse unrolling.
        let mut conflicting = make_liveness_valid_loop(true, true);
        assert!(
            !unroll_tiny_constant_loops(
                &mut conflicting,
                &fixture.env,
                &fixture.keys,
                fixture.gpr_class
            ),
            "conflicting exit-edge source_values sharing one fresh def must refuse unrolling"
        );

        // Negative 2: an `early_clobber` body operand must refuse unrolling.
        let mut early_clobber_body = fixture.build_loop_with_header_bound(false);
        early_clobber_body.blocks[2].instructions[0].operands[2].early_clobber = true;
        assert!(
            !unroll_tiny_constant_loops(
                &mut early_clobber_body,
                &fixture.env,
                &fixture.keys,
                fixture.gpr_class
            ),
            "body instruction with early_clobber operand must refuse unrolling"
        );
    }

    #[test]
    fn unroll_refuses_body_live_on_entry_flags_and_header_implicit_effects() {
        let fixture = LoopFixture::new();
        let cmp_row = fixture
            .env
            .constraint(fixture.keys.compare_i64)
            .expect("compare_i64");
        let flag_unit = cmp_row.implicit_defs[0];

        // Positive baseline: clean loop unrolls.
        let mut clean = fixture.build_loop_with_header_bound(false);
        assert!(
            unroll_tiny_constant_loops(&mut clean, &fixture.env, &fixture.keys, fixture.gpr_class),
            "baseline loop without body flag reader should unroll"
        );

        // Negative 1: body instruction reading live-on-entry flags from header compare must block unrolling.
        let mut body_reads_flags = fixture.build_loop_with_header_bound(false);
        body_reads_flags.blocks[2].instructions[0]
            .implicit_uses
            .push(flag_unit);
        assert!(
            !unroll_tiny_constant_loops(
                &mut body_reads_flags,
                &fixture.env,
                &fixture.keys,
                fixture.gpr_class
            ),
            "must not delete header compare when loop body reads live-on-entry flags"
        );

        // Negative 2: header compare with non-empty implicit_uses must block unrolling.
        let mut cmp_uses_flags = fixture.build_loop_with_header_bound(false);
        cmp_uses_flags.blocks[1]
            .instructions
            .last_mut()
            .unwrap()
            .implicit_uses
            .push(flag_unit);
        assert!(
            !unroll_tiny_constant_loops(
                &mut cmp_uses_flags,
                &fixture.env,
                &fixture.keys,
                fixture.gpr_class
            ),
            "header compare with non-empty implicit_uses must refuse unrolling"
        );

        // Negative 3: header setup MaterializeI64 with non-empty clobbers must block unrolling.
        let mut mat_clobbers = fixture.build_loop_with_header_bound(false);
        mat_clobbers.blocks[1].instructions[0]
            .clobbers
            .push(flag_unit);
        assert!(
            !unroll_tiny_constant_loops(
                &mut mat_clobbers,
                &fixture.env,
                &fixture.keys,
                fixture.gpr_class
            ),
            "header MaterializeI64 with non-empty clobbers must refuse unrolling"
        );
    }
}
