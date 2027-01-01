// Threads constant-boolean predecessors past short-circuit join blocks and fuses materialized boolean checks back onto live CPU flags.

use super::*;

pub(super) fn is_conditional_branch(terminator: &SelectedTerminator) -> bool {
    matches!(
        terminator,
        SelectedTerminator::ConditionalBranch { .. }
            | SelectedTerminator::ConditionalBranchZero { .. }
            | SelectedTerminator::ConditionalBranchU64LessThan { .. }
            | SelectedTerminator::ConditionalBranchI64LessThan { .. }
            | SelectedTerminator::ConditionalBranchU64GreaterOrEqual { .. }
            | SelectedTerminator::ConditionalBranchI64GreaterOrEqual { .. }
            | SelectedTerminator::ConditionalBranchU64LessOrEqual { .. }
            | SelectedTerminator::ConditionalBranchU64GreaterThan { .. }
    )
}

pub(super) fn has_live_value_bindings(succ: &selected_instructions::SelectedSuccessor) -> bool {
    succ.bindings
        .iter()
        .any(|binding| binding.transport != SelectedValueTransport::Unused)
}

/// Thread predecessors that jump to a boolean-branch join block `J` with a
/// compile-time constant (`MaterializeI64`) directly to `J`'s matching target
/// (`when_nonzero` for non-zero, `when_zero` for zero), deleting the dead
/// constant materialization.
///
/// Short-circuit `&&` / `||` chains lower each short-circuiting arm into an
/// `EdgeTransfer` block that materializes `0` or `1` and jumps to `ShortCircuitJoin`,
/// where `ShortCircuitJoin` only tests its boolean block parameter with
/// `CompareI64Zero` and branches. Threading those constant arms empties the
/// `EdgeTransfer` blocks (so `BypassEmptyBranchEdge` redirects the earlier
/// branches directly to the final target) and reduces `ShortCircuitJoin` to a
/// single predecessor (so jump contraction folds it into the final arm and
/// `fuse_materialized_boolean_branches` removes the remaining `cset` + `cmp #0`).
pub(super) fn thread_boolean_joins(
    function: &mut SelectedFunction,
    has_mem_access: &[bool],
    removed: &mut [bool],
) -> bool {
    use register_model::RegisterOperandAccess;
    use selected_instructions::{
        SelectedAddressBase, SelectedCaseDispatchSource, SelectedCasePayloadTransport,
        SelectedInstructionProvenanceData, SelectedStructuralTransport, SelectedSuccessor,
    };

    let vreg_count = function.virtual_registers.len();
    if vreg_count == 0 || function.blocks.len() < 2 || function.payloads.has_secret_registers() {
        return false;
    }

    // Fast pre-check: any non-removed source block ending in `CompareI64Zero` +
    // plain semantic `ConditionalBranch{,Zero}`?
    let has_join_candidate = function
        .blocks
        .iter()
        .enumerate()
        .any(|(block_pos, block)| {
            if removed[block_pos]
                || block.id == function.entry_block
                || !matches!(block.origin, SelectedBlockOrigin::Source(_))
            {
                return false;
            }
            let (j_term, when_true, when_false, expected_kind) = match &block.terminator {
                SelectedTerminator::ConditionalBranch {
                    instruction,
                    when_nonzero,
                    when_zero,
                } => (
                    instruction,
                    when_nonzero,
                    when_zero,
                    SelectedInstructionKind::ConditionalBranchNonZero,
                ),
                SelectedTerminator::ConditionalBranchZero {
                    instruction,
                    when_zero,
                    when_nonzero,
                } => (
                    instruction,
                    when_nonzero,
                    when_zero,
                    SelectedInstructionKind::ConditionalBranchZero,
                ),
                SelectedTerminator::EliminateEmpty { .. }
                | SelectedTerminator::InvokeNoNormal { .. }
                | SelectedTerminator::OperationInvokeNoNormal { .. }
                | SelectedTerminator::OperationTrap { .. }
                | SelectedTerminator::Crash { .. }
                | SelectedTerminator::PrivilegeExit { .. }
                | SelectedTerminator::HostedExitProcess { .. }
                | SelectedTerminator::Jump { .. }
                | SelectedTerminator::ConditionalBranchU64LessThan { .. }
                | SelectedTerminator::ConditionalBranchI64LessThan { .. }
                | SelectedTerminator::ConditionalBranchU64GreaterOrEqual { .. }
                | SelectedTerminator::ConditionalBranchI64GreaterOrEqual { .. }
                | SelectedTerminator::ConditionalBranchU64LessOrEqual { .. }
                | SelectedTerminator::ConditionalBranchU64GreaterThan { .. }
                | SelectedTerminator::Return { .. }
                | SelectedTerminator::TailCall { .. } => return false,
            };
            j_term.kind == expected_kind
                && j_term.operands.is_empty()
                && when_true.block != block.id
                && when_false.block != block.id
                && when_true.role == SelectedSuccessorRole::Semantic
                && when_false.role == SelectedSuccessorRole::Semantic
                && block
                    .instructions
                    .last()
                    .is_some_and(|inst| inst.kind == SelectedInstructionKind::CompareI64Zero)
        });
    if !has_join_candidate {
        return false;
    }

    let max_block_id = function
        .blocks
        .iter()
        .map(|block| block.id.0 as usize)
        .max()
        .unwrap_or(0);
    let mut id_to_pos = vec![usize::MAX; max_block_id + 1];
    for (block_pos, block) in function.blocks.iter().enumerate() {
        if !removed[block_pos] {
            id_to_pos[block.id.0 as usize] = block_pos;
        }
    }

    let mut pred_counts = vec![0u32; function.blocks.len()];
    let mut block_param_counts = vec![0u32; function.blocks.len()];
    let mut uses = vec![0u32; vreg_count];
    let bump = |uses: &mut [u32], reg: VirtualRegisterId, amount: u32| {
        if let Some(slot) = uses.get_mut(reg.0 as usize) {
            *slot = slot.saturating_add(amount);
        }
    };

    for vreg in &function.virtual_registers {
        match vreg.origin {
            VirtualRegisterOrigin::BlockParameter { block, .. } => {
                let block_pos = id_to_pos
                    .get(block.0 as usize)
                    .copied()
                    .unwrap_or(usize::MAX);
                if block_pos != usize::MAX {
                    block_param_counts[block_pos] = block_param_counts[block_pos].saturating_add(1);
                }
            }
            VirtualRegisterOrigin::SpillAddress { register, .. } => {
                bump(&mut uses, register, 2);
                bump(&mut uses, vreg.id, 2);
            }
            VirtualRegisterOrigin::ActivationOwner
            | VirtualRegisterOrigin::EntryParameter { .. }
            | VirtualRegisterOrigin::StructuralParameter { .. } => {
                bump(&mut uses, vreg.id, 2);
            }
            VirtualRegisterOrigin::InstructionScratch { .. }
            | VirtualRegisterOrigin::StructuralObservation { .. }
            | VirtualRegisterOrigin::ScalarAbiAddress { .. }
            | VirtualRegisterOrigin::AbiTransport { .. }
            | VirtualRegisterOrigin::InstructionResult { .. } => {}
        }
        if vreg.entry_fixed_view.is_some() {
            bump(&mut uses, vreg.id, 2);
        }
    }

    for (block_pos, block) in function.blocks.iter().enumerate() {
        if removed[block_pos] {
            continue;
        }
        for inst in block
            .instructions
            .iter()
            .chain(std::iter::once(terminator_instruction(&block.terminator)))
        {
            for operand in &inst.operands {
                if matches!(
                    operand.access,
                    RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
                ) {
                    bump(&mut uses, operand.virtual_register, 1);
                }
            }
        }
        for succ in crate::instruction_selection::selection::transport::TerminatorSuccessors::from_terminator(&block.terminator) {
            let destination = id_to_pos
                .get(succ.block.0 as usize)
                .copied()
                .unwrap_or(usize::MAX);
            if destination != usize::MAX {
                pred_counts[destination] = pred_counts[destination].saturating_add(1);
            }
            for binding in &succ.bindings {
                if let SelectedValueTransport::Registers { argument, .. } = binding.transport {
                    bump(&mut uses, argument, 1);
                }
            }
            for binding in &succ.structural_bindings {
                match binding.transport {
                    SelectedStructuralTransport::Address {
                        base: SelectedAddressBase::Register(reg),
                        ..
                    }
                    | SelectedStructuralTransport::ScalarReference {
                        base: SelectedAddressBase::Register(reg),
                        ..
                    }
                    | SelectedStructuralTransport::WholeValue { argument: reg, .. } => {
                        bump(&mut uses, reg, 2);
                    }
                    SelectedStructuralTransport::Address {
                        base: SelectedAddressBase::Local(_),
                        ..
                    }
                    | SelectedStructuralTransport::ScalarReference {
                        base: SelectedAddressBase::Local(_),
                        ..
                    }
                    | SelectedStructuralTransport::Unused => {}
                }
            }
            if let Some(case) = &succ.structural_case {
                if let SelectedCaseDispatchSource::Borrowed { pointer, .. } = case.source {
                    bump(&mut uses, pointer, 2);
                }
                for payload in &case.payloads {
                    if let SelectedCasePayloadTransport::Registers { argument, .. } =
                        payload.transport
                    {
                        bump(&mut uses, argument, 2);
                    }
                }
            }
        }
    }

    struct BooleanJoin {
        j_pos: usize,                  // Position of join block `J` in `function.blocks`.
        j_id: SelectedBlockId,         // Block ID of `J`.
        param: VirtualRegisterId,      // Sole boolean `BlockParameter` tested by `J`.
        when_true: SelectedSuccessor,  // Successor taken when `param != 0`.
        when_false: SelectedSuccessor, // Successor taken when `param == 0`.
        when_true_uses_param: bool,    // Whether `when_true.bindings` forwards `param`.
        when_false_uses_param: bool,   // Whether `when_false.bindings` forwards `param`.
        prov_no_work: SelectedInstructionProvenanceData, // Combined ops/values/edges from `J` (work stored separately).
        work: Vec<operation_evidence::provenance::WorkSettlement>, // Work settlements from `J` to replay on threaded edges.
    }

    // Encoded as `instruction_index.saturating_add(1)` with `0` marking no settlement.
    let max_settlement_idx: Vec<u32> = if function.boundary_settlements.is_empty() {
        Vec::new()
    } else {
        let mut table = vec![0u32; function.blocks.len()];
        for settlement in &function.boundary_settlements {
            let block_pos = id_to_pos
                .get(settlement.block.0 as usize)
                .copied()
                .unwrap_or(usize::MAX);
            if block_pos != usize::MAX {
                let encoded = settlement.instruction_index.saturating_add(1);
                table[block_pos] = table[block_pos].max(encoded);
            }
        }
        table
    };

    let origin_index =
        selected_instructions::compaction::OriginInstructionIndex::from_function(function);
    let mut joins: Vec<BooleanJoin> = Vec::new();
    for (j_pos, block) in function.blocks.iter().enumerate() {
        if removed[j_pos]
            || block.id == function.entry_block
            || !matches!(block.origin, SelectedBlockOrigin::Source(_))
            || block_param_counts[j_pos] != 1
            || pred_counts[j_pos] == 0
            || max_settlement_idx.get(j_pos).copied().unwrap_or(0) != 0
        {
            continue;
        }
        let (j_term, when_true, when_false, expected_kind) = match &block.terminator {
            SelectedTerminator::ConditionalBranch {
                instruction,
                when_nonzero,
                when_zero,
            } => (
                instruction,
                when_nonzero,
                when_zero,
                SelectedInstructionKind::ConditionalBranchNonZero,
            ),
            SelectedTerminator::ConditionalBranchZero {
                instruction,
                when_zero,
                when_nonzero,
            } => (
                instruction,
                when_nonzero,
                when_zero,
                SelectedInstructionKind::ConditionalBranchZero,
            ),
            SelectedTerminator::EliminateEmpty { .. }
            | SelectedTerminator::InvokeNoNormal { .. }
            | SelectedTerminator::OperationInvokeNoNormal { .. }
            | SelectedTerminator::OperationTrap { .. }
            | SelectedTerminator::Crash { .. }
            | SelectedTerminator::PrivilegeExit { .. }
            | SelectedTerminator::HostedExitProcess { .. }
            | SelectedTerminator::Jump { .. }
            | SelectedTerminator::ConditionalBranchU64LessThan { .. }
            | SelectedTerminator::ConditionalBranchI64LessThan { .. }
            | SelectedTerminator::ConditionalBranchU64GreaterOrEqual { .. }
            | SelectedTerminator::ConditionalBranchI64GreaterOrEqual { .. }
            | SelectedTerminator::ConditionalBranchU64LessOrEqual { .. }
            | SelectedTerminator::ConditionalBranchU64GreaterThan { .. }
            | SelectedTerminator::Return { .. }
            | SelectedTerminator::TailCall { .. } => continue,
        };
        if j_term.kind != expected_kind
            || !j_term.operands.is_empty()
            || !j_term.clobbers.is_empty()
            || j_term.provenance.has_any_obligations()
            || origin_index.has_any(j_term.id)
            || has_mem_access
                .get(j_term.id.0 as usize)
                .copied()
                .unwrap_or(false)
            || when_true.block == block.id
            || when_false.block == block.id
            || when_true.role != SelectedSuccessorRole::Semantic
            || when_false.role != SelectedSuccessorRole::Semantic
            || has_live_structural_bindings(when_true)
            || has_live_structural_bindings(when_false)
            || when_true.structural_case.is_some()
            || when_false.structural_case.is_some()
        {
            continue;
        }
        let Some(cmp) = block.instructions.last() else {
            continue;
        };
        if cmp.kind != SelectedInstructionKind::CompareI64Zero
            || cmp.operands.len() != 1
            || cmp.operands[0].access != RegisterOperandAccess::Use
            || cmp.operands[0].fixed_view.is_some()
            || cmp.operands[0].tied_to.is_some()
            || cmp.operands[0].early_clobber
            || !cmp.implicit_uses.is_empty()
            || cmp.provenance.has_any_obligations()
            || origin_index.has_any(cmp.id)
            || has_mem_access
                .get(cmp.id.0 as usize)
                .copied()
                .unwrap_or(false)
        {
            continue;
        }
        // Walk backwards through any pure `CopyI64` chain covering the entire
        // block down to index 0, verifying every intermediate register has a
        // single use (inside `block`) and ends at `block`'s `BlockParameter`.
        let mut current_reg = cmp.operands[0].virtual_register;
        let mut valid_chain = true;
        for inst in block.instructions[..block.instructions.len() - 1]
            .iter()
            .rev()
        {
            if inst.kind == SelectedInstructionKind::CopyI64
                && inst.operands.len() == 2
                && inst.operands[0].access == RegisterOperandAccess::Use
                && inst.operands[1].access == RegisterOperandAccess::Def
                && inst.operands[0].fixed_view.is_none()
                && inst.operands[1].fixed_view.is_none()
                && inst.operands[0].tied_to.is_none()
                && inst.operands[1].tied_to.is_none()
                && !inst.operands[0].early_clobber
                && !inst.operands[1].early_clobber
                && inst.operands[1].virtual_register == current_reg
                && inst.implicit_uses.is_empty()
                && inst.implicit_defs.is_empty()
                && inst.clobbers.is_empty()
                && !inst.provenance.has_any_obligations()
                && !origin_index.has_other(inst.id, current_reg)
                && !has_mem_access
                    .get(inst.id.0 as usize)
                    .copied()
                    .unwrap_or(false)
                && uses.get(current_reg.0 as usize).copied().unwrap_or(2) == 1
            {
                current_reg = inst.operands[0].virtual_register;
            } else {
                valid_chain = false;
                break;
            }
        }
        if !valid_chain {
            continue;
        }
        let Some(vreg) = function.virtual_registers.get(current_reg.0 as usize) else {
            continue;
        };
        let count_param_uses = |succ: &SelectedSuccessor| -> u32 {
            let mut count = 0u32;
            for binding in &succ.bindings {
                if let SelectedValueTransport::Registers { argument, .. } = binding.transport
                    && argument == current_reg
                {
                    count = count.saturating_add(1);
                }
            }
            count
        };
        let true_param_uses = count_param_uses(when_true);
        let false_param_uses = count_param_uses(when_false);
        let expected_uses = 1u32
            .saturating_add(true_param_uses)
            .saturating_add(false_param_uses);
        if !matches!(
            vreg.origin,
            VirtualRegisterOrigin::BlockParameter {
                block: param_block, ..
            } if param_block == block.id
        ) || uses
            .get(current_reg.0 as usize)
            .copied()
            .unwrap_or(u32::MAX)
            != expected_uses
        {
            continue;
        }

        let mut prov_no_work = SelectedInstructionProvenanceData::default();
        let mut work = Vec::new();
        for inst in block.instructions.iter().chain(std::iter::once(j_term)) {
            let data = &inst.provenance;
            prov_no_work
                .operations
                .extend_from_slice(data.operations_slice());
            prov_no_work.values.extend_from_slice(data.values_slice());
            prov_no_work.edges.extend_from_slice(data.edges_slice());
            work.extend_from_slice(data.work_slice());
        }
        joins.push(BooleanJoin {
            j_pos,
            j_id: block.id,
            param: current_reg,
            when_true: when_true.clone(),
            when_false: when_false.clone(),
            when_true_uses_param: true_param_uses != 0,
            when_false_uses_param: false_param_uses != 0,
            prov_no_work,
            work,
        });
    }

    if joins.is_empty() {
        return false;
    }

    // Index join candidates densely by block position for O(1) predecessor lookup.
    let mut join_at_pos = vec![usize::MAX; function.blocks.len()];
    for (join_index, join) in joins.iter().enumerate() {
        join_at_pos[join.j_pos] = join_index;
    }

    let mut any_threaded = false;
    for p_pos in 0..function.blocks.len() {
        if removed[p_pos] {
            continue;
        }
        let (j_idx, arg) = {
            let p_block = &function.blocks[p_pos];
            let SelectedTerminator::Jump {
                instruction: p_jump,
                successor: p_succ,
            } = &p_block.terminator
            else {
                continue;
            };
            // Only thread `Semantic` jumps or `EdgeTransferContinuation` jumps from
            // `EdgeTransfer` blocks (never `OperationContinuation` / `CaseDispatchContinuation`).
            let role_ok = p_succ.role == SelectedSuccessorRole::Semantic
                || (matches!(p_block.origin, SelectedBlockOrigin::EdgeTransfer { .. })
                    && p_succ.role == SelectedSuccessorRole::EdgeTransferContinuation);
            if !role_ok
                || !jump_instruction_is_plain(p_jump, has_mem_access)
                || has_live_structural_bindings(p_succ)
                || p_succ.structural_case.is_some()
            {
                continue;
            }
            let target_pos = id_to_pos
                .get(p_succ.block.0 as usize)
                .copied()
                .unwrap_or(usize::MAX);
            if target_pos == usize::MAX || target_pos == p_pos {
                continue;
            }
            let j_idx = join_at_pos[target_pos];
            if j_idx == usize::MAX {
                continue;
            }
            let expected_param = joins[j_idx].param;
            let mut found_arg = None;
            let mut multiple_or_other = false;
            for binding in &p_succ.bindings {
                if let SelectedValueTransport::Registers {
                    argument,
                    parameter,
                } = binding.transport
                {
                    if parameter == expected_param && found_arg.is_none() {
                        found_arg = Some(argument);
                    } else {
                        multiple_or_other = true;
                        break;
                    }
                }
            }
            let Some(arg) = found_arg else {
                continue;
            };
            if multiple_or_other {
                continue;
            }
            (j_idx, arg)
        };

        // Walk backwards through any trailing single-use `CopyI64` chain (such as
        // `edge_transfers`' snapshot/transfer copies) to reach `MaterializeI64`.
        let mut cur_reg = arg;
        let mut scan = function.blocks[p_pos].instructions.len();
        while scan > 0 {
            let prev = &function.blocks[p_pos].instructions[scan - 1];
            if prev.kind == SelectedInstructionKind::CopyI64
                && prev.operands.len() == 2
                && prev.operands[0].access == RegisterOperandAccess::Use
                && prev.operands[1].access == RegisterOperandAccess::Def
                && prev.operands[0].fixed_view.is_none()
                && prev.operands[1].fixed_view.is_none()
                && prev.operands[0].tied_to.is_none()
                && prev.operands[1].tied_to.is_none()
                && !prev.operands[0].early_clobber
                && !prev.operands[1].early_clobber
                && prev.operands[1].virtual_register == cur_reg
                && prev.implicit_uses.is_empty()
                && prev.implicit_defs.is_empty()
                && prev.clobbers.is_empty()
                && !prev.provenance.has_any_obligations()
                && !origin_index.has_other(prev.id, cur_reg)
                && !has_mem_access
                    .get(prev.id.0 as usize)
                    .copied()
                    .unwrap_or(false)
                && uses.get(cur_reg.0 as usize).copied().unwrap_or(2) == 1
                && function
                    .virtual_registers
                    .get(cur_reg.0 as usize)
                    .is_some_and(|vreg| {
                        matches!(
                            vreg.origin,
                            VirtualRegisterOrigin::InstructionResult { instruction, .. }
                                | VirtualRegisterOrigin::InstructionScratch { instruction, .. }
                                if instruction == prev.id
                        )
                    })
            {
                cur_reg = prev.operands[0].virtual_register;
                scan -= 1;
            } else {
                break;
            }
        }
        let Some(mat_idx) = scan.checked_sub(1) else {
            continue;
        };
        let is_true = {
            let mat = &function.blocks[p_pos].instructions[mat_idx];
            let SelectedInstructionKind::MaterializeI64 { value } = mat.kind else {
                continue;
            };
            if mat.operands.len() != 1
                || mat.operands[0].access != RegisterOperandAccess::Def
                || mat.operands[0].virtual_register != cur_reg
                || mat.operands[0].fixed_view.is_some()
                || mat.operands[0].tied_to.is_some()
                || mat.operands[0].early_clobber
                || !mat.implicit_uses.is_empty()
                || !mat.implicit_defs.is_empty()
                || !mat.clobbers.is_empty()
                || mat.provenance.has_any_obligations()
                || origin_index.has_other(mat.id, cur_reg)
                || has_mem_access
                    .get(mat.id.0 as usize)
                    .copied()
                    .unwrap_or(false)
                || uses.get(cur_reg.0 as usize).copied().unwrap_or(2) != 1
            {
                continue;
            }
            let Some(arg_vreg) = function.virtual_registers.get(cur_reg.0 as usize) else {
                continue;
            };
            if !matches!(
                arg_vreg.origin,
                VirtualRegisterOrigin::InstructionResult { instruction, .. }
                    | VirtualRegisterOrigin::InstructionScratch { instruction, .. }
                    if instruction == mat.id
            ) {
                continue;
            }
            match value.into_integer_value() {
                semantic_vocabulary::IntegerValue::Unsigned(unsigned_value) => unsigned_value != 0,
                semantic_vocabulary::IntegerValue::Signed(signed_value) => signed_value != 0,
            }
        };

        let join = &joins[j_idx];
        let target_uses_param = if is_true {
            join.when_true_uses_param
        } else {
            join.when_false_uses_param
        };
        if !target_uses_param
            && (max_settlement_idx.get(p_pos).copied().unwrap_or(0) as usize) > mat_idx
        {
            continue;
        }
        let mut removed_ops = Vec::new();
        let mut removed_vals = Vec::new();
        let mut removed_edges = Vec::new();
        let mut removed_work = Vec::new();
        if !target_uses_param {
            for inst in function.blocks[p_pos].instructions.drain(mat_idx..) {
                let data = &inst.provenance;
                removed_ops.extend_from_slice(data.operations_slice());
                removed_vals.extend_from_slice(data.values_slice());
                removed_edges.extend_from_slice(data.edges_slice());
                removed_work.extend_from_slice(data.work_slice());
            }
        }
        let mut new_succ = if is_true {
            join.when_true.clone()
        } else {
            join.when_false.clone()
        };
        if target_uses_param {
            for binding in &mut new_succ.bindings {
                if let SelectedValueTransport::Registers { argument, .. } = &mut binding.transport
                    && *argument == join.param
                {
                    *argument = arg;
                }
            }
        }
        let target_edge = new_succ.psi_edge;
        let target_work = std::mem::take(&mut new_succ.work);
        new_succ.role = SelectedSuccessorRole::Semantic;

        if let SelectedTerminator::Jump {
            instruction: p_jump,
            successor: p_succ,
        } = &mut function.blocks[p_pos].terminator
        {
            let mut combined_work = std::mem::take(&mut p_succ.work);
            merge_work_settlements(&mut combined_work, removed_work);
            merge_work_settlements(&mut combined_work, join.work.iter().copied());
            merge_work_settlements(&mut combined_work, target_work);
            new_succ.work = combined_work;

            let mut extra =
                SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
                    operations: removed_ops,
                    values: removed_vals,
                    edges: removed_edges,
                    obligations: Vec::new(),
                    work: Vec::new(),
                });
            extra.extend_edges(p_succ.psi_edge);
            extra.extend_operations(join.prov_no_work.operations.iter().copied());
            extra.extend_values(join.prov_no_work.values.iter().copied());
            extra.extend_edges(join.prov_no_work.edges.iter().copied());
            extra.extend_edges(target_edge);
            p_jump.provenance.merge_from(&extra);
            *p_succ = new_succ;
        }
        let new_target_pos = id_to_pos
            .get(if is_true {
                join.when_true.block.0
            } else {
                join.when_false.block.0
            } as usize)
            .copied()
            .unwrap_or(usize::MAX);
        if new_target_pos != usize::MAX {
            pred_counts[new_target_pos] = pred_counts[new_target_pos].saturating_add(1);
        }
        let _ = join.j_id;
        pred_counts[join.j_pos] = pred_counts[join.j_pos].saturating_sub(1);
        any_threaded = true;
    }

    if any_threaded {
        for join in &joins {
            if pred_counts[join.j_pos] == 0 {
                removed[join.j_pos] = true;
                // Mark the deleted join block's unused `BlockParameter` so
                // `prune_dead_metadata` drops it cleanly before renumbering.
                if let Some(vreg) = function.virtual_registers.get_mut(join.param.0 as usize) {
                    vreg.origin = VirtualRegisterOrigin::ActivationOwner;
                }
            }
        }
    }
    any_threaded
}

/// Fuse `MaterializeBoolean* -> [CopyI64*] -> CompareI64Zero -> ConditionalBranch{Zero,NonZero}`
/// sequences within each block (especially those exposed by jump contraction of
/// short-circuit `&&` / `||` joins). `MaterializeBoolean*` and `CopyI64` leave
/// CPU flags untouched on both AArch64 and x86-64, so the branch can test the
/// original comparison's live flags directly and drop dead boolean materializations
/// and copies while preserving their provenance and work on the branch.
pub(super) fn fuse_materialized_boolean_branches(
    function: &mut SelectedFunction,
    removed: &[bool],
) -> bool {
    use register_model::RegisterOperandAccess;
    use selected_instructions::{
        SelectedAddressBase, SelectedCaseDispatchSource, SelectedCasePayloadTransport,
        SelectedStructuralTransport,
    };

    let vreg_count = function.virtual_registers.len();
    if vreg_count == 0 || function.payloads.has_secret_registers() {
        return false;
    }
    let has_candidate = function
        .blocks
        .iter()
        .enumerate()
        .any(|(block_pos, block)| {
            if removed[block_pos] || block.instructions.len() < 2 {
                return false;
            }
            let both_semantic = match &block.terminator {
                SelectedTerminator::ConditionalBranch {
                    instruction,
                    when_nonzero,
                    when_zero,
                } => {
                    instruction.kind == SelectedInstructionKind::ConditionalBranchNonZero
                        && instruction.operands.is_empty()
                        && when_nonzero.role == SelectedSuccessorRole::Semantic
                        && when_zero.role == SelectedSuccessorRole::Semantic
                }
                SelectedTerminator::ConditionalBranchZero {
                    instruction,
                    when_zero,
                    when_nonzero,
                } => {
                    instruction.kind == SelectedInstructionKind::ConditionalBranchZero
                        && instruction.operands.is_empty()
                        && when_nonzero.role == SelectedSuccessorRole::Semantic
                        && when_zero.role == SelectedSuccessorRole::Semantic
                }
                SelectedTerminator::EliminateEmpty { .. }
                | SelectedTerminator::InvokeNoNormal { .. }
                | SelectedTerminator::OperationInvokeNoNormal { .. }
                | SelectedTerminator::OperationTrap { .. }
                | SelectedTerminator::Crash { .. }
                | SelectedTerminator::PrivilegeExit { .. }
                | SelectedTerminator::HostedExitProcess { .. }
                | SelectedTerminator::Jump { .. }
                | SelectedTerminator::ConditionalBranchU64LessThan { .. }
                | SelectedTerminator::ConditionalBranchI64LessThan { .. }
                | SelectedTerminator::ConditionalBranchU64GreaterOrEqual { .. }
                | SelectedTerminator::ConditionalBranchI64GreaterOrEqual { .. }
                | SelectedTerminator::ConditionalBranchU64LessOrEqual { .. }
                | SelectedTerminator::ConditionalBranchU64GreaterThan { .. }
                | SelectedTerminator::Return { .. }
                | SelectedTerminator::TailCall { .. } => false,
            };
            if !both_semantic {
                return false;
            }
            let cmp_idx = block.instructions.len() - 1;
            if block.instructions[cmp_idx].kind != SelectedInstructionKind::CompareI64Zero {
                return false;
            }
            let mut scan = cmp_idx;
            while scan > 0 && block.instructions[scan - 1].kind == SelectedInstructionKind::CopyI64
            {
                scan -= 1;
            }
            scan > 0
                && matches!(
                    block.instructions[scan - 1].kind,
                    SelectedInstructionKind::MaterializeBooleanEqual
                        | SelectedInstructionKind::MaterializeBooleanNotEqual
                        | SelectedInstructionKind::MaterializeBooleanU64LessThan
                        | SelectedInstructionKind::MaterializeBooleanI64LessThan
                        | SelectedInstructionKind::MaterializeBooleanU64LessOrEqual
                        | SelectedInstructionKind::MaterializeBooleanI64LessOrEqual
                )
        });
    if !has_candidate {
        return false;
    }

    let mut uses = vec![0u32; vreg_count];
    let bump = |uses: &mut [u32], reg: VirtualRegisterId, amount: u32| {
        if let Some(slot) = uses.get_mut(reg.0 as usize) {
            *slot = slot.saturating_add(amount);
        }
    };
    let mut result_origin_inst: Vec<Option<SelectedInstructionId>> = vec![None; vreg_count];
    for vreg in &function.virtual_registers {
        match vreg.origin {
            VirtualRegisterOrigin::InstructionResult { instruction, .. } => {
                if let Some(slot) = result_origin_inst.get_mut(vreg.id.0 as usize) {
                    *slot = Some(instruction);
                }
            }
            VirtualRegisterOrigin::SpillAddress { register, .. } => {
                bump(&mut uses, register, 2);
                bump(&mut uses, vreg.id, 2);
            }
            VirtualRegisterOrigin::ActivationOwner
            | VirtualRegisterOrigin::EntryParameter { .. }
            | VirtualRegisterOrigin::StructuralParameter { .. }
            | VirtualRegisterOrigin::BlockParameter { .. } => {
                bump(&mut uses, vreg.id, 2);
            }
            VirtualRegisterOrigin::InstructionScratch { .. }
            | VirtualRegisterOrigin::StructuralObservation { .. }
            | VirtualRegisterOrigin::ScalarAbiAddress { .. }
            | VirtualRegisterOrigin::AbiTransport { .. } => {}
        }
        if vreg.entry_fixed_view.is_some() {
            bump(&mut uses, vreg.id, 2);
        }
    }
    for (block_pos, block) in function.blocks.iter().enumerate() {
        if removed[block_pos] {
            continue;
        }
        for inst in block
            .instructions
            .iter()
            .chain(std::iter::once(terminator_instruction(&block.terminator)))
        {
            for operand in &inst.operands {
                if matches!(
                    operand.access,
                    RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
                ) {
                    bump(&mut uses, operand.virtual_register, 1);
                }
            }
        }
        for succ in crate::instruction_selection::selection::transport::TerminatorSuccessors::from_terminator(&block.terminator) {
            for binding in &succ.bindings {
                if let SelectedValueTransport::Registers { argument, .. } = binding.transport {
                    bump(&mut uses, argument, 2);
                }
            }
            for binding in &succ.structural_bindings {
                match binding.transport {
                    SelectedStructuralTransport::Address {
                        base: SelectedAddressBase::Register(reg),
                        ..
                    }
                    | SelectedStructuralTransport::ScalarReference {
                        base: SelectedAddressBase::Register(reg),
                        ..
                    }
                    | SelectedStructuralTransport::WholeValue { argument: reg, .. } => {
                        bump(&mut uses, reg, 2);
                    }
                    SelectedStructuralTransport::Address {
                        base: SelectedAddressBase::Local(_),
                        ..
                    }
                    | SelectedStructuralTransport::ScalarReference {
                        base: SelectedAddressBase::Local(_),
                        ..
                    }
                    | SelectedStructuralTransport::Unused => {}
                }
            }
            if let Some(case) = &succ.structural_case {
                if let SelectedCaseDispatchSource::Borrowed { pointer, .. } = case.source {
                    bump(&mut uses, pointer, 2);
                }
                for payload in &case.payloads {
                    if let SelectedCasePayloadTransport::Registers { argument, .. } =
                        payload.transport
                    {
                        bump(&mut uses, argument, 2);
                    }
                }
            }
        }
    }

    let has_mem: Vec<bool> = if function.memory_accesses.is_empty() {
        Vec::new()
    } else {
        let max_inst_id = function
            .instructions_and_terminators()
            .map(|instruction| instruction.id.0 as usize + 1)
            .max()
            .unwrap_or(0);
        let mut table = vec![false; max_inst_id];
        for access in &function.memory_accesses {
            if let Some(slot) = table.get_mut(access.instruction.0 as usize) {
                *slot = true;
            }
        }
        table
    };
    // Encoded as `instruction_index.saturating_add(1)` with `0` marking no settlement.
    let max_settlement_by_block_id: Vec<u32> = if function.boundary_settlements.is_empty() {
        Vec::new()
    } else {
        let max_block_id = function
            .boundary_settlements
            .iter()
            .map(|settlement| settlement.block.0 as usize)
            .max()
            .unwrap_or(0);
        let mut table = vec![0u32; max_block_id + 1];
        for settlement in &function.boundary_settlements {
            let slot = &mut table[settlement.block.0 as usize];
            let encoded = settlement.instruction_index.saturating_add(1);
            *slot = (*slot).max(encoded);
        }
        table
    };

    let origin_index =
        selected_instructions::compaction::OriginInstructionIndex::from_function(function);
    let mut copy_chain: Vec<(usize, SelectedInstructionId, VirtualRegisterId)> = Vec::new();
    let mut any_fused = false;
    for (block_pos, block) in function.blocks.iter_mut().enumerate() {
        if removed[block_pos] {
            continue;
        }
        // `CaseDispatchContinuation` only permits `ConditionalBranch`/`ConditionalBranchZero`,
        // and `OperationContinuation` forbids merging `work`/`edges` provenance onto the terminator.
        let both_semantic = match &block.terminator {
            SelectedTerminator::ConditionalBranch {
                instruction,
                when_nonzero,
                when_zero,
            } => {
                instruction.kind == SelectedInstructionKind::ConditionalBranchNonZero
                    && instruction.operands.is_empty()
                    && instruction.clobbers.is_empty()
                    && !instruction.provenance.has_any_obligations()
                    && !has_mem
                        .get(instruction.id.0 as usize)
                        .copied()
                        .unwrap_or(false)
                    && when_nonzero.role == SelectedSuccessorRole::Semantic
                    && when_zero.role == SelectedSuccessorRole::Semantic
            }
            SelectedTerminator::ConditionalBranchZero {
                instruction,
                when_zero,
                when_nonzero,
            } => {
                instruction.kind == SelectedInstructionKind::ConditionalBranchZero
                    && instruction.operands.is_empty()
                    && instruction.clobbers.is_empty()
                    && !instruction.provenance.has_any_obligations()
                    && !has_mem
                        .get(instruction.id.0 as usize)
                        .copied()
                        .unwrap_or(false)
                    && when_nonzero.role == SelectedSuccessorRole::Semantic
                    && when_zero.role == SelectedSuccessorRole::Semantic
            }
            SelectedTerminator::EliminateEmpty { .. }
            | SelectedTerminator::InvokeNoNormal { .. }
            | SelectedTerminator::OperationInvokeNoNormal { .. }
            | SelectedTerminator::OperationTrap { .. }
            | SelectedTerminator::Crash { .. }
            | SelectedTerminator::PrivilegeExit { .. }
            | SelectedTerminator::HostedExitProcess { .. }
            | SelectedTerminator::Jump { .. }
            | SelectedTerminator::ConditionalBranchU64LessThan { .. }
            | SelectedTerminator::ConditionalBranchI64LessThan { .. }
            | SelectedTerminator::ConditionalBranchU64GreaterOrEqual { .. }
            | SelectedTerminator::ConditionalBranchI64GreaterOrEqual { .. }
            | SelectedTerminator::ConditionalBranchU64LessOrEqual { .. }
            | SelectedTerminator::ConditionalBranchU64GreaterThan { .. }
            | SelectedTerminator::Return { .. }
            | SelectedTerminator::TailCall { .. } => false,
        };
        if !both_semantic {
            continue;
        }
        let Some(cmp_zero_idx) = block.instructions.len().checked_sub(1) else {
            continue;
        };
        let cmp_zero = &block.instructions[cmp_zero_idx];
        if cmp_zero.kind != SelectedInstructionKind::CompareI64Zero
            || cmp_zero.operands.len() != 1
            || cmp_zero.operands[0].access != RegisterOperandAccess::Use
            || cmp_zero.operands[0].fixed_view.is_some()
            || cmp_zero.operands[0].tied_to.is_some()
            || cmp_zero.operands[0].early_clobber
            || !cmp_zero.implicit_uses.is_empty()
            || cmp_zero.provenance.has_any_obligations()
            || origin_index.has_any(cmp_zero.id)
            || has_mem
                .get(cmp_zero.id.0 as usize)
                .copied()
                .unwrap_or(false)
        {
            continue;
        }
        let mut cur_reg = cmp_zero.operands[0].virtual_register;
        copy_chain.clear();
        let mut scan = cmp_zero_idx;
        while scan > 0 {
            let prev = &block.instructions[scan - 1];
            if prev.kind == SelectedInstructionKind::CopyI64
                && prev.operands.len() == 2
                && prev.operands[0].access == RegisterOperandAccess::Use
                && prev.operands[1].access == RegisterOperandAccess::Def
                && prev.operands[0].fixed_view.is_none()
                && prev.operands[1].fixed_view.is_none()
                && prev.operands[0].tied_to.is_none()
                && prev.operands[1].tied_to.is_none()
                && !prev.operands[0].early_clobber
                && !prev.operands[1].early_clobber
                && prev.operands[1].virtual_register == cur_reg
                && prev.implicit_uses.is_empty()
                && prev.implicit_defs.is_empty()
                && prev.clobbers.is_empty()
                && !has_mem.get(prev.id.0 as usize).copied().unwrap_or(false)
            {
                let source_reg = prev.operands[0].virtual_register;
                let destination = prev.operands[1].virtual_register;
                copy_chain.push((scan - 1, prev.id, destination));
                cur_reg = source_reg;
                scan -= 1;
            } else {
                break;
            }
        }
        let Some(mat_idx) = scan.checked_sub(1) else {
            continue;
        };
        if (max_settlement_by_block_id
            .get(block.id.0 as usize)
            .copied()
            .unwrap_or(0) as usize)
            > mat_idx
        {
            continue;
        }
        let mat = &block.instructions[mat_idx];
        if !matches!(
            mat.kind,
            SelectedInstructionKind::MaterializeBooleanEqual
                | SelectedInstructionKind::MaterializeBooleanNotEqual
                | SelectedInstructionKind::MaterializeBooleanU64LessThan
                | SelectedInstructionKind::MaterializeBooleanI64LessThan
                | SelectedInstructionKind::MaterializeBooleanU64LessOrEqual
                | SelectedInstructionKind::MaterializeBooleanI64LessOrEqual
        ) || mat.operands.len() != 1
            || mat.operands[0].access != RegisterOperandAccess::Def
            || mat.operands[0].fixed_view.is_some()
            || mat.operands[0].tied_to.is_some()
            || mat.operands[0].early_clobber
            || !mat.implicit_defs.is_empty()
            || !mat.clobbers.is_empty()
            || mat.implicit_uses.is_empty()
            || mat.implicit_uses != cmp_zero.implicit_defs
            || !mat.implicit_uses.iter().all(|implicit_reg| {
                terminator_instruction(&block.terminator)
                    .implicit_uses
                    .contains(implicit_reg)
            })
            || mat.operands[0].virtual_register != cur_reg
            || has_mem.get(mat.id.0 as usize).copied().unwrap_or(false)
        {
            continue;
        }
        let mat_kind = mat.kind;
        let mat_inst_id = mat.id;

        // Determine which trailing `CopyI64`s and `MaterializeBoolean*` become
        // dead once `CompareI64Zero` is removed. `copy_chain` is ordered from
        // closest to `CompareI64Zero` back toward `mat_idx`.
        let mut dead_copies = 0usize;
        for &(_, copy_inst_id, destination) in &copy_chain {
            if uses.get(destination.0 as usize).copied().unwrap_or(2) == 1
                && result_origin_inst
                    .get(destination.0 as usize)
                    .copied()
                    .flatten()
                    == Some(copy_inst_id)
                && !origin_index.has_other(copy_inst_id, destination)
            {
                dead_copies += 1;
            } else {
                break;
            }
        }
        let mat_is_dead = dead_copies == copy_chain.len()
            && uses.get(cur_reg.0 as usize).copied().unwrap_or(2) == 1
            && result_origin_inst
                .get(cur_reg.0 as usize)
                .copied()
                .flatten()
                == Some(mat_inst_id)
            && !origin_index.has_other(mat_inst_id, cur_reg);

        enum RewritePlan {
            Branch(SelectedInstructionKind),
            SwapCompareAndBranch(SelectedInstructionKind),
            BumpImmediateAndBranch(u128, SelectedInstructionKind),
        }

        let plan = match mat_kind {
            SelectedInstructionKind::MaterializeBooleanEqual => {
                RewritePlan::Branch(SelectedInstructionKind::ConditionalBranchZero)
            }
            SelectedInstructionKind::MaterializeBooleanNotEqual => {
                RewritePlan::Branch(SelectedInstructionKind::ConditionalBranchNonZero)
            }
            SelectedInstructionKind::MaterializeBooleanU64LessThan => {
                RewritePlan::Branch(SelectedInstructionKind::ConditionalBranchU64LessThan)
            }
            SelectedInstructionKind::MaterializeBooleanI64LessThan => {
                RewritePlan::Branch(SelectedInstructionKind::ConditionalBranchI64LessThan)
            }
            // Neither AArch64 nor x86-64 has a fused `<=` terminator variant here, so
            // rewrite `a <= b` by swapping `CompareI64(a, b)` into `b >= a`, or rewrite
            // `a <= k` (with `k < 4095` so `k + 1` fits in an AArch64 12-bit imm) into `a < k + 1`.
            SelectedInstructionKind::MaterializeBooleanU64LessOrEqual
            | SelectedInstructionKind::MaterializeBooleanI64LessOrEqual => {
                if !mat_is_dead || mat_idx == 0 {
                    continue;
                }
                let signed = mat_kind == SelectedInstructionKind::MaterializeBooleanI64LessOrEqual;
                let cmp = &block.instructions[mat_idx - 1];
                if has_mem.get(cmp.id.0 as usize).copied().unwrap_or(false) {
                    continue;
                }
                match cmp.kind {
                    SelectedInstructionKind::CompareI64
                        if cmp.operands.len() == 2
                            && cmp.operands[0].access == RegisterOperandAccess::Use
                            && cmp.operands[1].access == RegisterOperandAccess::Use
                            && cmp.operands[0].class == cmp.operands[1].class
                            && cmp.operands[0].fixed_view.is_none()
                            && cmp.operands[1].fixed_view.is_none()
                            && cmp.operands[0].tied_to.is_none()
                            && cmp.operands[1].tied_to.is_none()
                            && !cmp.operands[0].early_clobber
                            && !cmp.operands[1].early_clobber =>
                    {
                        RewritePlan::SwapCompareAndBranch(if signed {
                            SelectedInstructionKind::ConditionalBranchI64GreaterOrEqual
                        } else {
                            SelectedInstructionKind::ConditionalBranchU64GreaterOrEqual
                        })
                    }
                    SelectedInstructionKind::CompareI64Immediate {
                        immediate: packed_immediate,
                    } if let semantic_vocabulary::IntegerValue::Unsigned(unsigned_value) =
                        packed_immediate.into_integer_value()
                        && unsigned_value < 4095
                        && cmp.operands.len() == 1
                        && cmp.operands[0].access == RegisterOperandAccess::Use
                        && cmp.operands[0].fixed_view.is_none()
                        && cmp.operands[0].tied_to.is_none()
                        && !cmp.operands[0].early_clobber =>
                    {
                        RewritePlan::BumpImmediateAndBranch(
                            unsigned_value + 1,
                            if signed {
                                SelectedInstructionKind::ConditionalBranchI64LessThan
                            } else {
                                SelectedInstructionKind::ConditionalBranchU64LessThan
                            },
                        )
                    }
                    SelectedInstructionKind::CompareI64Zero
                        if !signed
                            && cmp.operands.len() == 1
                            && cmp.operands[0].access == RegisterOperandAccess::Use
                            && cmp.operands[0].fixed_view.is_none()
                            && cmp.operands[0].tied_to.is_none()
                            && !cmp.operands[0].early_clobber =>
                    {
                        RewritePlan::Branch(SelectedInstructionKind::ConditionalBranchZero)
                    }
                    SelectedInstructionKind::MaterializeI64 { .. }
                    | SelectedInstructionKind::CopyI64
                    | selected_instructions::selected_instruction_family!(packed_memory)
                    | selected_instructions::selected_instruction_family!(packed_float)
                    | selected_instructions::selected_instruction_family!(
                        packed_integer_arithmetic
                    )
                    | selected_instructions::selected_instruction_family!(packed_shifts)
                    | selected_instructions::selected_instruction_family!(packed_width_changes)
                    | selected_instructions::selected_instruction_family!(packed_permutation)
                    | selected_instructions::selected_instruction_family!(packed_bitwise)
                    | selected_instructions::selected_instruction_family!(packed_register)
                    | selected_instructions::selected_instruction_family!(scalar_float)
                    | selected_instructions::selected_instruction_family!(system)
                    | selected_instructions::selected_instruction_family!(byte_sequence)
                    | selected_instructions::selected_instruction_family!(frame_access)
                    | selected_instructions::selected_instruction_family!(memory)
                    | selected_instructions::selected_instruction_family!(branch)
                    | selected_instructions::selected_instruction_family!(call_return)
                    | selected_instructions::selected_instruction_family!(comparison)
                    | selected_instructions::selected_instruction_family!(bit_count)
                    | selected_instructions::selected_instruction_family!(shift)
                    | selected_instructions::selected_instruction_family!(extension)
                    | selected_instructions::selected_instruction_family!(bitwise)
                    | selected_instructions::selected_instruction_family!(division)
                    | selected_instructions::selected_instruction_family!(integer_arithmetic) => {
                        continue;
                    }
                }
            }
            SelectedInstructionKind::CompareI64Zero
            | SelectedInstructionKind::CompareI64
            | SelectedInstructionKind::CompareShiftedI64 { .. }
            | SelectedInstructionKind::CompareShiftedI32 { .. }
            | SelectedInstructionKind::TestShiftedI64 { .. }
            | SelectedInstructionKind::TestShiftedI32 { .. }
            | SelectedInstructionKind::CompareI64Immediate { .. }
            | SelectedInstructionKind::ConditionalCompareI64 { .. }
            | SelectedInstructionKind::ConditionalCompareI64Immediate { .. }
            | SelectedInstructionKind::MaterializeI64 { .. }
            | SelectedInstructionKind::CopyI64
            | SelectedInstructionKind::SelectTransformedI64 { .. }
            | SelectedInstructionKind::SelectI64 { .. }
            | selected_instructions::selected_instruction_family!(packed_memory)
            | selected_instructions::selected_instruction_family!(packed_float)
            | selected_instructions::selected_instruction_family!(packed_integer_arithmetic)
            | selected_instructions::selected_instruction_family!(packed_shifts)
            | selected_instructions::selected_instruction_family!(packed_width_changes)
            | selected_instructions::selected_instruction_family!(packed_permutation)
            | selected_instructions::selected_instruction_family!(packed_bitwise)
            | selected_instructions::selected_instruction_family!(packed_register)
            | selected_instructions::selected_instruction_family!(scalar_float)
            | selected_instructions::selected_instruction_family!(system)
            | selected_instructions::selected_instruction_family!(byte_sequence)
            | selected_instructions::selected_instruction_family!(frame_access)
            | selected_instructions::selected_instruction_family!(memory)
            | selected_instructions::selected_instruction_family!(branch)
            | selected_instructions::selected_instruction_family!(call_return)
            | selected_instructions::selected_instruction_family!(bit_count)
            | selected_instructions::selected_instruction_family!(shift)
            | selected_instructions::selected_instruction_family!(extension)
            | selected_instructions::selected_instruction_family!(bitwise)
            | selected_instructions::selected_instruction_family!(division)
            | selected_instructions::selected_instruction_family!(integer_arithmetic) => continue,
        };

        // Validate merged terminator provenance (including inlined obligations and
        // work-settlement claims) before mutating `block` or its compare instruction.
        let mut remove_from = cmp_zero_idx;
        if dead_copies > 0 {
            remove_from = copy_chain[dead_copies - 1].0;
            if mat_is_dead {
                remove_from = mat_idx;
            }
        } else if mat_is_dead {
            remove_from = mat_idx;
        }
        if block.instructions[remove_from..]
            .iter()
            .any(|inst| inst.provenance.has_any_obligations())
        {
            continue;
        }
        let mut merged_term_prov = terminator_instruction(&block.terminator).provenance.clone();
        for inst in &block.instructions[remove_from..] {
            merged_term_prov.merge_from(&inst.provenance);
        }
        if !merged_term_prov.work_settles_only_claimed_sites() {
            continue;
        }

        let new_branch_kind = match plan {
            RewritePlan::Branch(kind) => kind,
            RewritePlan::SwapCompareAndBranch(kind) => {
                let ops = &mut block.instructions[mat_idx - 1].operands;
                let (first, rest) = ops.split_at_mut(1);
                std::mem::swap(
                    &mut first[0].virtual_register,
                    &mut rest[0].virtual_register,
                );
                kind
            }
            RewritePlan::BumpImmediateAndBranch(next_imm, kind) => {
                block.instructions[mat_idx - 1].kind =
                    SelectedInstructionKind::CompareI64Immediate {
                        immediate:
                            selected_instructions::SelectedInt64Immediate::from_integer_value(
                                semantic_vocabulary::IntegerValue::Unsigned(next_imm),
                            )
                            .expect("selected immediate fits 64 bits"),
                    };
                kind
            }
        };

        // Remove `CompareI64Zero`, dead `CopyI64`s, and dead `MaterializeBoolean*`
        // from the tail of `block.instructions`, preserving their provenance on
        // the branch terminator.
        block.instructions.truncate(remove_from);

        // Replace terminator with the fused condition preserving `when_true`
        // (`when_nonzero` of the original `CompareI64Zero` branch) and `when_false`.
        let placeholder_inst = SelectedInstruction {
            id: SelectedInstructionId(0),
            kind: SelectedInstructionKind::ReturnUnit,
            constraint: terminator_instruction(&block.terminator).constraint,
            operands: Default::default(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        };
        let old_term = std::mem::replace(
            &mut block.terminator,
            SelectedTerminator::Return {
                instruction: placeholder_inst,
                psi_return_edge: semantic_vocabulary::EdgeId::new(1)
                    .expect("placeholder return edge is non-zero"),
            },
        );
        let (mut term_inst, when_true, when_false, fallthrough_is_true) = match old_term {
            SelectedTerminator::ConditionalBranch {
                instruction,
                when_nonzero,
                when_zero,
            } => (instruction, when_nonzero, when_zero, false),
            SelectedTerminator::ConditionalBranchZero {
                instruction,
                when_zero,
                when_nonzero,
            } => (instruction, when_nonzero, when_zero, true),
            SelectedTerminator::EliminateEmpty { .. }
            | SelectedTerminator::InvokeNoNormal { .. }
            | SelectedTerminator::OperationInvokeNoNormal { .. }
            | SelectedTerminator::OperationTrap { .. }
            | SelectedTerminator::Crash { .. }
            | SelectedTerminator::PrivilegeExit { .. }
            | SelectedTerminator::HostedExitProcess { .. }
            | SelectedTerminator::Jump { .. }
            | SelectedTerminator::ConditionalBranchU64LessThan { .. }
            | SelectedTerminator::ConditionalBranchI64LessThan { .. }
            | SelectedTerminator::ConditionalBranchU64GreaterOrEqual { .. }
            | SelectedTerminator::ConditionalBranchI64GreaterOrEqual { .. }
            | SelectedTerminator::ConditionalBranchU64LessOrEqual { .. }
            | SelectedTerminator::ConditionalBranchU64GreaterThan { .. }
            | SelectedTerminator::Return { .. }
            | SelectedTerminator::TailCall { .. } => unreachable!(),
        };
        // Preserve the original fallthrough target block so we never disturb
        // `encoding-and-layout`'s unique-fallthrough invariant.
        let fused_kind = if fallthrough_is_true {
            match new_branch_kind {
                SelectedInstructionKind::ConditionalBranchZero => {
                    SelectedInstructionKind::ConditionalBranchNonZero
                }
                SelectedInstructionKind::ConditionalBranchNonZero => {
                    SelectedInstructionKind::ConditionalBranchZero
                }
                SelectedInstructionKind::ConditionalBranchU64LessThan => {
                    SelectedInstructionKind::ConditionalBranchU64GreaterOrEqual
                }
                SelectedInstructionKind::ConditionalBranchI64LessThan => {
                    SelectedInstructionKind::ConditionalBranchI64GreaterOrEqual
                }
                SelectedInstructionKind::ConditionalBranchU64GreaterOrEqual => {
                    SelectedInstructionKind::ConditionalBranchU64LessThan
                }
                SelectedInstructionKind::ConditionalBranchI64GreaterOrEqual => {
                    SelectedInstructionKind::ConditionalBranchI64LessThan
                }
                SelectedInstructionKind::MaterializeI64 { .. }
                | SelectedInstructionKind::CopyI64
                | SelectedInstructionKind::BranchIfNonZeroI64
                | SelectedInstructionKind::BranchIfZeroI64
                | SelectedInstructionKind::ConditionalBranchU64LessOrEqual
                | SelectedInstructionKind::ConditionalBranchU64GreaterThan
                | SelectedInstructionKind::Jump
                | selected_instructions::selected_instruction_family!(packed_memory)
                | selected_instructions::selected_instruction_family!(packed_float)
                | selected_instructions::selected_instruction_family!(packed_integer_arithmetic)
                | selected_instructions::selected_instruction_family!(packed_shifts)
                | selected_instructions::selected_instruction_family!(packed_width_changes)
                | selected_instructions::selected_instruction_family!(packed_permutation)
                | selected_instructions::selected_instruction_family!(packed_bitwise)
                | selected_instructions::selected_instruction_family!(packed_register)
                | selected_instructions::selected_instruction_family!(scalar_float)
                | selected_instructions::selected_instruction_family!(system)
                | selected_instructions::selected_instruction_family!(byte_sequence)
                | selected_instructions::selected_instruction_family!(frame_access)
                | selected_instructions::selected_instruction_family!(memory)
                | selected_instructions::selected_instruction_family!(call_return)
                | selected_instructions::selected_instruction_family!(comparison)
                | selected_instructions::selected_instruction_family!(bit_count)
                | selected_instructions::selected_instruction_family!(shift)
                | selected_instructions::selected_instruction_family!(extension)
                | selected_instructions::selected_instruction_family!(bitwise)
                | selected_instructions::selected_instruction_family!(division)
                | selected_instructions::selected_instruction_family!(integer_arithmetic) => {
                    unreachable!()
                }
            }
        } else {
            new_branch_kind
        };
        term_inst.kind = fused_kind;
        term_inst.provenance = merged_term_prov;
        block.terminator = match (fused_kind, fallthrough_is_true) {
            (SelectedInstructionKind::ConditionalBranchZero, false) => {
                SelectedTerminator::ConditionalBranchZero {
                    instruction: term_inst,
                    when_zero: when_true,
                    when_nonzero: when_false,
                }
            }
            (SelectedInstructionKind::ConditionalBranchNonZero, false) => {
                SelectedTerminator::ConditionalBranch {
                    instruction: term_inst,
                    when_nonzero: when_true,
                    when_zero: when_false,
                }
            }
            (SelectedInstructionKind::ConditionalBranchNonZero, true) => {
                SelectedTerminator::ConditionalBranch {
                    instruction: term_inst,
                    when_nonzero: when_false,
                    when_zero: when_true,
                }
            }
            (SelectedInstructionKind::ConditionalBranchZero, true) => {
                SelectedTerminator::ConditionalBranchZero {
                    instruction: term_inst,
                    when_zero: when_false,
                    when_nonzero: when_true,
                }
            }
            (SelectedInstructionKind::ConditionalBranchU64LessThan, false) => {
                SelectedTerminator::ConditionalBranchU64LessThan {
                    instruction: term_inst,
                    when_less: when_true,
                    when_not_less: when_false,
                }
            }
            (SelectedInstructionKind::ConditionalBranchU64GreaterOrEqual, true) => {
                SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
                    instruction: term_inst,
                    when_not_less: when_false,
                    when_less: when_true,
                }
            }
            (SelectedInstructionKind::ConditionalBranchI64LessThan, false) => {
                SelectedTerminator::ConditionalBranchI64LessThan {
                    instruction: term_inst,
                    when_less: when_true,
                    when_not_less: when_false,
                }
            }
            (SelectedInstructionKind::ConditionalBranchI64GreaterOrEqual, true) => {
                SelectedTerminator::ConditionalBranchI64GreaterOrEqual {
                    instruction: term_inst,
                    when_not_less: when_false,
                    when_less: when_true,
                }
            }
            (SelectedInstructionKind::ConditionalBranchU64GreaterOrEqual, false) => {
                SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
                    instruction: term_inst,
                    when_not_less: when_true,
                    when_less: when_false,
                }
            }
            (SelectedInstructionKind::ConditionalBranchU64LessThan, true) => {
                SelectedTerminator::ConditionalBranchU64LessThan {
                    instruction: term_inst,
                    when_less: when_false,
                    when_not_less: when_true,
                }
            }
            (SelectedInstructionKind::ConditionalBranchI64GreaterOrEqual, false) => {
                SelectedTerminator::ConditionalBranchI64GreaterOrEqual {
                    instruction: term_inst,
                    when_not_less: when_true,
                    when_less: when_false,
                }
            }
            (SelectedInstructionKind::ConditionalBranchI64LessThan, true) => {
                SelectedTerminator::ConditionalBranchI64LessThan {
                    instruction: term_inst,
                    when_less: when_false,
                    when_not_less: when_true,
                }
            }
            _ => unreachable!(),
        };
        any_fused = true;
    }
    any_fused
}
