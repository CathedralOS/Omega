// Compare-zero branch fusion, multiply-add fusion, and rotate-right fusion for `jump_contraction`.

use super::*;

/// Fuse trailing `CompareI64Zero(v)` or `CompareI64Immediate(v, 0)` followed by
/// `ConditionalBranchNonZero` / `ConditionalBranchZero` into a single-instruction
/// `BranchIfNonZeroI64(v)` (`cbnz`) / `BranchIfZeroI64(v)` (`cbz`) when the
/// target constraint catalog supplies `keys.branch_if_zero`.
pub(crate) fn fuse_compare_zero_branches(
    function: &mut SelectedFunction,
    constraints: &SelectedConstraintKeys,
    catalog: &PreparedRegisterConstraintCatalog,
) -> Result<(), SelectedInstructionError> {
    let Some(branch_if_zero_key) = constraints.branch_if_zero else {
        return Ok(());
    };
    let has_compare_branch_candidate = function.blocks.iter().any(|block| {
        let Some(last) = block.instructions.last() else {
            return false;
        };
        matches!(
            last.kind,
            SelectedInstructionKind::CompareI64Zero
                | SelectedInstructionKind::CompareI64Immediate {
                    immediate: selected_instructions::SelectedInt64Immediate::UNSIGNED_ZERO
                        | selected_instructions::SelectedInt64Immediate::SIGNED_ZERO,
                }
        ) && match &block.terminator {
            SelectedTerminator::ConditionalBranch { instruction, .. } => {
                instruction.kind == SelectedInstructionKind::ConditionalBranchNonZero
                    && instruction.operands.is_empty()
            }
            SelectedTerminator::ConditionalBranchZero { instruction, .. } => {
                instruction.kind == SelectedInstructionKind::ConditionalBranchZero
                    && instruction.operands.is_empty()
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
        }
    });
    if !has_compare_branch_candidate {
        return Ok(());
    }
    let constraint_row = row(catalog, branch_if_zero_key)?;
    if constraint_row.operands.len() != 1
        || constraint_row.operands[0].access != register_model::RegisterOperandAccess::Use
        || constraint_row.operands[0].fixed_view.is_some()
        || constraint_row.operands[0].tied_to.is_some()
        || constraint_row.operands[0].early_clobber
    {
        return Ok(());
    }
    let implicit_uses = constraint_row.implicit_uses.clone();
    let implicit_defs = constraint_row.implicit_defs.clone();
    let clobbers = constraint_row.clobbers.clone();
    let expected_class = constraint_row.operands[0].class;
    let mut mem_inst_ids: Vec<SelectedInstructionId> = function
        .memory_accesses
        .iter()
        .map(|access| access.instruction)
        .collect();
    if mem_inst_ids.len() > 1 && !mem_inst_ids.is_sorted() {
        mem_inst_ids.sort_unstable();
    }
    let mut any_fused = false;
    let is_expected_class: Vec<bool> = function
        .virtual_registers
        .iter()
        .map(|reg| reg.class == expected_class)
        .collect();
    let origin_index =
        selected_instructions::compaction::OriginInstructionIndex::from_function(function);
    let contracts_ref = std::sync::Arc::clone(&function.contracts);
    let settlements = &contracts_ref.boundary_settlements;
    for block in function.blocks.iter_mut() {
        let Some(last) = block.instructions.last() else {
            continue;
        };
        if !matches!(
            last.kind,
            SelectedInstructionKind::CompareI64Zero
                | SelectedInstructionKind::CompareI64Immediate {
                    immediate: selected_instructions::SelectedInt64Immediate::UNSIGNED_ZERO
                        | selected_instructions::SelectedInt64Immediate::SIGNED_ZERO,
                }
        ) || last.operands.len() != 1
            || last.operands[0].access != register_model::RegisterOperandAccess::Use
            || last.operands[0].fixed_view.is_some()
            || last.operands[0].tied_to.is_some()
            || last.operands[0].early_clobber
            || last.operands[0].class != expected_class
            || !last.implicit_uses.is_empty()
            || last.provenance.has_any_obligations()
            || mem_inst_ids.binary_search(&last.id).is_ok()
            || origin_index.has_any(last.id)
        {
            continue;
        }
        let last_index = block.instructions.len() - 1;
        if settlements.iter().any(|settlement| {
            settlement.block == block.id && (settlement.instruction_index as usize) >= last_index
        }) {
            continue;
        }
        let source_register = last.operands[0].virtual_register;
        if !is_expected_class
            .get(source_register.0 as usize)
            .copied()
            .unwrap_or(false)
        {
            continue;
        }
        let new_kind = match &block.terminator {
            SelectedTerminator::ConditionalBranch { instruction, .. }
                if instruction.kind == SelectedInstructionKind::ConditionalBranchNonZero
                    && instruction.operands.is_empty()
                    && instruction.clobbers.is_empty()
                    && !instruction.provenance.has_any_obligations()
                    && mem_inst_ids.binary_search(&instruction.id).is_err() =>
            {
                SelectedInstructionKind::BranchIfNonZeroI64
            }
            SelectedTerminator::ConditionalBranchZero { instruction, .. }
                if instruction.kind == SelectedInstructionKind::ConditionalBranchZero
                    && instruction.operands.is_empty()
                    && instruction.clobbers.is_empty()
                    && !instruction.provenance.has_any_obligations()
                    && mem_inst_ids.binary_search(&instruction.id).is_err() =>
            {
                SelectedInstructionKind::BranchIfZeroI64
            }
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
            | SelectedTerminator::ConditionalBranchU64LessThan { .. }
            | SelectedTerminator::ConditionalBranchI64LessThan { .. }
            | SelectedTerminator::ConditionalBranchU64GreaterOrEqual { .. }
            | SelectedTerminator::ConditionalBranchI64GreaterOrEqual { .. }
            | SelectedTerminator::ConditionalBranchU64LessOrEqual { .. }
            | SelectedTerminator::ConditionalBranchU64GreaterThan { .. }
            | SelectedTerminator::Return { .. }
            | SelectedTerminator::TailCall { .. } => continue,
        };
        let mut merged_prov = terminator_instruction(&block.terminator).provenance.clone();
        merged_prov.merge_from(&last.provenance);
        if !merged_prov.work_settles_only_claimed_sites() {
            continue;
        }
        let cmp = block.instructions.pop().expect("checked last above");
        let term = terminator_instruction_mut(&mut block.terminator);
        term.kind = new_kind;
        term.constraint = branch_if_zero_key;
        term.operands = cmp.operands;
        term.implicit_uses = (implicit_uses.clone()).into();
        term.implicit_defs = (implicit_defs.clone()).into();
        term.clobbers = (clobbers.clone()).into();
        term.provenance = merged_prov;
        any_fused = true;
    }
    drop(contracts_ref);
    if any_fused {
        selected_instructions::compaction::renumber_function(function);
    }
    Ok(())
}

fn block_has_mul_before_add(instructions: &[SelectedInstruction]) -> bool {
    if instructions.len() < 2 {
        return false;
    }
    let mut seen_mul = false;
    for instruction in instructions {
        if matches!(
            instruction.kind,
            SelectedInstructionKind::WrappingMultiplyI64
                | SelectedInstructionKind::ExactMultiplyI64 { .. }
        ) {
            seen_mul = true;
        } else if seen_mul
            && matches!(
                instruction.kind,
                SelectedInstructionKind::WrappingAddI64
                    | SelectedInstructionKind::ExactAddI64 { .. }
                    | SelectedInstructionKind::ByteViewAddress
            )
        {
            return true;
        }
    }
    false
}

/// Fuse same-block single-use `WrappingMultiplyI64` / `ExactMultiplyI64`
/// followed by `WrappingAddI64` / `ExactAddI64` / `ByteViewAddress` into a
/// single `MultiplyAddI64` (`madd Xd, Xn, Xm, Xa` on AArch64) when the target
/// constraint catalog supplies `keys.multiply_add_i64`.
pub(crate) fn fuse_multiply_add(
    function: &mut SelectedFunction,
    constraints: &SelectedConstraintKeys,
    catalog: &PreparedRegisterConstraintCatalog,
    register_flags: Option<&mut Vec<bool>>,
) -> Result<(), SelectedInstructionError> {
    let Some(madd_key) = constraints.multiply_add_i64 else {
        return Ok(());
    };
    let constraint_row = row(catalog, madd_key)?;
    if constraint_row.operands.len() != 4
        || constraint_row.operands[0].access != register_model::RegisterOperandAccess::Use
        || constraint_row.operands[1].access != register_model::RegisterOperandAccess::Use
        || constraint_row.operands[2].access != register_model::RegisterOperandAccess::Use
        || constraint_row.operands[3].access != register_model::RegisterOperandAccess::Def
        || constraint_row.operands.iter().any(|operand| {
            operand.fixed_view.is_some() || operand.tied_to.is_some() || operand.early_clobber
        })
        || !constraint_row.implicit_uses.is_empty()
        || !constraint_row.implicit_defs.is_empty()
        || !constraint_row.clobbers.is_empty()
    {
        return Ok(());
    }
    let expected_class = constraint_row.operands[0].class;
    if constraint_row
        .operands
        .iter()
        .any(|operand| operand.class != expected_class)
    {
        return Ok(());
    }
    let implicit_uses = constraint_row.implicit_uses.clone();
    let implicit_defs = constraint_row.implicit_defs.clone();
    let clobbers = constraint_row.clobbers.clone();

    // Fast pre-check: require at least one block with both a multiply and a
    // fusible add/address consumer before scanning function-wide vreg uses.
    if !function
        .blocks
        .iter()
        .any(|block| block_has_mul_before_add(&block.instructions))
    {
        return Ok(());
    }

    let vreg_count = function.virtual_registers.len();
    let (defs, uses, pinned_or_tied, is_expected_class) =
        collect_vreg_def_use_facts(function, expected_class);

    let mut mem_inst_ids: Vec<SelectedInstructionId> = function
        .memory_accesses
        .iter()
        .map(|access| access.instruction)
        .collect();
    if mem_inst_ids.len() > 1 && !mem_inst_ids.is_sorted() {
        mem_inst_ids.sort_unstable();
    }
    let has_settlements = !function.boundary_settlements.is_empty();
    let origin_index =
        selected_instructions::compaction::OriginInstructionIndex::from_function(function);
    let mut settlement_remaps: Vec<(SelectedBlockId, Vec<u32>)> = Vec::new();
    let mut rehomed_scratch_defs: Vec<(SelectedInstructionId, VirtualRegisterId)> = Vec::new();
    let mut deleted: Vec<bool> = Vec::new();
    let mut block_settlement_indices: Vec<usize> = Vec::new();
    let mut any_fused = false;

    let contracts_ref = std::sync::Arc::clone(&function.contracts);
    for block in function.blocks.iter_mut() {
        if !block_has_mul_before_add(&block.instructions) {
            continue;
        }
        let instruction_count = block.instructions.len();
        deleted.clear();
        deleted.resize(instruction_count, false);
        block_settlement_indices.clear();
        if has_settlements {
            for settlement in &contracts_ref.boundary_settlements {
                if settlement.block == block.id {
                    block_settlement_indices.push(settlement.instruction_index as usize);
                }
            }
        }
        let mut block_changed = false;

        for producer_index in 0..instruction_count {
            if deleted[producer_index] {
                continue;
            }
            if !block_settlement_indices.is_empty()
                && block_settlement_indices.contains(&producer_index)
            {
                continue;
            }
            let (lhs_op, rhs_op, prod_reg, mul_has_work, mul_has_obl) = {
                let mul = &block.instructions[producer_index];
                if !matches!(
                    mul.kind,
                    SelectedInstructionKind::WrappingMultiplyI64
                        | SelectedInstructionKind::ExactMultiplyI64 { .. }
                ) || mul.operands.len() != 3
                    || !mul.implicit_uses.is_empty()
                    || !mul.implicit_defs.is_empty()
                    || !mul.clobbers.is_empty()
                    || !mul.provenance.edges_slice().is_empty()
                    || mem_inst_ids.binary_search(&mul.id).is_ok()
                {
                    continue;
                }
                let (o0, o1, o2) = (mul.operands[0], mul.operands[1], mul.operands[2]);
                if o0.access != register_model::RegisterOperandAccess::Use
                    || o1.access != register_model::RegisterOperandAccess::Use
                    || o2.access != register_model::RegisterOperandAccess::Def
                    || o0.fixed_view.is_some()
                    || o1.fixed_view.is_some()
                    || o2.fixed_view.is_some()
                    || o0.tied_to.is_some()
                    || o1.tied_to.is_some()
                    || o2.tied_to.is_some()
                    || o0.early_clobber
                    || o1.early_clobber
                    || o2.early_clobber
                    || o0.class != expected_class
                    || o1.class != expected_class
                    || o2.class != expected_class
                {
                    continue;
                }
                let prod = o2.virtual_register;
                let p_idx = prod.0 as usize;
                if p_idx >= vreg_count
                    || defs[p_idx] != 1
                    || uses[p_idx] != 1
                    || pinned_or_tied[p_idx]
                    || origin_index.has_other(mul.id, prod)
                    || !is_expected_class[p_idx]
                    || !is_expected_class
                        .get(o0.virtual_register.0 as usize)
                        .copied()
                        .unwrap_or(false)
                    || !is_expected_class
                        .get(o1.virtual_register.0 as usize)
                        .copied()
                        .unwrap_or(false)
                {
                    continue;
                }
                (
                    o0,
                    o1,
                    prod,
                    !mul.provenance.work_slice().is_empty(),
                    mul.provenance.has_any_obligations(),
                )
            };
            let mul_has_work_or_obl = mul_has_work || mul_has_obl;

            let left_register = lhs_op.virtual_register;
            let right_register = rhs_op.virtual_register;

            for consumer_index in (producer_index + 1)..instruction_count {
                if deleted[consumer_index] {
                    continue;
                }
                if mul_has_work_or_obl
                    && !block_settlement_indices.is_empty()
                    && block_settlement_indices.contains(&consumer_index)
                {
                    break;
                }
                let cand = &block.instructions[consumer_index];
                let reads_prod = cand.operands.iter().any(|operand| {
                    operand.virtual_register == prod_reg
                        && matches!(
                            operand.access,
                            register_model::RegisterOperandAccess::Use
                                | register_model::RegisterOperandAccess::UseDef
                        )
                });
                if reads_prod {
                    if matches!(
                        cand.kind,
                        SelectedInstructionKind::WrappingAddI64
                            | SelectedInstructionKind::ExactAddI64 { .. }
                            | SelectedInstructionKind::ByteViewAddress
                    ) && cand.operands.len() == 3
                        && cand.implicit_uses.is_empty()
                        && cand.implicit_defs.is_empty()
                        && cand.clobbers.is_empty()
                        && mem_inst_ids.binary_search(&cand.id).is_err()
                    {
                        let (a0, a1, a2) = (cand.operands[0], cand.operands[1], cand.operands[2]);
                        let addend_op = if a0.virtual_register == prod_reg
                            && a1.virtual_register != prod_reg
                        {
                            Some(a1)
                        } else if a1.virtual_register == prod_reg && a0.virtual_register != prod_reg
                        {
                            Some(a0)
                        } else {
                            None
                        };
                        if let Some(addend_op) = addend_op
                            && a0.access == register_model::RegisterOperandAccess::Use
                            && a1.access == register_model::RegisterOperandAccess::Use
                            && a2.access == register_model::RegisterOperandAccess::Def
                            && a0.fixed_view.is_none()
                            && a1.fixed_view.is_none()
                            && a2.fixed_view.is_none()
                            && a0.tied_to.is_none()
                            && a1.tied_to.is_none()
                            && a2.tied_to.is_none()
                            && !a0.early_clobber
                            && !a1.early_clobber
                            && !a2.early_clobber
                            && a0.class == expected_class
                            && a1.class == expected_class
                            && a2.class == expected_class
                            && !origin_index.has_other(cand.id, a2.virtual_register)
                            && is_expected_class
                                .get(addend_op.virtual_register.0 as usize)
                                .copied()
                                .unwrap_or(false)
                            && is_expected_class
                                .get(a2.virtual_register.0 as usize)
                                .copied()
                                .unwrap_or(false)
                        {
                            let mut merged_prov =
                                block.instructions[consumer_index].provenance.clone();
                            merged_prov.merge_from(&block.instructions[producer_index].provenance);
                            if !merged_prov.work_settles_only_claimed_sites() {
                                break;
                            }
                            let destination_instruction = &mut block.instructions[consumer_index];
                            destination_instruction.kind = SelectedInstructionKind::MultiplyAddI64;
                            destination_instruction.constraint = madd_key;
                            destination_instruction.operands = [
                                selected_instructions::SelectedOperand {
                                    operand: 0,
                                    ..lhs_op
                                },
                                selected_instructions::SelectedOperand {
                                    operand: 1,
                                    ..rhs_op
                                },
                                selected_instructions::SelectedOperand {
                                    operand: 2,
                                    ..addend_op
                                },
                                selected_instructions::SelectedOperand { operand: 3, ..a2 },
                            ]
                            .into();
                            destination_instruction.implicit_uses = (implicit_uses.clone()).into();
                            destination_instruction.implicit_defs = (implicit_defs.clone()).into();
                            destination_instruction.clobbers = (clobbers.clone()).into();
                            destination_instruction.provenance = merged_prov;
                            rehomed_scratch_defs
                                .push((destination_instruction.id, a2.virtual_register));
                            deleted[producer_index] = true;
                            block_changed = true;
                            any_fused = true;
                        }
                    }
                    break;
                }
                // Stop if an intervening instruction redefines `lhs` or `rhs`, or
                // is a call/barrier/trap/obligation while `mul` carries work/obligation provenance,
                // or carries work while `mul` carries obligations.
                let clobbers_input = cand.operands.iter().any(|operand| {
                    matches!(
                        operand.access,
                        register_model::RegisterOperandAccess::Def
                            | register_model::RegisterOperandAccess::UseDef
                    ) && (operand.virtual_register == left_register
                        || operand.virtual_register == right_register)
                });
                let is_call_barrier = cand.kind.is_call_or_barrier()
                    || cand.kind.effect().may_trap
                    || cand.provenance.has_any_obligations();
                let blocks_obligation_work =
                    mul_has_obl && !cand.provenance.work_slice().is_empty();
                if clobbers_input
                    || (mul_has_work_or_obl && is_call_barrier)
                    || blocks_obligation_work
                {
                    break;
                }
            }
        }

        if block_changed {
            if has_settlements {
                let mut prefix = Vec::with_capacity(instruction_count + 1);
                let mut kept = 0u32;
                for &is_del in &deleted {
                    prefix.push(kept);
                    if !is_del {
                        kept += 1;
                    }
                }
                prefix.push(kept);
                settlement_remaps.push((block.id, prefix));
            }
            let mut register_index = 0usize;
            block.instructions.retain(|_| {
                let keep = !deleted[register_index];
                register_index += 1;
                keep
            });
        }
    }
    drop(contracts_ref);

    if any_fused {
        for (instruction_id, destination_register) in rehomed_scratch_defs {
            let virtual_register_index = function
                .virtual_registers
                .get(destination_register.0 as usize)
                .filter(|vreg| vreg.id == destination_register)
                .map(|_| destination_register.0 as usize)
                .or_else(|| {
                    function
                        .virtual_registers
                        .iter()
                        .position(|vreg| vreg.id == destination_register)
                });
            if let Some(register_index) = virtual_register_index
                && let VirtualRegisterOrigin::InstructionScratch {
                    instruction,
                    operand,
                } = &mut function.virtual_registers[register_index].origin
                && *instruction == instruction_id
            {
                *operand = 3;
            }
        }
        if !settlement_remaps.is_empty() {
            let contracts = std::sync::Arc::make_mut(&mut function.contracts);
            for settlement in &mut contracts.boundary_settlements {
                if let Some((_, prefix)) = settlement_remaps
                    .iter()
                    .find(|(block_id, _)| *block_id == settlement.block)
                    && let Some(&mapped) = prefix.get(settlement.instruction_index as usize)
                {
                    settlement.instruction_index = mapped;
                }
            }
        }
        if let Some(flags) = register_flags {
            selected_instructions::compaction::prune_dead_metadata_with_register_flags(
                function, flags,
            );
        } else {
            selected_instructions::compaction::prune_dead_metadata(function);
        }
        selected_instructions::compaction::renumber_function(function);
    }
    Ok(())
}

fn collect_vreg_def_use_facts(
    function: &SelectedFunction,
    expected_class: RegisterClassId,
) -> (Vec<u32>, Vec<u32>, Vec<bool>, Vec<bool>) {
    let vreg_count = function.virtual_registers.len();
    let mut defs = vec![0u32; vreg_count];
    let mut uses = vec![0u32; vreg_count];
    let mut pinned_or_tied = vec![false; vreg_count];
    for reg in &function.virtual_registers {
        let reg_index = reg.id.0 as usize;
        if reg_index < vreg_count {
            if reg.entry_fixed_view.is_some() {
                pinned_or_tied[reg_index] = true;
            }
            if reg.origin.is_entry_defined() || reg.entry_fixed_view.is_some() {
                defs[reg_index] = defs[reg_index].saturating_add(1);
            }
        }
        if let VirtualRegisterOrigin::SpillAddress { register, .. } = reg.origin {
            if (register.0 as usize) < vreg_count {
                uses[register.0 as usize] = uses[register.0 as usize].saturating_add(1);
                pinned_or_tied[register.0 as usize] = true;
            }
            if reg_index < vreg_count {
                uses[reg_index] = uses[reg_index].saturating_add(1);
                pinned_or_tied[reg_index] = true;
            }
        }
    }
    let is_expected_class: Vec<bool> = function
        .virtual_registers
        .iter()
        .map(|reg| reg.class == expected_class)
        .collect();

    let record_ops = |ops: &[selected_instructions::SelectedOperand],
                      defs: &mut [u32],
                      uses: &mut [u32],
                      pinned_or_tied: &mut [bool]| {
        for operand in ops {
            let reg_index = operand.virtual_register.0 as usize;
            if reg_index >= defs.len() {
                continue;
            }
            if operand.fixed_view.is_some() || operand.tied_to.is_some() || operand.early_clobber {
                pinned_or_tied[reg_index] = true;
            }
            match operand.access {
                register_model::RegisterOperandAccess::Use => {
                    uses[reg_index] = uses[reg_index].saturating_add(1);
                }
                register_model::RegisterOperandAccess::Def => {
                    defs[reg_index] = defs[reg_index].saturating_add(1);
                }
                register_model::RegisterOperandAccess::UseDef => {
                    defs[reg_index] = defs[reg_index].saturating_add(1);
                    uses[reg_index] = uses[reg_index].saturating_add(1);
                    pinned_or_tied[reg_index] = true;
                }
            }
        }
    };

    for block in &function.blocks {
        for inst in &block.instructions {
            record_ops(&inst.operands, &mut defs, &mut uses, &mut pinned_or_tied);
        }
        record_ops(
            &terminator_instruction(&block.terminator).operands,
            &mut defs,
            &mut uses,
            &mut pinned_or_tied,
        );
        for succ in crate::instruction_selection::selection::transport::TerminatorSuccessors::from_terminator(&block.terminator) {
            for binding in &succ.bindings {
                if let selected_instructions::SelectedValueTransport::Registers {
                    argument,
                    parameter,
                } = binding.transport
                {
                    if (argument.0 as usize) < vreg_count {
                        uses[argument.0 as usize] = uses[argument.0 as usize].saturating_add(1);
                    }
                    if (parameter.0 as usize) < vreg_count {
                        defs[parameter.0 as usize] = defs[parameter.0 as usize].saturating_add(1);
                    }
                }
            }
            for binding in &succ.structural_bindings {
                match binding.transport {
                    selected_instructions::SelectedStructuralTransport::WholeValue {
                        argument,
                        ..
                    } if (argument.0 as usize) < vreg_count => {
                        uses[argument.0 as usize] = uses[argument.0 as usize].saturating_add(1);
                    }
                    selected_instructions::SelectedStructuralTransport::Address {
                        base: selected_instructions::SelectedAddressBase::Register(reg),
                        ..
                    }
                    | selected_instructions::SelectedStructuralTransport::ScalarReference {
                        base: selected_instructions::SelectedAddressBase::Register(reg),
                        ..
                    } if (reg.0 as usize) < vreg_count => {
                        uses[reg.0 as usize] = uses[reg.0 as usize].saturating_add(1);
                    }
                    selected_instructions::SelectedStructuralTransport::Unused
                    | selected_instructions::SelectedStructuralTransport::ScalarReference {
                        ..
                    }
                    | selected_instructions::SelectedStructuralTransport::WholeValue { .. }
                    | selected_instructions::SelectedStructuralTransport::Address { .. } => {}
                }
            }
            if let Some(case) = &succ.structural_case {
                if let selected_instructions::SelectedCaseDispatchSource::Borrowed {
                    pointer, ..
                } = case.source
                    && (pointer.0 as usize) < vreg_count
                {
                    uses[pointer.0 as usize] = uses[pointer.0 as usize].saturating_add(1);
                }
                for payload in &case.payloads {
                    match payload.transport {
                        selected_instructions::SelectedCasePayloadTransport::Registers {
                            argument,
                            parameter,
                        } => {
                            if (argument.0 as usize) < vreg_count {
                                uses[argument.0 as usize] =
                                    uses[argument.0 as usize].saturating_add(1);
                            }
                            if (parameter.0 as usize) < vreg_count {
                                defs[parameter.0 as usize] =
                                    defs[parameter.0 as usize].saturating_add(1);
                            }
                        }
                        selected_instructions::SelectedCasePayloadTransport::Unmaterialized {
                            parameter,
                        } if (parameter.0 as usize) < vreg_count => {
                            defs[parameter.0 as usize] =
                                defs[parameter.0 as usize].saturating_add(1);
                        }
                        selected_instructions::SelectedCasePayloadTransport::Unmaterialized {
                            ..
                        }
                        | selected_instructions::SelectedCasePayloadTransport::Unused => {}
                    }
                }
            }
        }
    }

    (defs, uses, pinned_or_tied, is_expected_class)
}

fn block_has_rotate_candidate(instructions: &[SelectedInstruction]) -> bool {
    if instructions.len() < 3 {
        return false;
    }
    let mut has_shl = false;
    let mut has_shr = false;
    for instruction in instructions {
        match instruction.kind {
            SelectedInstructionKind::ShiftLeftI64Immediate { .. } => has_shl = true,
            SelectedInstructionKind::ShiftRightU64Immediate { .. } => has_shr = true,
            SelectedInstructionKind::BitwiseOrI64
            | SelectedInstructionKind::BitwiseXorI64
            | SelectedInstructionKind::WrappingAddI64
                if has_shl && has_shr =>
            {
                return true;
            }
            SelectedInstructionKind::AddShiftedLeftI64 { .. }
            | SelectedInstructionKind::ShiftedAluI64 { .. }
            | SelectedInstructionKind::ShiftedAluI32 { .. }
            | SelectedInstructionKind::MaterializeI64 { .. }
            | SelectedInstructionKind::CopyI64
            | SelectedInstructionKind::WrappingShiftLeftI64
            | SelectedInstructionKind::WrappingShiftRightI64
            | SelectedInstructionKind::WrappingShiftRightU64
            | SelectedInstructionKind::Bmi2WrappingShiftI64 { .. }
            | SelectedInstructionKind::Bmi2ExactShiftI64 { .. }
            | SelectedInstructionKind::ExactShiftLeftI64 { .. }
            | SelectedInstructionKind::ExactShiftRightI64 { .. }
            | SelectedInstructionKind::ExactShiftRightU64 { .. }
            | SelectedInstructionKind::ShiftRightI64Immediate { .. }
            | SelectedInstructionKind::RotateRightI64Immediate { .. }
            | SelectedInstructionKind::RotateRightI32Immediate { .. }
            | SelectedInstructionKind::ExtractBitsU64 { .. }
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
            | selected_instructions::selected_instruction_family!(comparison)
            | selected_instructions::selected_instruction_family!(bit_count)
            | selected_instructions::selected_instruction_family!(extension)
            | selected_instructions::selected_instruction_family!(bitwise)
            | selected_instructions::selected_instruction_family!(division)
            | selected_instructions::selected_instruction_family!(integer_arithmetic) => {}
        }
    }
    false
}

/// Fuse complementary 64-bit immediate shifts of the same value combined by
/// bitwise OR, bitwise XOR, or wrapping addition:
///   `ShiftLeftI64Immediate { shift: l }(x)` + `ShiftRightU64Immediate { shift: r }(x)`
///   with `l + r == 64` and `1 <= r <= 63`
/// into a single `RotateRightI64Immediate { shift: r }(x)` (`ror`/`extr` on
/// AArch64, `rorq` on x86-64).
///
/// Since the two shifted bit ranges are disjoint (`l + r == 64`), OR, XOR, and
/// wrapping addition all compute `x.rotate_right(r)` identically for every 64-bit
/// bit pattern. Fusion requires at least one of the two shifts to be single-use
/// (so instruction count strictly decreases) and checks that `x` is not
/// redefined between the earlier shift and the combining instruction.
fn compute_rotate_u32_clean(
    function: &SelectedFunction,
    defs: &[u32],
    normalize_entry_integers: bool,
) -> Vec<bool> {
    let vreg_count = function.virtual_registers.len();
    let mut clean = vec![false; vreg_count];
    if !normalize_entry_integers {
        for vreg in &function.virtual_registers {
            let register_index = vreg.id.0 as usize;
            if register_index >= vreg_count {
                continue;
            }
            if vreg.origin.is_entry_defined()
                && matches!(
                    vreg.scalar_type,
                    semantic_vocabulary::ScalarType::Integer(integer_type)
                        if integer_type.sign() == semantic_vocabulary::IntegerSign::Unsigned
                            && integer_type.bits().is_some_and(|bits| bits <= 32)
                )
            {
                clean[register_index] = true;
            }
        }
    }
    let mut param_all_clean = vec![true; vreg_count];
    let mut param_seen = vec![false; vreg_count];
    let mut changed = true;
    for _ in 0..8 {
        if !changed {
            break;
        }
        changed = false;
        for block in &function.blocks {
            for inst in &block.instructions {
                #[allow(
                    clippy::wildcard_enum_match_arm,
                    reason = "subset dispatch over full 595+ variant SelectedInstructionKind ISA catalog"
                )]
                let (dst_opt, is_clean) = match inst.kind {
                    SelectedInstructionKind::ZeroExtendU32
                    | SelectedInstructionKind::ZeroExtendU16
                    | SelectedInstructionKind::ZeroExtendU8
                    | SelectedInstructionKind::RotateRightI32Immediate { .. }
                    | SelectedInstructionKind::SwapBytesU32
                    | SelectedInstructionKind::CountOnesU32
                    | SelectedInstructionKind::Sse42CountOnesU32
                    | SelectedInstructionKind::TrailingZerosU32
                    | SelectedInstructionKind::Bmi1TrailingZerosU32
                    | SelectedInstructionKind::LeadingZerosU32
                    | SelectedInstructionKind::MaterializeBooleanEqual
                    | SelectedInstructionKind::MaterializeBooleanNotEqual
                    | SelectedInstructionKind::MaterializeBooleanU64LessThan
                    | SelectedInstructionKind::MaterializeBooleanI64LessThan
                    | SelectedInstructionKind::MaterializeBooleanU64LessOrEqual
                    | SelectedInstructionKind::MaterializeBooleanI64LessOrEqual
                    | SelectedInstructionKind::Load8 { .. }
                    | SelectedInstructionKind::Load16 { .. }
                    | SelectedInstructionKind::Load32 { .. }
                    | SelectedInstructionKind::Load8Frame { .. }
                    | SelectedInstructionKind::Load16Frame { .. }
                    | SelectedInstructionKind::Load32Frame { .. }
                        if inst.operands.last().is_some_and(|operand| {
                            operand.access == register_model::RegisterOperandAccess::Def
                        }) =>
                    {
                        (
                            inst.operands.last().map(|operand| operand.virtual_register),
                            true,
                        )
                    }
                    SelectedInstructionKind::BitwiseAndI64Mask { width }
                        if width <= 32
                            && inst.operands.len() == 2
                            && inst.operands[1].access
                                == register_model::RegisterOperandAccess::Def =>
                    {
                        (Some(inst.operands[1].virtual_register), true)
                    }
                    SelectedInstructionKind::BitwiseAndI64Immediate { mask }
                        if mask <= 0xffff_ffff
                            && inst.operands.len() == 2
                            && inst.operands[1].access
                                == register_model::RegisterOperandAccess::Def =>
                    {
                        (Some(inst.operands[1].virtual_register), true)
                    }
                    SelectedInstructionKind::BitwiseOrI64Immediate { mask }
                    | SelectedInstructionKind::BitwiseXorI64Immediate { mask }
                        if mask <= 0xffff_ffff
                            && inst.operands.len() == 2
                            && inst.operands[0].access
                                == register_model::RegisterOperandAccess::Use
                            && inst.operands[1].access
                                == register_model::RegisterOperandAccess::Def =>
                    {
                        let source_index = inst.operands[0].virtual_register.0 as usize;
                        (
                            Some(inst.operands[1].virtual_register),
                            source_index < vreg_count && clean[source_index],
                        )
                    }
                    SelectedInstructionKind::ShiftRightU64Immediate { shift }
                        if inst.operands.len() == 2
                            && inst.operands[0].access
                                == register_model::RegisterOperandAccess::Use
                            && inst.operands[1].access
                                == register_model::RegisterOperandAccess::Def =>
                    {
                        let source_index = inst.operands[0].virtual_register.0 as usize;
                        (
                            Some(inst.operands[1].virtual_register),
                            shift >= 32 || (source_index < vreg_count && clean[source_index]),
                        )
                    }
                    SelectedInstructionKind::MaterializeI64 { value }
                        if inst.operands.len() == 1
                            && inst.operands[0].access
                                == register_model::RegisterOperandAccess::Def =>
                    {
                        let fits = match value.into_integer_value() {
                            semantic_vocabulary::IntegerValue::Unsigned(unsigned_value) => {
                                unsigned_value <= u128::from(u32::MAX)
                            }
                            semantic_vocabulary::IntegerValue::Signed(signed_value) => {
                                signed_value >= 0 && signed_value <= i128::from(u32::MAX)
                            }
                        };
                        (Some(inst.operands[0].virtual_register), fits)
                    }
                    SelectedInstructionKind::CopyI64
                        if inst.operands.len() == 2
                            && inst.operands[0].access
                                == register_model::RegisterOperandAccess::Use
                            && inst.operands[1].access
                                == register_model::RegisterOperandAccess::Def =>
                    {
                        let source_index = inst.operands[0].virtual_register.0 as usize;
                        (
                            Some(inst.operands[1].virtual_register),
                            source_index < vreg_count && clean[source_index],
                        )
                    }
                    SelectedInstructionKind::BitwiseOrI64
                    | SelectedInstructionKind::BitwiseXorI64
                    | SelectedInstructionKind::SelectI64 { .. }
                        if inst.operands.len() == 3
                            && inst.operands[2].access
                                == register_model::RegisterOperandAccess::Def =>
                    {
                        let lhs = inst.operands[0].virtual_register.0 as usize;
                        let rhs = inst.operands[1].virtual_register.0 as usize;
                        (
                            Some(inst.operands[2].virtual_register),
                            lhs < vreg_count && rhs < vreg_count && clean[lhs] && clean[rhs],
                        )
                    }
                    SelectedInstructionKind::BitwiseAndI64
                        if inst.operands.len() == 3
                            && inst.operands[2].access
                                == register_model::RegisterOperandAccess::Def =>
                    {
                        let lhs = inst.operands[0].virtual_register.0 as usize;
                        let rhs = inst.operands[1].virtual_register.0 as usize;
                        (
                            Some(inst.operands[2].virtual_register),
                            (lhs < vreg_count && clean[lhs]) || (rhs < vreg_count && clean[rhs]),
                        )
                    }
                    _ => (None, false),
                };
                if is_clean
                    && let Some(destination) = dst_opt
                    && let destination_index = destination.0 as usize
                    && destination_index < vreg_count
                    && defs[destination_index] == 1
                    && !clean[destination_index]
                {
                    clean[destination_index] = true;
                    changed = true;
                }
            }
        }
        param_all_clean.fill(true);
        param_seen.fill(false);
        for block in &function.blocks {
            for succ in selected_instructions::terminator_successors(&block.terminator) {
                for binding in &succ.bindings {
                    let selected_instructions::SelectedValueTransport::Registers {
                        argument,
                        parameter,
                    } = binding.transport
                    else {
                        continue;
                    };
                    let dst_idx = parameter.0 as usize;
                    if dst_idx >= vreg_count {
                        continue;
                    }
                    let src_clean =
                        (argument.0 as usize) < vreg_count && clean[argument.0 as usize];
                    param_seen[dst_idx] = true;
                    if !src_clean {
                        param_all_clean[dst_idx] = false;
                    }
                }
            }
        }
        for vreg in &function.virtual_registers {
            let register_index = vreg.id.0 as usize;
            if register_index < vreg_count
                && matches!(vreg.origin, VirtualRegisterOrigin::BlockParameter { .. })
                && param_seen[register_index]
                && param_all_clean[register_index]
                && !clean[register_index]
            {
                clean[register_index] = true;
                changed = true;
            }
        }
    }
    clean
}

pub(crate) fn fuse_rotate_right(
    function: &mut SelectedFunction,
    constraints: &SelectedConstraintKeys,
    catalog: &PreparedRegisterConstraintCatalog,
    register_flags: Option<&mut Vec<bool>>,
    normalize_entry_integers: bool,
) -> Result<(), SelectedInstructionError> {
    let ror_key = constraints.extend_integer_word;
    let ror_row = row(catalog, ror_key)?;
    if ror_row.operands.len() != 2
        || ror_row.operands[0].access != register_model::RegisterOperandAccess::Use
        || ror_row.operands[1].access != register_model::RegisterOperandAccess::Def
        || ror_row.operands[0].class != ror_row.operands[1].class
        || ror_row.operands.iter().any(|operand| {
            operand.fixed_view.is_some() || operand.tied_to.is_some() || operand.early_clobber
        })
        || !ror_row.implicit_uses.is_empty()
        || !ror_row.implicit_defs.is_empty()
    {
        return Ok(());
    }
    let expected_class = ror_row.operands[0].class;
    let implicit_uses = ror_row.implicit_uses.clone();
    let implicit_defs = ror_row.implicit_defs.clone();
    let clobbers = ror_row.clobbers.clone();

    // Fast pre-check: require at least one block with an immediate left shift,
    // an immediate unsigned right shift, and a subsequent OR/XOR/WrappingAdd
    // combiner before scanning function-wide vreg uses.
    if !function
        .blocks
        .iter()
        .any(|block| block_has_rotate_candidate(&block.instructions))
    {
        return Ok(());
    }

    let vreg_count = function.virtual_registers.len();
    let (defs, mut uses, pinned_or_tied, is_expected_class) =
        collect_vreg_def_use_facts(function, expected_class);
    let mut u32_clean = compute_rotate_u32_clean(function, &defs, normalize_entry_integers);

    let mut mem_inst_ids: Vec<SelectedInstructionId> = function
        .memory_accesses
        .iter()
        .map(|access| access.instruction)
        .collect();
    if mem_inst_ids.len() > 1 && !mem_inst_ids.is_sorted() {
        mem_inst_ids.sort_unstable();
    }
    let origin_index =
        selected_instructions::compaction::OriginInstructionIndex::from_function(function);
    let has_settlements = !function.contracts.boundary_settlements.is_empty();
    let mut settlement_remaps: Vec<(selected_instructions::SelectedBlockId, Vec<u32>)> = Vec::new();
    let mut rehomed_scratch_defs: Vec<(SelectedInstructionId, VirtualRegisterId)> = Vec::new();
    let mut deleted: Vec<bool> = Vec::new();
    let mut block_settlement_indices: Vec<usize> = Vec::new();
    let mut single_def_pos = vec![usize::MAX; vreg_count];
    let mut touched_single_defs: Vec<usize> = Vec::new();
    let mut any_fused = false;

    let contracts_ref = std::sync::Arc::clone(&function.contracts);
    for block in &mut function.blocks {
        if !block_has_rotate_candidate(&block.instructions) {
            continue;
        }
        let instruction_count = block.instructions.len();
        deleted.clear();
        deleted.resize(instruction_count, false);
        block_settlement_indices.clear();
        if has_settlements {
            for settlement in &contracts_ref.boundary_settlements {
                if settlement.block == block.id {
                    block_settlement_indices.push(settlement.instruction_index as usize);
                }
            }
        }
        for (instruction_position, inst) in block.instructions.iter().enumerate() {
            for operand in &inst.operands {
                if operand.access == register_model::RegisterOperandAccess::Def {
                    let vreg_idx = operand.virtual_register.0 as usize;
                    if vreg_idx < vreg_count && defs[vreg_idx] == 1 {
                        single_def_pos[vreg_idx] = instruction_position;
                        touched_single_defs.push(vreg_idx);
                    }
                }
            }
        }
        let mut block_changed = false;

        for candidate_index in 2..instruction_count {
            if deleted[candidate_index] {
                continue;
            }
            let (a0, a1, dst_op) = {
                let cand = &block.instructions[candidate_index];
                if !matches!(
                    cand.kind,
                    SelectedInstructionKind::BitwiseOrI64
                        | SelectedInstructionKind::BitwiseXorI64
                        | SelectedInstructionKind::WrappingAddI64
                ) || cand.operands.len() != 3
                    || !cand.implicit_uses.is_empty()
                    || !cand.implicit_defs.is_empty()
                    || mem_inst_ids.binary_search(&cand.id).is_ok()
                {
                    continue;
                }
                let (o0, o1, o2) = (cand.operands[0], cand.operands[1], cand.operands[2]);
                if o0.access != register_model::RegisterOperandAccess::Use
                    || o1.access != register_model::RegisterOperandAccess::Use
                    || o2.access != register_model::RegisterOperandAccess::Def
                    || o0.fixed_view.is_some()
                    || o1.fixed_view.is_some()
                    || o2.fixed_view.is_some()
                    || o0.tied_to.is_some()
                    || o1.tied_to.is_some()
                    || o2.tied_to.is_some()
                    || o0.early_clobber
                    || o1.early_clobber
                    || o2.early_clobber
                    || o0.class != expected_class
                    || o1.class != expected_class
                    || o2.class != expected_class
                    || o0.virtual_register == o1.virtual_register
                    || !is_expected_class
                        .get(o2.virtual_register.0 as usize)
                        .copied()
                        .unwrap_or(false)
                {
                    continue;
                }
                (o0, o1, o2)
            };

            let r0 = a0.virtual_register;
            let r1 = a1.virtual_register;
            let r0_idx = r0.0 as usize;
            let r1_idx = r1.0 as usize;
            if r0_idx >= vreg_count
                || r1_idx >= vreg_count
                || defs[r0_idx] != 1
                || defs[r1_idx] != 1
                || pinned_or_tied[r0_idx]
                || pinned_or_tied[r1_idx]
                || (uses[r0_idx] != 1 && uses[r1_idx] != 1)
            {
                continue;
            }

            // Locate the two single-def shift instructions earlier in this block in O(1).
            let i0 = single_def_pos[r0_idx];
            let i1 = single_def_pos[r1_idx];
            if i0 >= candidate_index || i1 >= candidate_index || deleted[i0] || deleted[i1] {
                continue;
            }

            let is_const_u32_mask =
                |vreg: selected_instructions::VirtualRegisterId, before: usize| -> bool {
                    let vreg_idx = vreg.0 as usize;
                    if vreg_idx < vreg_count && defs[vreg_idx] == 1 {
                        let def_position = single_def_pos[vreg_idx];
                        if def_position >= before || deleted[def_position] {
                            return false;
                        }
                        let inst = &block.instructions[def_position];
                        return inst.operands.len() == 1
                            && inst.operands[0].access
                                == register_model::RegisterOperandAccess::Def
                            && inst.operands[0].virtual_register == vreg
                            && matches!(
                                inst.kind,
                                SelectedInstructionKind::MaterializeI64 {
                                    value: IMMEDIATE_0XFFFF_FFFF,
                                }
                            );
                    }
                    for def_position in (0..before).rev() {
                        if deleted[def_position] {
                            continue;
                        }
                        let inst = &block.instructions[def_position];
                        if inst.operands.iter().any(|operand| {
                            operand.access.writes() && operand.virtual_register == vreg
                        }) {
                            return inst.operands.len() == 1
                                && inst.operands[0].access
                                    == register_model::RegisterOperandAccess::Def
                                && inst.operands[0].virtual_register == vreg
                                && matches!(
                                    inst.kind,
                                    SelectedInstructionKind::MaterializeI64 {
                                        value: IMMEDIATE_0XFFFF_FFFF,
                                    }
                                );
                        }
                    }
                    false
                };

            let inspect_raw_shift = |inst_index: usize| -> Option<(
                bool,
                u8,
                selected_instructions::SelectedOperand,
                bool,
                bool,
            )> {
                let inst = &block.instructions[inst_index];
                #[allow(
                    clippy::wildcard_enum_match_arm,
                    reason = "subset dispatch over full 595+ variant SelectedInstructionKind ISA catalog"
                )]
                let (is_left, shift) = match inst.kind {
                    SelectedInstructionKind::ShiftLeftI64Immediate { shift }
                        if (1..=63).contains(&shift) =>
                    {
                        (true, shift)
                    }
                    SelectedInstructionKind::ShiftRightU64Immediate { shift }
                        if (1..=63).contains(&shift) =>
                    {
                        (false, shift)
                    }
                    _ => return None,
                };
                if inst.operands.len() != 2
                    || !inst.implicit_uses.is_empty()
                    || !inst.implicit_defs.is_empty()
                    || !inst.provenance.edges_slice().is_empty()
                    || mem_inst_ids.binary_search(&inst.id).is_ok()
                {
                    return None;
                }
                let (s0, s1) = (inst.operands[0], inst.operands[1]);
                if s0.access != register_model::RegisterOperandAccess::Use
                    || s1.access != register_model::RegisterOperandAccess::Def
                    || s0.fixed_view.is_some()
                    || s1.fixed_view.is_some()
                    || s0.tied_to.is_some()
                    || s1.tied_to.is_some()
                    || s0.early_clobber
                    || s1.early_clobber
                    || s0.class != expected_class
                    || s1.class != expected_class
                    || !is_expected_class
                        .get(s0.virtual_register.0 as usize)
                        .copied()
                        .unwrap_or(false)
                {
                    return None;
                }
                Some((
                    is_left,
                    shift,
                    s0,
                    !inst.provenance.work_slice().is_empty(),
                    inst.provenance.has_any_obligations(),
                ))
            };

            let inspect_shift = |inst_index: usize| -> Option<(
                bool,
                u8,
                selected_instructions::SelectedOperand,
                bool,
                bool,
                Option<(usize, selected_instructions::VirtualRegisterId)>,
                bool,
            )> {
                if let Some((is_left, shift, s0, work, obl)) = inspect_raw_shift(inst_index) {
                    return Some((is_left, shift, s0, work, obl, None, false));
                }
                let inst = &block.instructions[inst_index];
                if !inst.implicit_uses.is_empty()
                    || !inst.implicit_defs.is_empty()
                    || !inst.provenance.edges_slice().is_empty()
                    || mem_inst_ids.binary_search(&inst.id).is_ok()
                    || inst.operands.iter().any(|operand| {
                        operand.fixed_view.is_some()
                            || operand.tied_to.is_some()
                            || operand.early_clobber
                            || operand.class != expected_class
                    })
                {
                    return None;
                }
                #[allow(
                    clippy::wildcard_enum_match_arm,
                    reason = "subset dispatch over full 595+ variant SelectedInstructionKind ISA catalog"
                )]
                let inner_reg = match inst.kind {
                    SelectedInstructionKind::ZeroExtendU32
                    | SelectedInstructionKind::BitwiseAndI64Mask { width: 32 }
                    | SelectedInstructionKind::BitwiseAndI64Immediate { mask: 0xffff_ffff }
                        if inst.operands.len() == 2
                            && inst.operands[0].access
                                == register_model::RegisterOperandAccess::Use
                            && inst.operands[1].access
                                == register_model::RegisterOperandAccess::Def =>
                    {
                        inst.operands[0].virtual_register
                    }
                    SelectedInstructionKind::BitwiseAndI64
                        if inst.operands.len() == 3
                            && inst.operands[0].access
                                == register_model::RegisterOperandAccess::Use
                            && inst.operands[1].access
                                == register_model::RegisterOperandAccess::Use
                            && inst.operands[2].access
                                == register_model::RegisterOperandAccess::Def =>
                    {
                        if is_const_u32_mask(inst.operands[1].virtual_register, inst_index) {
                            inst.operands[0].virtual_register
                        } else if is_const_u32_mask(inst.operands[0].virtual_register, inst_index) {
                            inst.operands[1].virtual_register
                        } else {
                            return None;
                        }
                    }
                    _ => return None,
                };
                let inner_idx = inner_reg.0 as usize;
                if inner_idx >= vreg_count
                    || defs[inner_idx] != 1
                    || uses[inner_idx] != 1
                    || pinned_or_tied[inner_idx]
                {
                    return None;
                }
                let inner_pos = single_def_pos[inner_idx];
                if inner_pos >= inst_index
                    || deleted[inner_pos]
                    || block_settlement_indices.contains(&inner_pos)
                    || origin_index.has_other(block.instructions[inner_pos].id, inner_reg)
                {
                    return None;
                }
                let (true, shift, inner_s0, inner_work, inner_obl) = inspect_raw_shift(inner_pos)?
                else {
                    return None;
                };
                if shift >= 32 {
                    return None;
                }
                Some((
                    true,
                    shift,
                    inner_s0,
                    inner_work || !inst.provenance.work_slice().is_empty(),
                    inner_obl || inst.provenance.has_any_obligations(),
                    Some((inner_pos, inner_reg)),
                    true,
                ))
            };

            let (
                Some((left0, sh0, src0, work0, obl0, inner0, masked0)),
                Some((left1, sh1, src1, work1, obl1, inner1, masked1)),
            ) = (inspect_shift(i0), inspect_shift(i1))
            else {
                continue;
            };
            if left0 == left1 || src0.virtual_register != src1.virtual_register {
                continue;
            }
            let sum_shift = sh0.saturating_add(sh1);
            if sum_shift != 64 && sum_shift != 32 {
                continue;
            }
            let ror_shift = if left0 { sh1 } else { sh0 };
            let left_is_masked32 = if left0 { masked0 } else { masked1 };
            let source_register = src0.virtual_register;
            let del0 = uses[r0_idx] == 1
                && !origin_index.has_other(block.instructions[i0].id, r0)
                && !block_settlement_indices.contains(&i0);
            let del1 = uses[r1_idx] == 1
                && !origin_index.has_other(block.instructions[i1].id, r1)
                && !block_settlement_indices.contains(&i1);
            if !del0 && !del1 {
                continue;
            }

            // For 32-bit rotate (`l + r == 32`), verify that `src_reg` is
            // already zero-extended to 32 bits (so `src >> r` brings in zeros)
            // and either a trailing 32-bit mask `z` consumes `comb_reg` or the
            // left shift itself was already masked to 32 bits (`left_is_masked32`).
            let mut target_index = candidate_index;
            let mut target_dst = dst_op;
            let mut ror_src_op = src0;
            let mut del_src_def: Option<usize> = None;
            let mut is_ror32 = false;
            let mut replaces_combiner = false;
            if sum_shift == 32 {
                let source_index = source_register.0 as usize;
                let comb_register = dst_op.virtual_register;
                let comb_index = comb_register.0 as usize;
                if source_index >= vreg_count
                    || comb_index >= vreg_count
                    || !u32_clean[source_index]
                    || !block.instructions[candidate_index]
                        .provenance
                        .edges_slice()
                        .is_empty()
                {
                    continue;
                }
                let mut source_unmasked: Option<(usize, selected_instructions::SelectedOperand)> =
                    None;
                if defs[source_index] == 1 {
                    let source_def_index = single_def_pos[source_index];
                    let earliest_shift = i0
                        .min(i1)
                        .min(inner0.map_or(usize::MAX, |(pos, _)| pos))
                        .min(inner1.map_or(usize::MAX, |(pos, _)| pos));
                    if source_def_index < earliest_shift && !deleted[source_def_index] {
                        let def_position = source_def_index;
                        let inst = &block.instructions[def_position];
                        if inst.implicit_uses.is_empty()
                            && inst.implicit_defs.is_empty()
                            && inst.provenance.edges_slice().is_empty()
                            && mem_inst_ids.binary_search(&inst.id).is_err()
                            && !origin_index.has_other(inst.id, source_register)
                            && !block_settlement_indices.contains(&def_position)
                            && del0
                            && del1
                            && uses[source_index] == 2
                            && !pinned_or_tied[source_index]
                        {
                            #[allow(
                                clippy::wildcard_enum_match_arm,
                                reason = "subset dispatch over full 595+ variant SelectedInstructionKind ISA catalog"
                            )]
                            let raw_op = match inst.kind {
                                SelectedInstructionKind::ZeroExtendU32
                                | SelectedInstructionKind::BitwiseAndI64Mask { width: 32 }
                                | SelectedInstructionKind::BitwiseAndI64Immediate {
                                    mask: 0xffff_ffff,
                                } if inst.operands.len() == 2
                                    && inst.operands[0].access
                                        == register_model::RegisterOperandAccess::Use =>
                                {
                                    Some(inst.operands[0])
                                }
                                SelectedInstructionKind::BitwiseAndI64
                                    if inst.operands.len() == 3
                                        && inst.operands[0].access
                                            == register_model::RegisterOperandAccess::Use
                                        && inst.operands[1].access
                                            == register_model::RegisterOperandAccess::Use =>
                                {
                                    if is_const_u32_mask(
                                        inst.operands[1].virtual_register,
                                        def_position,
                                    ) {
                                        Some(inst.operands[0])
                                    } else if is_const_u32_mask(
                                        inst.operands[0].virtual_register,
                                        def_position,
                                    ) {
                                        Some(inst.operands[1])
                                    } else {
                                        None
                                    }
                                }
                                _ => None,
                            };
                            if let Some(rop) = raw_op
                                && inst.operands.iter().all(|operand| {
                                    operand.fixed_view.is_none()
                                        && operand.tied_to.is_none()
                                        && !operand.early_clobber
                                })
                                && rop.class == expected_class
                                && is_expected_class
                                    .get(rop.virtual_register.0 as usize)
                                    .copied()
                                    .unwrap_or(false)
                            {
                                source_unmasked = Some((def_position, rop));
                            }
                        }
                    }
                }
                // Locate an optional single 32-bit mask consumer `z > k` of `comb_reg`.
                let mut mask_match: Option<(usize, selected_instructions::SelectedOperand)> = None;
                if defs[comb_index] == 1
                    && uses[comb_index] == 1
                    && !pinned_or_tied[comb_index]
                    && !origin_index
                        .has_other(block.instructions[candidate_index].id, comb_register)
                    && !block_settlement_indices.contains(&candidate_index)
                {
                    for mask_index in (candidate_index + 1)..instruction_count {
                        if deleted[mask_index] {
                            continue;
                        }
                        let cand = &block.instructions[mask_index];
                        if !cand.implicit_uses.is_empty()
                            || !cand.implicit_defs.is_empty()
                            || mem_inst_ids.binary_search(&cand.id).is_ok()
                        {
                            continue;
                        }
                        #[allow(
                            clippy::wildcard_enum_match_arm,
                            reason = "subset dispatch over full 595+ variant SelectedInstructionKind ISA catalog"
                        )]
                        let matched_dst = match cand.kind {
                            SelectedInstructionKind::ZeroExtendU32
                            | SelectedInstructionKind::BitwiseAndI64Mask { width: 32 }
                            | SelectedInstructionKind::BitwiseAndI64Immediate {
                                mask: 0xffff_ffff,
                            } if cand.operands.len() == 2
                                && cand.operands[0].access
                                    == register_model::RegisterOperandAccess::Use
                                && cand.operands[0].virtual_register == comb_register
                                && cand.operands[1].access
                                    == register_model::RegisterOperandAccess::Def =>
                            {
                                Some(cand.operands[1])
                            }
                            SelectedInstructionKind::BitwiseAndI64
                                if cand.operands.len() == 3
                                    && cand.operands[0].access
                                        == register_model::RegisterOperandAccess::Use
                                    && cand.operands[1].access
                                        == register_model::RegisterOperandAccess::Use
                                    && cand.operands[2].access
                                        == register_model::RegisterOperandAccess::Def
                                    && ((cand.operands[0].virtual_register == comb_register
                                        && is_const_u32_mask(
                                            cand.operands[1].virtual_register,
                                            mask_index,
                                        ))
                                        || (cand.operands[1].virtual_register
                                            == comb_register
                                            && is_const_u32_mask(
                                                cand.operands[0].virtual_register,
                                                mask_index,
                                            ))) =>
                            {
                                Some(cand.operands[2])
                            }
                            _ => None,
                        };
                        if let Some(mdst) = matched_dst {
                            if cand.operands.iter().all(|operand| {
                                operand.fixed_view.is_none()
                                    && operand.tied_to.is_none()
                                    && !operand.early_clobber
                            }) && mdst.class == expected_class
                                && is_expected_class
                                    .get(mdst.virtual_register.0 as usize)
                                    .copied()
                                    .unwrap_or(false)
                            {
                                mask_match = Some((mask_index, mdst));
                            }
                            break;
                        }
                        if cand
                            .operands
                            .iter()
                            .any(|operand| operand.virtual_register == comb_register)
                        {
                            break;
                        }
                    }
                }
                if let Some((zero_index, mdst)) = mask_match {
                    target_index = zero_index;
                    target_dst = mdst;
                    replaces_combiner = true;
                } else if left_is_masked32 {
                    target_index = candidate_index;
                    target_dst = dst_op;
                    replaces_combiner = false;
                } else {
                    continue;
                }
                is_ror32 = true;
                if let Some((sp, rop)) = source_unmasked {
                    let work_sp = !block.instructions[sp].provenance.work_slice().is_empty();
                    let obl_sp = block.instructions[sp].provenance.has_any_obligations();
                    let work_or_obl_sp = work_sp || obl_sp;
                    let mut raw_blocked = work_or_obl_sp
                        && !block_settlement_indices.is_empty()
                        && block_settlement_indices
                            .iter()
                            .any(|&inst_index| inst_index > sp && inst_index <= target_index);
                    for mid_index in (sp + 1)..target_index {
                        if raw_blocked {
                            break;
                        }
                        if deleted[mid_index] {
                            continue;
                        }
                        let mid = &block.instructions[mid_index];
                        let writes_raw = mid.operands.iter().any(|operand| {
                            matches!(
                                operand.access,
                                register_model::RegisterOperandAccess::Def
                                    | register_model::RegisterOperandAccess::UseDef
                            ) && operand.virtual_register == rop.virtual_register
                        });
                        if writes_raw {
                            raw_blocked = true;
                            break;
                        }
                        let is_call_barrier = mid.kind.is_call_or_barrier()
                            || mid.kind.effect().may_trap
                            || mid.provenance.has_any_obligations();
                        if (is_call_barrier && work_or_obl_sp)
                            || (obl_sp && !mid.provenance.work_slice().is_empty())
                        {
                            raw_blocked = true;
                            break;
                        }
                    }
                    if !raw_blocked {
                        ror_src_op = rop;
                        del_src_def = Some(sp);
                    }
                }
            }

            let work_k = !block.instructions[candidate_index]
                .provenance
                .work_slice()
                .is_empty();
            let obl_k = block.instructions[candidate_index]
                .provenance
                .has_any_obligations();
            let work_or_obl_0 = work0 || obl0;
            let work_or_obl_1 = work1 || obl1;
            let work_or_obl_k = work_k || obl_k;
            let del_inner0 = if del0 { inner0 } else { None };
            let del_inner1 = if del1 { inner1 } else { None };
            let earliest = i0
                .min(i1)
                .min(del_inner0.map_or(usize::MAX, |(pos, _)| pos))
                .min(del_inner1.map_or(usize::MAX, |(pos, _)| pos));
            let mut blocked = !block_settlement_indices.is_empty()
                && block_settlement_indices.iter().any(|&settle_index| {
                    settle_index <= target_index
                        && ((del0 && work_or_obl_0 && settle_index > i0)
                            || (del1 && work_or_obl_1 && settle_index > i1)
                            || (del_inner0
                                .is_some_and(|(pos, _)| work_or_obl_0 && settle_index > pos))
                            || (del_inner1
                                .is_some_and(|(pos, _)| work_or_obl_1 && settle_index > pos))
                            || (replaces_combiner
                                && work_or_obl_k
                                && settle_index > candidate_index))
                });
            for mid_index in earliest..target_index {
                if blocked {
                    break;
                }
                if deleted[mid_index] {
                    continue;
                }
                let mid = &block.instructions[mid_index];
                let writes_src = mid.operands.iter().any(|operand| {
                    matches!(
                        operand.access,
                        register_model::RegisterOperandAccess::Def
                            | register_model::RegisterOperandAccess::UseDef
                    ) && operand.virtual_register == source_register
                });
                if writes_src {
                    blocked = true;
                    break;
                }
                let is_call_barrier = mid.kind.is_call_or_barrier()
                    || mid.kind.effect().may_trap
                    || mid.provenance.has_any_obligations();
                if is_call_barrier
                    && ((del0 && work_or_obl_0 && mid_index > i0)
                        || (del1 && work_or_obl_1 && mid_index > i1)
                        || del_inner0.is_some_and(|(pos, _)| work_or_obl_0 && mid_index > pos)
                        || del_inner1.is_some_and(|(pos, _)| work_or_obl_1 && mid_index > pos)
                        || (replaces_combiner && work_or_obl_k && mid_index > candidate_index))
                {
                    blocked = true;
                    break;
                }
                if !mid.provenance.work_slice().is_empty()
                    && ((del0 && obl0 && mid_index > i0)
                        || (del1 && obl1 && mid_index > i1)
                        || del_inner0.is_some_and(|(pos, _)| obl0 && mid_index > pos)
                        || del_inner1.is_some_and(|(pos, _)| obl1 && mid_index > pos)
                        || (replaces_combiner && obl_k && mid_index > candidate_index))
                {
                    blocked = true;
                    break;
                }
            }
            if blocked {
                continue;
            }
            // If replacing `block.instructions[target_idx]` introduces a new clobber
            // (e.g. `WrappingAddI64` (`lea`) -> `RotateRightI64Immediate` (`ror`)
            // on x86-64 clobbers `condition_flags`), ensure every newly clobbered
            // unit is dead after `target_idx` (overwritten before any use in this block, or
            // unused by a Return terminator).
            if clobbers.iter().any(|implicit_reg| {
                !block.instructions[target_index]
                    .clobbers
                    .contains(implicit_reg)
            }) {
                let mut dead_after = false;
                let mut live_after = false;
                for mid_index in (target_index + 1)..instruction_count {
                    if deleted[mid_index] {
                        continue;
                    }
                    let after = &block.instructions[mid_index];
                    if after
                        .implicit_uses
                        .iter()
                        .any(|implicit_reg| clobbers.contains(implicit_reg))
                    {
                        live_after = true;
                        break;
                    }
                    if clobbers.iter().all(|implicit_reg| {
                        after.implicit_defs.contains(implicit_reg)
                            || after.clobbers.contains(implicit_reg)
                    }) {
                        dead_after = true;
                        break;
                    }
                }
                if live_after
                    || (!dead_after
                        && (!matches!(block.terminator, SelectedTerminator::Return { .. })
                            || selected_instructions::terminator_instruction(&block.terminator)
                                .implicit_uses
                                .iter()
                                .any(|implicit_reg| clobbers.contains(implicit_reg))))
                {
                    continue;
                }
            }

            if origin_index.has_other(
                block.instructions[target_index].id,
                target_dst.virtual_register,
            ) {
                continue;
            }
            let mut merged_prov = block.instructions[target_index].provenance.clone();
            if del0 {
                merged_prov.merge_from(&block.instructions[i0].provenance);
            }
            if let Some((inner_pos, _)) = del_inner0 {
                merged_prov.merge_from(&block.instructions[inner_pos].provenance);
            }
            if del1 {
                merged_prov.merge_from(&block.instructions[i1].provenance);
            }
            if let Some((inner_pos, _)) = del_inner1 {
                merged_prov.merge_from(&block.instructions[inner_pos].provenance);
            }
            if replaces_combiner {
                merged_prov.merge_from(&block.instructions[candidate_index].provenance);
            }
            if let Some(sp) = del_src_def {
                merged_prov.merge_from(&block.instructions[sp].provenance);
            }
            if !merged_prov.work_settles_only_claimed_sites() {
                continue;
            }
            let destination_instruction = &mut block.instructions[target_index];
            destination_instruction.kind = if is_ror32 {
                SelectedInstructionKind::RotateRightI32Immediate { shift: ror_shift }
            } else {
                SelectedInstructionKind::RotateRightI64Immediate { shift: ror_shift }
            };
            destination_instruction.constraint = ror_key;
            destination_instruction.operands = [
                selected_instructions::SelectedOperand {
                    operand: 0,
                    ..ror_src_op
                },
                selected_instructions::SelectedOperand {
                    operand: 1,
                    ..target_dst
                },
            ]
            .into();
            destination_instruction.implicit_uses = (implicit_uses.clone()).into();
            destination_instruction.implicit_defs = (implicit_defs.clone()).into();
            destination_instruction.clobbers = (clobbers.clone()).into();
            destination_instruction.provenance = merged_prov;
            rehomed_scratch_defs.push((destination_instruction.id, target_dst.virtual_register));
            let target_dst_idx = target_dst.virtual_register.0 as usize;
            if is_ror32 && target_dst_idx < vreg_count && defs[target_dst_idx] == 1 {
                u32_clean[target_dst_idx] = true;
            }
            if del0 {
                deleted[i0] = true;
            }
            if let Some((inner_pos, inner_reg)) = del_inner0 {
                deleted[inner_pos] = true;
                uses[inner_reg.0 as usize] = uses[inner_reg.0 as usize].saturating_sub(1);
            }
            if del1 {
                deleted[i1] = true;
            }
            if let Some((inner_pos, inner_reg)) = del_inner1 {
                deleted[inner_pos] = true;
                uses[inner_reg.0 as usize] = uses[inner_reg.0 as usize].saturating_sub(1);
            }
            if replaces_combiner {
                deleted[candidate_index] = true;
                uses[dst_op.virtual_register.0 as usize] =
                    uses[dst_op.virtual_register.0 as usize].saturating_sub(1);
            }
            if let Some(sp) = del_src_def {
                deleted[sp] = true;
                uses[source_register.0 as usize] = 0;
            }
            uses[r0_idx] = uses[r0_idx].saturating_sub(1);
            uses[r1_idx] = uses[r1_idx].saturating_sub(1);
            block_changed = true;
            any_fused = true;
        }

        for vreg_idx in touched_single_defs.drain(..) {
            single_def_pos[vreg_idx] = usize::MAX;
        }
        if block_changed {
            if has_settlements {
                let mut prefix = Vec::with_capacity(instruction_count + 1);
                let mut kept = 0u32;
                for &is_del in &deleted {
                    prefix.push(kept);
                    if !is_del {
                        kept += 1;
                    }
                }
                prefix.push(kept);
                settlement_remaps.push((block.id, prefix));
            }
            let mut register_index = 0usize;
            block.instructions.retain(|_| {
                let keep = !deleted[register_index];
                register_index += 1;
                keep
            });
        }
    }
    drop(contracts_ref);

    if any_fused {
        for (instruction_id, destination_register) in rehomed_scratch_defs {
            let vreg_idx = function
                .virtual_registers
                .get(destination_register.0 as usize)
                .filter(|vreg| vreg.id == destination_register)
                .map(|_| destination_register.0 as usize)
                .or_else(|| {
                    function
                        .virtual_registers
                        .iter()
                        .position(|vreg| vreg.id == destination_register)
                });
            if let Some(register_index) = vreg_idx
                && let VirtualRegisterOrigin::InstructionScratch {
                    instruction,
                    operand,
                } = &mut function.virtual_registers[register_index].origin
                && *instruction == instruction_id
            {
                *operand = 1;
            }
        }
        if !settlement_remaps.is_empty() {
            let contracts = std::sync::Arc::make_mut(&mut function.contracts);
            for settlement in &mut contracts.boundary_settlements {
                if let Some((_, prefix)) = settlement_remaps
                    .iter()
                    .find(|(block_id, _)| *block_id == settlement.block)
                    && let Some(&mapped) = prefix.get(settlement.instruction_index as usize)
                {
                    settlement.instruction_index = mapped;
                }
            }
        }
        if let Some(flags) = register_flags {
            selected_instructions::compaction::prune_dead_metadata_with_register_flags(
                function, flags,
            );
        } else {
            selected_instructions::compaction::prune_dead_metadata(function);
        }
        selected_instructions::compaction::renumber_function(function);
    }
    Ok(())
}

const IMMEDIATE_0XFFFF_FFFF: selected_instructions::SelectedInt64Immediate =
    selected_instructions::SelectedInt64Immediate::unsigned(0xffff_ffff);
