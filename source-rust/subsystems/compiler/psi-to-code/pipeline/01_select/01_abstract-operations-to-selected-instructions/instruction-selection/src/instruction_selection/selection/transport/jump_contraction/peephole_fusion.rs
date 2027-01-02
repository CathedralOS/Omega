// Compare-zero branch fusion, multiply-add fusion, and rotate-right fusion for `jump_contraction`.

use super::*;

fn is_plain_operand(
    operand: &selected_instructions::SelectedOperand,
    expected_access: register_model::RegisterOperandAccess,
    expected_class: RegisterClassId,
) -> bool {
    operand.access == expected_access
        && operand.fixed_view.is_none()
        && operand.tied_to.is_none()
        && !operand.early_clobber
        && operand.class == expected_class
}

fn has_expected_class(is_expected_class: &[bool], virtual_register: VirtualRegisterId) -> bool {
    is_expected_class
        .get(virtual_register.0 as usize)
        .copied()
        .unwrap_or(false)
}

fn sorted_memory_instruction_ids(function: &SelectedFunction) -> Vec<SelectedInstructionId> {
    let mut memory_instruction_ids: Vec<SelectedInstructionId> = function
        .memory_accesses
        .iter()
        .map(|access| access.instruction)
        .collect();
    if memory_instruction_ids.len() > 1 && !memory_instruction_ids.is_sorted() {
        memory_instruction_ids.sort_unstable();
    }
    memory_instruction_ids
}

fn compact_deleted_block_instructions(
    block_id: SelectedBlockId,
    instructions: &mut Vec<SelectedInstruction>,
    deleted: &[bool],
    has_settlements: bool,
    settlement_remaps: &mut Vec<(SelectedBlockId, Vec<u32>)>,
) {
    if has_settlements {
        let mut prefix = Vec::with_capacity(deleted.len() + 1);
        let mut kept = 0u32;
        for &is_deleted in deleted {
            prefix.push(kept);
            if !is_deleted {
                kept += 1;
            }
        }
        prefix.push(kept);
        settlement_remaps.push((block_id, prefix));
    }
    let mut instruction_index = 0usize;
    instructions.retain(|_| {
        let keep = !deleted[instruction_index];
        instruction_index += 1;
        keep
    });
}

fn finish_peephole_fusion(
    function: &mut SelectedFunction,
    rehomed_scratch_defs: &[(SelectedInstructionId, VirtualRegisterId)],
    rehomed_operand_index: u16,
    settlement_remaps: &[(SelectedBlockId, Vec<u32>)],
    register_flags: Option<&mut Vec<bool>>,
) {
    for &(instruction_id, destination_register) in rehomed_scratch_defs {
        if let Some(register_index) = function.vreg_index(destination_register)
            && let VirtualRegisterOrigin::InstructionScratch {
                instruction,
                operand,
            } = &mut function.virtual_registers[register_index].origin
            && *instruction == instruction_id
        {
            *operand = rehomed_operand_index;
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
        selected_instructions::compaction::prune_dead_metadata_with_register_flags(function, flags);
    } else {
        selected_instructions::compaction::prune_dead_metadata(function);
    }
    selected_instructions::compaction::renumber_function(function);
}

fn instruction_writes_any(
    instruction: &SelectedInstruction,
    registers: &[VirtualRegisterId],
) -> bool {
    instruction.operands.iter().any(|operand| {
        matches!(
            operand.access,
            register_model::RegisterOperandAccess::Def
                | register_model::RegisterOperandAccess::UseDef
        ) && registers.contains(&operand.virtual_register)
    })
}

fn instruction_is_motion_barrier(instruction: &SelectedInstruction) -> bool {
    instruction.kind.is_call_or_barrier()
        || instruction.kind.effect().may_trap
        || instruction.provenance.has_any_obligations()
}

fn instruction_blocks_moved_provenance(
    instruction: &SelectedInstruction,
    moved_has_work_or_obligations: bool,
    moved_has_obligations: bool,
) -> bool {
    (moved_has_work_or_obligations && instruction_is_motion_barrier(instruction))
        || (moved_has_obligations && !instruction.provenance.work_slice().is_empty())
}

#[allow(clippy::too_many_arguments)]
fn has_intervening_motion_hazard(
    instructions: &[SelectedInstruction],
    deleted: &[bool],
    block_settlement_indices: &[usize],
    start_index: usize,
    target_index: usize,
    protected_registers: &[VirtualRegisterId],
    moved_has_work_or_obligations: bool,
    moved_has_obligations: bool,
) -> bool {
    if moved_has_work_or_obligations
        && !block_settlement_indices.is_empty()
        && block_settlement_indices.iter().any(|&settlement_index| {
            settlement_index > start_index && settlement_index <= target_index
        })
    {
        return true;
    }
    for middle_index in (start_index + 1)..target_index {
        if deleted[middle_index] {
            continue;
        }
        let middle_instruction = &instructions[middle_index];
        if instruction_writes_any(middle_instruction, protected_registers)
            || instruction_blocks_moved_provenance(
                middle_instruction,
                moved_has_work_or_obligations,
                moved_has_obligations,
            )
        {
            return true;
        }
    }
    false
}

fn match_u32_mask_source(
    instruction: &SelectedInstruction,
    instruction_index: usize,
    is_const_u32_mask: &impl Fn(VirtualRegisterId, usize) -> bool,
) -> Option<(
    selected_instructions::SelectedOperand,
    selected_instructions::SelectedOperand,
)> {
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 595+ variant SelectedInstructionKind ISA catalog"
    )]
    match instruction.kind {
        SelectedInstructionKind::ZeroExtendU32
        | SelectedInstructionKind::BitwiseAndI64Mask { width: 32 }
        | SelectedInstructionKind::BitwiseAndI64Immediate { mask: 0xffff_ffff }
            if instruction.operands.len() == 2
                && instruction.operands[0].access == register_model::RegisterOperandAccess::Use
                && instruction.operands[1].access == register_model::RegisterOperandAccess::Def =>
        {
            Some((instruction.operands[0], instruction.operands[1]))
        }
        SelectedInstructionKind::BitwiseAndI64
            if instruction.operands.len() == 3
                && instruction.operands[0].access == register_model::RegisterOperandAccess::Use
                && instruction.operands[1].access == register_model::RegisterOperandAccess::Use
                && instruction.operands[2].access == register_model::RegisterOperandAccess::Def =>
        {
            if is_const_u32_mask(instruction.operands[1].virtual_register, instruction_index) {
                Some((instruction.operands[0], instruction.operands[2]))
            } else if is_const_u32_mask(instruction.operands[0].virtual_register, instruction_index)
            {
                Some((instruction.operands[1], instruction.operands[2]))
            } else {
                None
            }
        }
        _ => None,
    }
}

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
    let memory_instruction_ids = sorted_memory_instruction_ids(function);
    let mut any_fused = false;
    let is_expected_class: Vec<bool> = function
        .virtual_registers
        .iter()
        .map(|register| register.class == expected_class)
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
            || !is_plain_operand(
                &last.operands[0],
                register_model::RegisterOperandAccess::Use,
                expected_class,
            )
            || !last.implicit_uses.is_empty()
            || last.provenance.has_any_obligations()
            || memory_instruction_ids.binary_search(&last.id).is_ok()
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
        if !has_expected_class(&is_expected_class, source_register) {
            continue;
        }
        let new_kind = match &block.terminator {
            SelectedTerminator::ConditionalBranch { instruction, .. }
                if instruction.kind == SelectedInstructionKind::ConditionalBranchNonZero
                    && instruction.operands.is_empty()
                    && instruction.clobbers.is_empty()
                    && !instruction.provenance.has_any_obligations()
                    && memory_instruction_ids
                        .binary_search(&instruction.id)
                        .is_err() =>
            {
                SelectedInstructionKind::BranchIfNonZeroI64
            }
            SelectedTerminator::ConditionalBranchZero { instruction, .. }
                if instruction.kind == SelectedInstructionKind::ConditionalBranchZero
                    && instruction.operands.is_empty()
                    && instruction.clobbers.is_empty()
                    && !instruction.provenance.has_any_obligations()
                    && memory_instruction_ids
                        .binary_search(&instruction.id)
                        .is_err() =>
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
        let mut merged_provenance = terminator_instruction(&block.terminator).provenance.clone();
        merged_provenance.merge_from(&last.provenance);
        if !merged_provenance.work_settles_only_claimed_sites() {
            continue;
        }
        let compare_instruction = block.instructions.pop().expect("checked last above");
        let terminator_inst = terminator_instruction_mut(&mut block.terminator);
        terminator_inst.kind = new_kind;
        terminator_inst.constraint = branch_if_zero_key;
        terminator_inst.operands = compare_instruction.operands;
        terminator_inst.implicit_uses = (implicit_uses.clone()).into();
        terminator_inst.implicit_defs = (implicit_defs.clone()).into();
        terminator_inst.clobbers = (clobbers.clone()).into();
        terminator_inst.provenance = merged_provenance;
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

    let memory_instruction_ids = sorted_memory_instruction_ids(function);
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
            let (
                left_operand,
                right_operand,
                product_register,
                multiply_has_work,
                multiply_has_obligations,
            ) = {
                let multiply = &block.instructions[producer_index];
                if !matches!(
                    multiply.kind,
                    SelectedInstructionKind::WrappingMultiplyI64
                        | SelectedInstructionKind::ExactMultiplyI64 { .. }
                ) || multiply.operands.len() != 3
                    || !multiply.implicit_uses.is_empty()
                    || !multiply.implicit_defs.is_empty()
                    || !multiply.clobbers.is_empty()
                    || !multiply.provenance.edges_slice().is_empty()
                    || memory_instruction_ids.binary_search(&multiply.id).is_ok()
                {
                    continue;
                }
                let (left_op, right_op, product_op) = (
                    multiply.operands[0],
                    multiply.operands[1],
                    multiply.operands[2],
                );
                if !is_plain_operand(
                    &left_op,
                    register_model::RegisterOperandAccess::Use,
                    expected_class,
                ) || !is_plain_operand(
                    &right_op,
                    register_model::RegisterOperandAccess::Use,
                    expected_class,
                ) || !is_plain_operand(
                    &product_op,
                    register_model::RegisterOperandAccess::Def,
                    expected_class,
                ) {
                    continue;
                }
                let product_reg = product_op.virtual_register;
                let product_index = product_reg.0 as usize;
                if product_index >= vreg_count
                    || defs[product_index] != 1
                    || uses[product_index] != 1
                    || pinned_or_tied[product_index]
                    || origin_index.has_other(multiply.id, product_reg)
                    || !is_expected_class[product_index]
                    || !has_expected_class(&is_expected_class, left_op.virtual_register)
                    || !has_expected_class(&is_expected_class, right_op.virtual_register)
                {
                    continue;
                }
                (
                    left_op,
                    right_op,
                    product_reg,
                    !multiply.provenance.work_slice().is_empty(),
                    multiply.provenance.has_any_obligations(),
                )
            };
            let multiply_has_work_or_obligations = multiply_has_work || multiply_has_obligations;
            let protected_inputs = [
                left_operand.virtual_register,
                right_operand.virtual_register,
            ];

            for consumer_index in (producer_index + 1)..instruction_count {
                if deleted[consumer_index] {
                    continue;
                }
                if multiply_has_work_or_obligations
                    && !block_settlement_indices.is_empty()
                    && block_settlement_indices.contains(&consumer_index)
                {
                    break;
                }
                let candidate = &block.instructions[consumer_index];
                let reads_product = candidate.operands.iter().any(|operand| {
                    operand.virtual_register == product_register
                        && matches!(
                            operand.access,
                            register_model::RegisterOperandAccess::Use
                                | register_model::RegisterOperandAccess::UseDef
                        )
                });
                if reads_product {
                    if matches!(
                        candidate.kind,
                        SelectedInstructionKind::WrappingAddI64
                            | SelectedInstructionKind::ExactAddI64 { .. }
                            | SelectedInstructionKind::ByteViewAddress
                    ) && candidate.operands.len() == 3
                        && candidate.implicit_uses.is_empty()
                        && candidate.implicit_defs.is_empty()
                        && candidate.clobbers.is_empty()
                        && memory_instruction_ids.binary_search(&candidate.id).is_err()
                    {
                        let (first_input, second_input, destination_operand) = (
                            candidate.operands[0],
                            candidate.operands[1],
                            candidate.operands[2],
                        );
                        let addend_operand = if first_input.virtual_register == product_register
                            && second_input.virtual_register != product_register
                        {
                            Some(second_input)
                        } else if second_input.virtual_register == product_register
                            && first_input.virtual_register != product_register
                        {
                            Some(first_input)
                        } else {
                            None
                        };
                        if let Some(addend_operand) = addend_operand
                            && is_plain_operand(
                                &first_input,
                                register_model::RegisterOperandAccess::Use,
                                expected_class,
                            )
                            && is_plain_operand(
                                &second_input,
                                register_model::RegisterOperandAccess::Use,
                                expected_class,
                            )
                            && is_plain_operand(
                                &destination_operand,
                                register_model::RegisterOperandAccess::Def,
                                expected_class,
                            )
                            && !origin_index
                                .has_other(candidate.id, destination_operand.virtual_register)
                            && has_expected_class(
                                &is_expected_class,
                                addend_operand.virtual_register,
                            )
                            && has_expected_class(
                                &is_expected_class,
                                destination_operand.virtual_register,
                            )
                        {
                            let mut merged_provenance =
                                block.instructions[consumer_index].provenance.clone();
                            merged_provenance
                                .merge_from(&block.instructions[producer_index].provenance);
                            if !merged_provenance.work_settles_only_claimed_sites() {
                                break;
                            }
                            let destination_instruction = &mut block.instructions[consumer_index];
                            destination_instruction.kind = SelectedInstructionKind::MultiplyAddI64;
                            destination_instruction.constraint = madd_key;
                            destination_instruction.operands = [
                                selected_instructions::SelectedOperand {
                                    operand: 0,
                                    ..left_operand
                                },
                                selected_instructions::SelectedOperand {
                                    operand: 1,
                                    ..right_operand
                                },
                                selected_instructions::SelectedOperand {
                                    operand: 2,
                                    ..addend_operand
                                },
                                selected_instructions::SelectedOperand {
                                    operand: 3,
                                    ..destination_operand
                                },
                            ]
                            .into();
                            destination_instruction.implicit_uses = (implicit_uses.clone()).into();
                            destination_instruction.implicit_defs = (implicit_defs.clone()).into();
                            destination_instruction.clobbers = (clobbers.clone()).into();
                            destination_instruction.provenance = merged_provenance;
                            rehomed_scratch_defs.push((
                                destination_instruction.id,
                                destination_operand.virtual_register,
                            ));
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
                if instruction_writes_any(candidate, &protected_inputs)
                    || instruction_blocks_moved_provenance(
                        candidate,
                        multiply_has_work_or_obligations,
                        multiply_has_obligations,
                    )
                {
                    break;
                }
            }
        }

        if block_changed {
            compact_deleted_block_instructions(
                block.id,
                &mut block.instructions,
                &deleted,
                has_settlements,
                &mut settlement_remaps,
            );
        }
    }
    drop(contracts_ref);

    if any_fused {
        finish_peephole_fusion(
            function,
            &rehomed_scratch_defs,
            3,
            &settlement_remaps,
            register_flags,
        );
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

    let memory_instruction_ids = sorted_memory_instruction_ids(function);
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
        for (instruction_position, instruction) in block.instructions.iter().enumerate() {
            for operand in &instruction.operands {
                if operand.access == register_model::RegisterOperandAccess::Def {
                    let register_index = operand.virtual_register.0 as usize;
                    if register_index < vreg_count && defs[register_index] == 1 {
                        single_def_pos[register_index] = instruction_position;
                        touched_single_defs.push(register_index);
                    }
                }
            }
        }
        let mut block_changed = false;

        for candidate_index in 2..instruction_count {
            if deleted[candidate_index] {
                continue;
            }
            let (first_input, second_input, destination_operand) = {
                let candidate = &block.instructions[candidate_index];
                if !matches!(
                    candidate.kind,
                    SelectedInstructionKind::BitwiseOrI64
                        | SelectedInstructionKind::BitwiseXorI64
                        | SelectedInstructionKind::WrappingAddI64
                ) || candidate.operands.len() != 3
                    || !candidate.implicit_uses.is_empty()
                    || !candidate.implicit_defs.is_empty()
                    || memory_instruction_ids.binary_search(&candidate.id).is_ok()
                {
                    continue;
                }
                let (left_operand, right_operand, result_operand) = (
                    candidate.operands[0],
                    candidate.operands[1],
                    candidate.operands[2],
                );
                if !is_plain_operand(
                    &left_operand,
                    register_model::RegisterOperandAccess::Use,
                    expected_class,
                ) || !is_plain_operand(
                    &right_operand,
                    register_model::RegisterOperandAccess::Use,
                    expected_class,
                ) || !is_plain_operand(
                    &result_operand,
                    register_model::RegisterOperandAccess::Def,
                    expected_class,
                ) || left_operand.virtual_register == right_operand.virtual_register
                    || !has_expected_class(&is_expected_class, result_operand.virtual_register)
                {
                    continue;
                }
                (left_operand, right_operand, result_operand)
            };

            let first_register = first_input.virtual_register;
            let second_register = second_input.virtual_register;
            let first_register_index = first_register.0 as usize;
            let second_register_index = second_register.0 as usize;
            if first_register_index >= vreg_count
                || second_register_index >= vreg_count
                || defs[first_register_index] != 1
                || defs[second_register_index] != 1
                || pinned_or_tied[first_register_index]
                || pinned_or_tied[second_register_index]
                || (uses[first_register_index] != 1 && uses[second_register_index] != 1)
            {
                continue;
            }

            // Locate the two single-def shift instructions earlier in this block in O(1).
            let first_shift_index = single_def_pos[first_register_index];
            let second_shift_index = single_def_pos[second_register_index];
            if first_shift_index >= candidate_index
                || second_shift_index >= candidate_index
                || deleted[first_shift_index]
                || deleted[second_shift_index]
            {
                continue;
            }

            let is_const_u32_mask = |virtual_register: selected_instructions::VirtualRegisterId,
                                     before: usize|
             -> bool {
                let register_index = virtual_register.0 as usize;
                if register_index < vreg_count && defs[register_index] == 1 {
                    let def_position = single_def_pos[register_index];
                    if def_position >= before || deleted[def_position] {
                        return false;
                    }
                    let instruction = &block.instructions[def_position];
                    return instruction.operands.len() == 1
                        && instruction.operands[0].access
                            == register_model::RegisterOperandAccess::Def
                        && instruction.operands[0].virtual_register == virtual_register
                        && matches!(
                            instruction.kind,
                            SelectedInstructionKind::MaterializeI64 {
                                value: IMMEDIATE_0XFFFF_FFFF,
                            }
                        );
                }
                for def_position in (0..before).rev() {
                    if deleted[def_position] {
                        continue;
                    }
                    let instruction = &block.instructions[def_position];
                    if instruction.operands.iter().any(|operand| {
                        operand.access.writes() && operand.virtual_register == virtual_register
                    }) {
                        return instruction.operands.len() == 1
                            && instruction.operands[0].access
                                == register_model::RegisterOperandAccess::Def
                            && instruction.operands[0].virtual_register == virtual_register
                            && matches!(
                                instruction.kind,
                                SelectedInstructionKind::MaterializeI64 {
                                    value: IMMEDIATE_0XFFFF_FFFF,
                                }
                            );
                    }
                }
                false
            };

            let inspect_raw_shift = |instruction_index: usize| -> Option<(
                bool,
                u8,
                selected_instructions::SelectedOperand,
                bool,
                bool,
            )> {
                let instruction = &block.instructions[instruction_index];
                #[allow(
                    clippy::wildcard_enum_match_arm,
                    reason = "subset dispatch over full 595+ variant SelectedInstructionKind ISA catalog"
                )]
                let (is_left, shift) = match instruction.kind {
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
                if instruction.operands.len() != 2
                    || !instruction.implicit_uses.is_empty()
                    || !instruction.implicit_defs.is_empty()
                    || !instruction.provenance.edges_slice().is_empty()
                    || memory_instruction_ids
                        .binary_search(&instruction.id)
                        .is_ok()
                {
                    return None;
                }
                let (source_operand, shifted_operand) =
                    (instruction.operands[0], instruction.operands[1]);
                if !is_plain_operand(
                    &source_operand,
                    register_model::RegisterOperandAccess::Use,
                    expected_class,
                ) || !is_plain_operand(
                    &shifted_operand,
                    register_model::RegisterOperandAccess::Def,
                    expected_class,
                ) || !has_expected_class(&is_expected_class, source_operand.virtual_register)
                {
                    return None;
                }
                Some((
                    is_left,
                    shift,
                    source_operand,
                    !instruction.provenance.work_slice().is_empty(),
                    instruction.provenance.has_any_obligations(),
                ))
            };

            let inspect_shift = |instruction_index: usize| -> Option<(
                bool,
                u8,
                selected_instructions::SelectedOperand,
                bool,
                bool,
                Option<(usize, selected_instructions::VirtualRegisterId)>,
                bool,
            )> {
                if let Some((is_left, shift, source_operand, has_work, has_obligations)) =
                    inspect_raw_shift(instruction_index)
                {
                    return Some((
                        is_left,
                        shift,
                        source_operand,
                        has_work,
                        has_obligations,
                        None,
                        false,
                    ));
                }
                let instruction = &block.instructions[instruction_index];
                if !instruction.implicit_uses.is_empty()
                    || !instruction.implicit_defs.is_empty()
                    || !instruction.provenance.edges_slice().is_empty()
                    || memory_instruction_ids
                        .binary_search(&instruction.id)
                        .is_ok()
                    || instruction.operands.iter().any(|operand| {
                        operand.fixed_view.is_some()
                            || operand.tied_to.is_some()
                            || operand.early_clobber
                            || operand.class != expected_class
                    })
                {
                    return None;
                }
                let (inner_source, _) =
                    match_u32_mask_source(instruction, instruction_index, &is_const_u32_mask)?;
                let inner_register = inner_source.virtual_register;
                let inner_register_index = inner_register.0 as usize;
                if inner_register_index >= vreg_count
                    || defs[inner_register_index] != 1
                    || uses[inner_register_index] != 1
                    || pinned_or_tied[inner_register_index]
                {
                    return None;
                }
                let inner_position = single_def_pos[inner_register_index];
                if inner_position >= instruction_index
                    || deleted[inner_position]
                    || block_settlement_indices.contains(&inner_position)
                    || origin_index.has_other(block.instructions[inner_position].id, inner_register)
                {
                    return None;
                }
                let (true, shift, inner_source_operand, inner_work, inner_obligations) =
                    inspect_raw_shift(inner_position)?
                else {
                    return None;
                };
                if shift >= 32 {
                    return None;
                }
                Some((
                    true,
                    shift,
                    inner_source_operand,
                    inner_work || !instruction.provenance.work_slice().is_empty(),
                    inner_obligations || instruction.provenance.has_any_obligations(),
                    Some((inner_position, inner_register)),
                    true,
                ))
            };

            let (
                Some((
                    first_is_left,
                    first_shift_amount,
                    first_source_operand,
                    first_has_work,
                    first_has_obligations,
                    first_inner_shift,
                    first_masked_32,
                )),
                Some((
                    second_is_left,
                    second_shift_amount,
                    second_source_operand,
                    second_has_work,
                    second_has_obligations,
                    second_inner_shift,
                    second_masked_32,
                )),
            ) = (
                inspect_shift(first_shift_index),
                inspect_shift(second_shift_index),
            )
            else {
                continue;
            };
            if first_is_left == second_is_left
                || first_source_operand.virtual_register != second_source_operand.virtual_register
            {
                continue;
            }
            let sum_shift = first_shift_amount.saturating_add(second_shift_amount);
            if sum_shift != 64 && sum_shift != 32 {
                continue;
            }
            let rotate_shift = if first_is_left {
                second_shift_amount
            } else {
                first_shift_amount
            };
            let left_is_masked_32 = if first_is_left {
                first_masked_32
            } else {
                second_masked_32
            };
            let source_register = first_source_operand.virtual_register;
            let delete_first = uses[first_register_index] == 1
                && !origin_index
                    .has_other(block.instructions[first_shift_index].id, first_register)
                && !block_settlement_indices.contains(&first_shift_index);
            let delete_second = uses[second_register_index] == 1
                && !origin_index
                    .has_other(block.instructions[second_shift_index].id, second_register)
                && !block_settlement_indices.contains(&second_shift_index);
            if !delete_first && !delete_second {
                continue;
            }

            // For 32-bit rotate (`l + r == 32`), verify that `source_register` is
            // already zero-extended to 32 bits (so `src >> r` brings in zeros)
            // and either a trailing 32-bit mask `z` consumes `combiner_register` or the
            // left shift itself was already masked to 32 bits (`left_is_masked_32`).
            let mut target_index = candidate_index;
            let mut target_destination = destination_operand;
            let mut rotate_source_operand = first_source_operand;
            let mut delete_source_def: Option<usize> = None;
            let mut is_rotate_32 = false;
            let mut replaces_combiner = false;
            if sum_shift == 32 {
                let source_index = source_register.0 as usize;
                let combiner_register = destination_operand.virtual_register;
                let combiner_index = combiner_register.0 as usize;
                if source_index >= vreg_count
                    || combiner_index >= vreg_count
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
                    let earliest_shift = first_shift_index
                        .min(second_shift_index)
                        .min(first_inner_shift.map_or(usize::MAX, |(pos, _)| pos))
                        .min(second_inner_shift.map_or(usize::MAX, |(pos, _)| pos));
                    if source_def_index < earliest_shift && !deleted[source_def_index] {
                        let def_position = source_def_index;
                        let instruction = &block.instructions[def_position];
                        if instruction.implicit_uses.is_empty()
                            && instruction.implicit_defs.is_empty()
                            && instruction.provenance.edges_slice().is_empty()
                            && memory_instruction_ids
                                .binary_search(&instruction.id)
                                .is_err()
                            && !origin_index.has_other(instruction.id, source_register)
                            && !block_settlement_indices.contains(&def_position)
                            && delete_first
                            && delete_second
                            && uses[source_index] == 2
                            && !pinned_or_tied[source_index]
                            && let Some((raw_operand, _)) =
                                match_u32_mask_source(instruction, def_position, &is_const_u32_mask)
                            && instruction.operands.iter().all(|operand| {
                                operand.fixed_view.is_none()
                                    && operand.tied_to.is_none()
                                    && !operand.early_clobber
                            })
                            && raw_operand.class == expected_class
                            && has_expected_class(&is_expected_class, raw_operand.virtual_register)
                        {
                            source_unmasked = Some((def_position, raw_operand));
                        }
                    }
                }
                // Locate an optional single 32-bit mask consumer `z > k` of `combiner_register`.
                let mut mask_match: Option<(usize, selected_instructions::SelectedOperand)> = None;
                if defs[combiner_index] == 1
                    && uses[combiner_index] == 1
                    && !pinned_or_tied[combiner_index]
                    && !origin_index
                        .has_other(block.instructions[candidate_index].id, combiner_register)
                    && !block_settlement_indices.contains(&candidate_index)
                {
                    for mask_index in (candidate_index + 1)..instruction_count {
                        if deleted[mask_index] {
                            continue;
                        }
                        let mask_candidate = &block.instructions[mask_index];
                        if !mask_candidate.implicit_uses.is_empty()
                            || !mask_candidate.implicit_defs.is_empty()
                            || memory_instruction_ids
                                .binary_search(&mask_candidate.id)
                                .is_ok()
                        {
                            continue;
                        }
                        if let Some((mask_source, masked_destination)) =
                            match_u32_mask_source(mask_candidate, mask_index, &is_const_u32_mask)
                            && mask_source.virtual_register == combiner_register
                        {
                            if mask_candidate.operands.iter().all(|operand| {
                                operand.fixed_view.is_none()
                                    && operand.tied_to.is_none()
                                    && !operand.early_clobber
                            }) && masked_destination.class == expected_class
                                && has_expected_class(
                                    &is_expected_class,
                                    masked_destination.virtual_register,
                                )
                            {
                                mask_match = Some((mask_index, masked_destination));
                            }
                            break;
                        }
                        if mask_candidate
                            .operands
                            .iter()
                            .any(|operand| operand.virtual_register == combiner_register)
                        {
                            break;
                        }
                    }
                }
                if let Some((mask_index, masked_destination)) = mask_match {
                    target_index = mask_index;
                    target_destination = masked_destination;
                    replaces_combiner = true;
                } else if left_is_masked_32 {
                    target_index = candidate_index;
                    target_destination = destination_operand;
                    replaces_combiner = false;
                } else {
                    continue;
                }
                is_rotate_32 = true;
                if let Some((source_position, raw_operand)) = source_unmasked {
                    let source_has_work = !block.instructions[source_position]
                        .provenance
                        .work_slice()
                        .is_empty();
                    let source_has_obligations = block.instructions[source_position]
                        .provenance
                        .has_any_obligations();
                    if !has_intervening_motion_hazard(
                        &block.instructions,
                        &deleted,
                        &block_settlement_indices,
                        source_position,
                        target_index,
                        &[raw_operand.virtual_register],
                        source_has_work || source_has_obligations,
                        source_has_obligations,
                    ) {
                        rotate_source_operand = raw_operand;
                        delete_source_def = Some(source_position);
                    }
                }
            }

            let combiner_has_work = !block.instructions[candidate_index]
                .provenance
                .work_slice()
                .is_empty();
            let combiner_has_obligations = block.instructions[candidate_index]
                .provenance
                .has_any_obligations();
            let first_has_work_or_obligations = first_has_work || first_has_obligations;
            let second_has_work_or_obligations = second_has_work || second_has_obligations;
            let combiner_has_work_or_obligations = combiner_has_work || combiner_has_obligations;
            let deleted_first_inner = if delete_first {
                first_inner_shift
            } else {
                None
            };
            let deleted_second_inner = if delete_second {
                second_inner_shift
            } else {
                None
            };
            let earliest = first_shift_index
                .min(second_shift_index)
                .min(deleted_first_inner.map_or(usize::MAX, |(pos, _)| pos))
                .min(deleted_second_inner.map_or(usize::MAX, |(pos, _)| pos));
            let any_moved_with_work_or_obl_before = |limit: usize| {
                (delete_first && first_has_work_or_obligations && limit > first_shift_index)
                    || (delete_second
                        && second_has_work_or_obligations
                        && limit > second_shift_index)
                    || deleted_first_inner
                        .is_some_and(|(pos, _)| first_has_work_or_obligations && limit > pos)
                    || deleted_second_inner
                        .is_some_and(|(pos, _)| second_has_work_or_obligations && limit > pos)
                    || (replaces_combiner
                        && combiner_has_work_or_obligations
                        && limit > candidate_index)
            };
            let any_moved_with_obl_before = |limit: usize| {
                (delete_first && first_has_obligations && limit > first_shift_index)
                    || (delete_second && second_has_obligations && limit > second_shift_index)
                    || deleted_first_inner
                        .is_some_and(|(pos, _)| first_has_obligations && limit > pos)
                    || deleted_second_inner
                        .is_some_and(|(pos, _)| second_has_obligations && limit > pos)
                    || (replaces_combiner && combiner_has_obligations && limit > candidate_index)
            };
            let mut blocked = !block_settlement_indices.is_empty()
                && block_settlement_indices.iter().any(|&settle_index| {
                    settle_index <= target_index && any_moved_with_work_or_obl_before(settle_index)
                });
            for middle_index in earliest..target_index {
                if blocked {
                    break;
                }
                if deleted[middle_index] {
                    continue;
                }
                let middle_instruction = &block.instructions[middle_index];
                if instruction_writes_any(middle_instruction, &[source_register])
                    || instruction_blocks_moved_provenance(
                        middle_instruction,
                        any_moved_with_work_or_obl_before(middle_index),
                        any_moved_with_obl_before(middle_index),
                    )
                {
                    blocked = true;
                    break;
                }
            }
            if blocked {
                continue;
            }
            // If replacing `block.instructions[target_index]` introduces a new clobber
            // (e.g. `WrappingAddI64` (`lea`) -> `RotateRightI64Immediate` (`ror`)
            // on x86-64 clobbers `condition_flags`), ensure every newly clobbered
            // unit is dead after `target_index` (overwritten before any use in this block, or
            // unused by a Return terminator).
            if clobbers.iter().any(|implicit_register| {
                !block.instructions[target_index]
                    .clobbers
                    .contains(implicit_register)
            }) {
                let mut dead_after = false;
                let mut live_after = false;
                for middle_index in (target_index + 1)..instruction_count {
                    if deleted[middle_index] {
                        continue;
                    }
                    let after = &block.instructions[middle_index];
                    if after
                        .implicit_uses
                        .iter()
                        .any(|implicit_register| clobbers.contains(implicit_register))
                    {
                        live_after = true;
                        break;
                    }
                    if clobbers.iter().all(|implicit_register| {
                        after.implicit_defs.contains(implicit_register)
                            || after.clobbers.contains(implicit_register)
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
                                .any(|implicit_register| clobbers.contains(implicit_register))))
                {
                    continue;
                }
            }

            if origin_index.has_other(
                block.instructions[target_index].id,
                target_destination.virtual_register,
            ) {
                continue;
            }
            let mut merged_provenance = block.instructions[target_index].provenance.clone();
            if delete_first {
                merged_provenance.merge_from(&block.instructions[first_shift_index].provenance);
            }
            if let Some((inner_position, _)) = deleted_first_inner {
                merged_provenance.merge_from(&block.instructions[inner_position].provenance);
            }
            if delete_second {
                merged_provenance.merge_from(&block.instructions[second_shift_index].provenance);
            }
            if let Some((inner_position, _)) = deleted_second_inner {
                merged_provenance.merge_from(&block.instructions[inner_position].provenance);
            }
            if replaces_combiner {
                merged_provenance.merge_from(&block.instructions[candidate_index].provenance);
            }
            if let Some(source_position) = delete_source_def {
                merged_provenance.merge_from(&block.instructions[source_position].provenance);
            }
            if !merged_provenance.work_settles_only_claimed_sites() {
                continue;
            }
            let destination_instruction = &mut block.instructions[target_index];
            destination_instruction.kind = if is_rotate_32 {
                SelectedInstructionKind::RotateRightI32Immediate {
                    shift: rotate_shift,
                }
            } else {
                SelectedInstructionKind::RotateRightI64Immediate {
                    shift: rotate_shift,
                }
            };
            destination_instruction.constraint = ror_key;
            destination_instruction.operands = [
                selected_instructions::SelectedOperand {
                    operand: 0,
                    ..rotate_source_operand
                },
                selected_instructions::SelectedOperand {
                    operand: 1,
                    ..target_destination
                },
            ]
            .into();
            destination_instruction.implicit_uses = (implicit_uses.clone()).into();
            destination_instruction.implicit_defs = (implicit_defs.clone()).into();
            destination_instruction.clobbers = (clobbers.clone()).into();
            destination_instruction.provenance = merged_provenance;
            rehomed_scratch_defs.push((
                destination_instruction.id,
                target_destination.virtual_register,
            ));
            let target_destination_index = target_destination.virtual_register.0 as usize;
            if is_rotate_32
                && target_destination_index < vreg_count
                && defs[target_destination_index] == 1
            {
                u32_clean[target_destination_index] = true;
            }
            if delete_first {
                deleted[first_shift_index] = true;
            }
            if let Some((inner_position, inner_register)) = deleted_first_inner {
                deleted[inner_position] = true;
                uses[inner_register.0 as usize] = uses[inner_register.0 as usize].saturating_sub(1);
            }
            if delete_second {
                deleted[second_shift_index] = true;
            }
            if let Some((inner_position, inner_register)) = deleted_second_inner {
                deleted[inner_position] = true;
                uses[inner_register.0 as usize] = uses[inner_register.0 as usize].saturating_sub(1);
            }
            if replaces_combiner {
                deleted[candidate_index] = true;
                uses[destination_operand.virtual_register.0 as usize] =
                    uses[destination_operand.virtual_register.0 as usize].saturating_sub(1);
            }
            if let Some(source_position) = delete_source_def {
                deleted[source_position] = true;
                uses[source_register.0 as usize] = 0;
            }
            uses[first_register_index] = uses[first_register_index].saturating_sub(1);
            uses[second_register_index] = uses[second_register_index].saturating_sub(1);
            block_changed = true;
            any_fused = true;
        }

        for register_index in touched_single_defs.drain(..) {
            single_def_pos[register_index] = usize::MAX;
        }
        if block_changed {
            compact_deleted_block_instructions(
                block.id,
                &mut block.instructions,
                &deleted,
                has_settlements,
                &mut settlement_remaps,
            );
        }
    }
    drop(contracts_ref);

    if any_fused {
        finish_peephole_fusion(
            function,
            &rehomed_scratch_defs,
            1,
            &settlement_remaps,
            register_flags,
        );
    }
    Ok(())
}

const IMMEDIATE_0XFFFF_FFFF: selected_instructions::SelectedInt64Immediate =
    selected_instructions::SelectedInt64Immediate::unsigned(0xffff_ffff);
