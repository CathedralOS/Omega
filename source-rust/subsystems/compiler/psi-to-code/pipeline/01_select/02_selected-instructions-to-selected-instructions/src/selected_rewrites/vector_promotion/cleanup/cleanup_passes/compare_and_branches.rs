// Compare-zero branch fusion and constant-branch folding.

use super::*;

/// Fuse trailing `CompareI64Zero(v)` or `CompareI64Immediate(v, 0)` followed by
/// `ConditionalBranchNonZero` / `ConditionalBranchZero` into a single-instruction
/// `BranchIfNonZeroI64(v)` (`cbnz`) / `BranchIfZeroI64(v)` (`cbz`) when the
/// target supplies `keys.branch_if_zero`.
///
/// Running this at the end of vector promotion catches all zero comparisons
/// created by call inlining, `fold_scalar_immediates`, and
/// `fold_boolean_branches`, while running after `if_convert_diamonds` so
/// scalar diamonds still lower to `SelectI64` (`csel`) first.
pub(in crate::selected_rewrites::vector_promotion) fn fuse_compare_zero_branches(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
) -> bool {
    let Some(branch_if_zero_key) = keys.branch_if_zero else {
        return false;
    };
    let Some(constraint_row) = environment.constraint(branch_if_zero_key) else {
        return false;
    };
    if constraint_row.operands.len() != 1
        || constraint_row.operands[0].access != RegisterOperandAccess::Use
        || constraint_row.operands[0].fixed_view.is_some()
        || constraint_row.operands[0].tied_to.is_some()
        || constraint_row.operands[0].early_clobber
        || !constraint_row.clobbers.is_empty()
    {
        return false;
    }
    let expected_class = constraint_row.operands[0].class;
    let has_candidate =
        function.blocks.iter().any(|block| {
            let is_flag_branch = matches!(
                &block.terminator,
                SelectedTerminator::ConditionalBranch { instruction, .. }
                    if instruction.kind == SelectedInstructionKind::ConditionalBranchNonZero
                        && instruction.operands.is_empty()
            ) || matches!(
                &block.terminator,
                SelectedTerminator::ConditionalBranchZero { instruction, .. }
                    if instruction.kind == SelectedInstructionKind::ConditionalBranchZero
                        && instruction.operands.is_empty()
            );
            if is_flag_branch && block.instructions.last().is_some_and(|last| {
                matches!(
                    last.kind,
                    SelectedInstructionKind::CompareI64Zero
                        | SelectedInstructionKind::CompareI64Immediate {
                            immediate: selected_instructions::SelectedInt64Immediate::UNSIGNED_ZERO
                                | selected_instructions::SelectedInt64Immediate::SIGNED_ZERO,
                        }
                )
            }) {
                return true;
            }
            let is_cbz_branch = matches!(
                &block.terminator,
                SelectedTerminator::ConditionalBranch { instruction, .. }
                    if instruction.kind == SelectedInstructionKind::BranchIfNonZeroI64
                        && instruction.operands.len() == 1
            ) || matches!(
                &block.terminator,
                SelectedTerminator::ConditionalBranchZero { instruction, .. }
                    if instruction.kind == SelectedInstructionKind::BranchIfZeroI64
                        && instruction.operands.len() == 1
            );
            is_cbz_branch
                && block.instructions.len() >= 2
                && matches!(
                    block.instructions[block.instructions.len() - 1].kind,
                    SelectedInstructionKind::MaterializeBooleanEqual
                        | SelectedInstructionKind::MaterializeBooleanNotEqual
                )
                && matches!(
                    block.instructions[block.instructions.len() - 2].kind,
                    SelectedInstructionKind::CompareI64Zero
                        | SelectedInstructionKind::CompareI64Immediate {
                            immediate: selected_instructions::SelectedInt64Immediate::UNSIGNED_ZERO
                                | selected_instructions::SelectedInt64Immediate::SIGNED_ZERO,
                        }
                )
        });
    if !has_candidate {
        return false;
    }
    let flag_units = environment
        .constraint(keys.compare_i64)
        .map(|row| row.implicit_defs.as_slice())
        .unwrap_or(&[]);
    if flag_units.is_empty() {
        return false;
    }
    let flags_live_on_entry =
        super::strength_reduce::compute_flags_live_on_entry(&function.blocks, flag_units);
    let origin_index =
        selected_instructions::compaction::OriginInstructionIndex::from_function(function);
    let has_mem_accesses = !function.memory_accesses.is_empty();
    let mem_inst_ids = (function.memory_accesses.len() > 8).then(|| {
        let mut set = StampSet::new();
        for access in &function.memory_accesses {
            set.insert(access.instruction.0);
        }
        set
    });
    let mut any_fused = false;
    let block_count = function.blocks.len();
    for block_index in 0..block_count {
        let block = &function.blocks[block_index];
        if !super::strength_reduce::flags_dead_into_successors(
            &block.terminator,
            &flags_live_on_entry,
        ) {
            continue;
        }
        let has_op_continuation =
            terminator_successors(&block.terminator)
                .iter()
                .any(|successor| {
                    matches!(
                        successor.role,
                        SelectedSuccessorRole::OperationContinuation { .. }
                    )
                });
        let Some(last) = block.instructions.last() else {
            continue;
        };
        let is_memory_instruction = has_mem_accesses
            && if let Some(ref set) = mem_inst_ids {
                set.contains(last.id.0)
            } else {
                function
                    .memory_accesses
                    .iter()
                    .any(|access| access.instruction == last.id)
            };
        if !matches!(
            last.kind,
            SelectedInstructionKind::CompareI64Zero
                | SelectedInstructionKind::CompareI64Immediate {
                    immediate: selected_instructions::SelectedInt64Immediate::UNSIGNED_ZERO
                        | selected_instructions::SelectedInt64Immediate::SIGNED_ZERO,
                }
        ) || last.operands.len() != 1
            || last.operands[0].access != RegisterOperandAccess::Use
            || last.operands[0].class != expected_class
            || last.operands[0].fixed_view.is_some()
            || last.operands[0].tied_to.is_some()
            || last.operands[0].early_clobber
            || !last.implicit_uses.is_empty()
            || origin_index.has_any(last.id)
            || last.provenance.has_any_obligations()
            || !last.provenance.edges_slice().is_empty()
            || !last.provenance.work_settles_only_claimed_sites()
            || (has_op_continuation && !last.provenance.work_slice().is_empty())
            || is_memory_instruction
        {
            continue;
        }
        let last_index = block.instructions.len() - 1;
        let block_id = block.id;
        if function.boundary_settlements.iter().any(|settlement| {
            settlement.block == block_id && (settlement.instruction_index as usize) >= last_index
        }) {
            continue;
        }
        let source_register = last.operands[0].virtual_register;
        let vreg_matches_class = function
            .virtual_register(source_register)
            .is_some_and(|reg| reg.class == expected_class);
        if !vreg_matches_class {
            continue;
        }
        let new_kind = match &block.terminator {
            SelectedTerminator::ConditionalBranch { instruction, .. }
                if instruction.kind == SelectedInstructionKind::ConditionalBranchNonZero
                    && instruction.operands.is_empty()
                    && instruction.clobbers.is_empty()
                    && instruction.provenance.work_settles_only_claimed_sites() =>
            {
                SelectedInstructionKind::BranchIfNonZeroI64
            }
            SelectedTerminator::ConditionalBranchZero { instruction, .. }
                if instruction.kind == SelectedInstructionKind::ConditionalBranchZero
                    && instruction.operands.is_empty()
                    && instruction.clobbers.is_empty()
                    && instruction.provenance.work_settles_only_claimed_sites() =>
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
        let block = &mut function.blocks[block_index];
        let cmp = block.instructions.pop().expect("checked last above");
        let term = selected_instructions::terminator_instruction_mut(&mut block.terminator);
        term.kind = new_kind;
        term.constraint = branch_if_zero_key;
        term.operands = cmp.operands;
        term.implicit_uses = (constraint_row.implicit_uses.as_slice()).into();
        term.implicit_defs = (constraint_row.implicit_defs.as_slice()).into();
        term.clobbers = (constraint_row.clobbers.as_slice()).into();
        merge_provenance_into(&mut term.provenance, cmp.provenance);
        any_fused = true;
    }

    // Second pass: collapse trailing `[CompareI64Zero(x) | CompareI64Immediate(0)(x),
    // MaterializeBooleanNotEqual(b) | MaterializeBooleanEqual(b)]` feeding
    // `BranchIfZeroI64(b) | BranchIfNonZeroI64(b)` directly into `BranchIf*(x)`
    // when `b` is single-def and single-use and NZCV flags are dead on exit.
    let has_cset_cbz = function.blocks.iter().any(|block| {
        block.instructions.len() >= 2
            && matches!(
                block.instructions[block.instructions.len() - 1].kind,
                SelectedInstructionKind::MaterializeBooleanEqual
                    | SelectedInstructionKind::MaterializeBooleanNotEqual
            )
            && matches!(
                block.instructions[block.instructions.len() - 2].kind,
                SelectedInstructionKind::CompareI64Zero
                    | SelectedInstructionKind::CompareI64Immediate {
                        immediate: selected_instructions::SelectedInt64Immediate::UNSIGNED_ZERO
                            | selected_instructions::SelectedInt64Immediate::SIGNED_ZERO,
                    }
            )
            && (matches!(
                &block.terminator,
                SelectedTerminator::ConditionalBranch { instruction, .. }
                    if instruction.kind == SelectedInstructionKind::BranchIfNonZeroI64
                        && instruction.operands.len() == 1
            ) || matches!(
                &block.terminator,
                SelectedTerminator::ConditionalBranchZero { instruction, .. }
                    if instruction.kind == SelectedInstructionKind::BranchIfZeroI64
                        && instruction.operands.len() == 1
            ))
    });
    if has_cset_cbz {
        let use_counts = super::cleanup::collect_vreg_use_counts(function);
        let multi_def = super::collect_multi_def_vregs(function);
        for block_index in 0..block_count {
            let block = &function.blocks[block_index];
            if block.instructions.len() < 2
                || !super::strength_reduce::flags_dead_into_successors(
                    &block.terminator,
                    &flags_live_on_entry,
                )
            {
                continue;
            }
            let (term_register, term_is_nonzero) = match &block.terminator {
                SelectedTerminator::ConditionalBranch { instruction, .. }
                    if instruction.kind == SelectedInstructionKind::BranchIfNonZeroI64
                        && instruction.operands.len() == 1
                        && instruction.clobbers.is_empty()
                        && instruction.provenance.work_settles_only_claimed_sites() =>
                {
                    (instruction.operands[0].virtual_register, true)
                }
                SelectedTerminator::ConditionalBranchZero { instruction, .. }
                    if instruction.kind == SelectedInstructionKind::BranchIfZeroI64
                        && instruction.operands.len() == 1
                        && instruction.clobbers.is_empty()
                        && instruction.provenance.work_settles_only_claimed_sites() =>
                {
                    (instruction.operands[0].virtual_register, false)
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
            let instruction_count = block.instructions.len();
            let cmp = &block.instructions[instruction_count - 2];
            let mat = &block.instructions[instruction_count - 1];
            let invert = match mat.kind {
                SelectedInstructionKind::MaterializeBooleanNotEqual => false,
                SelectedInstructionKind::MaterializeBooleanEqual => true,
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
                | SelectedInstructionKind::MaterializeBooleanU64LessThan
                | SelectedInstructionKind::MaterializeBooleanI64LessThan
                | SelectedInstructionKind::MaterializeBooleanU64LessOrEqual
                | SelectedInstructionKind::MaterializeBooleanI64LessOrEqual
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
                | selected_instructions::selected_instruction_family!(integer_arithmetic) => {
                    continue;
                }
            };
            if mat.operands.len() != 1
                || mat.operands[0].access != RegisterOperandAccess::Def
                || mat.operands[0].virtual_register != term_register
                || mat.operands[0].fixed_view.is_some()
                || mat.operands[0].tied_to.is_some()
                || mat.operands[0].early_clobber
                || !mat.implicit_defs.is_empty()
                || !mat.clobbers.is_empty()
                || mat.provenance.has_any_obligations()
                || !mat.provenance.edges_slice().is_empty()
                || !mat.provenance.work_settles_only_claimed_sites()
                || origin_index.has_other(mat.id, term_register)
                || use_counts.get(term_register.0).copied().unwrap_or(0) != 1
                || multi_def.contains(&term_register)
            {
                continue;
            }
            if !matches!(
                cmp.kind,
                SelectedInstructionKind::CompareI64Zero
                    | SelectedInstructionKind::CompareI64Immediate {
                        immediate: selected_instructions::SelectedInt64Immediate::UNSIGNED_ZERO
                            | selected_instructions::SelectedInt64Immediate::SIGNED_ZERO,
                    }
            ) || cmp.operands.len() != 1
                || cmp.operands[0].access != RegisterOperandAccess::Use
                || cmp.operands[0].class != expected_class
                || cmp.operands[0].fixed_view.is_some()
                || cmp.operands[0].tied_to.is_some()
                || cmp.operands[0].early_clobber
                || !cmp.implicit_uses.is_empty()
                || origin_index.has_any(cmp.id)
                || cmp.provenance.has_any_obligations()
                || !cmp.provenance.edges_slice().is_empty()
                || !cmp.provenance.work_settles_only_claimed_sites()
            {
                continue;
            }
            let has_op_continuation =
                terminator_successors(&block.terminator)
                    .iter()
                    .any(|successor| {
                        matches!(
                            successor.role,
                            SelectedSuccessorRole::OperationContinuation { .. }
                        )
                    });
            if has_op_continuation
                && (!cmp.provenance.work_slice().is_empty()
                    || !mat.provenance.work_slice().is_empty())
            {
                continue;
            }
            let is_mem = |id: SelectedInstructionId| {
                has_mem_accesses
                    && if let Some(ref set) = mem_inst_ids {
                        set.contains(id.0)
                    } else {
                        function
                            .memory_accesses
                            .iter()
                            .any(|access| access.instruction == id)
                    }
            };
            if is_mem(cmp.id) || is_mem(mat.id) {
                continue;
            }
            let block_id = block.id;
            if function.boundary_settlements.iter().any(|settlement| {
                settlement.block == block_id
                    && (settlement.instruction_index as usize) >= instruction_count - 2
            }) {
                continue;
            }
            let source_register = cmp.operands[0].virtual_register;
            let vreg_matches_class = function
                .virtual_register(source_register)
                .is_some_and(|reg| reg.class == expected_class);
            if !vreg_matches_class {
                continue;
            }
            let block = &mut function.blocks[block_index];
            let mat = block.instructions.pop().expect("checked len >= 2");
            let cmp = block.instructions.pop().expect("checked len >= 2");
            if invert {
                let inverted = match block.terminator.clone() {
                    SelectedTerminator::ConditionalBranch {
                        mut instruction,
                        when_nonzero,
                        when_zero,
                    } => {
                        debug_assert!(term_is_nonzero);
                        instruction.kind = SelectedInstructionKind::BranchIfZeroI64;
                        instruction.operands = cmp.operands;
                        merge_provenance_into(&mut instruction.provenance, cmp.provenance);
                        merge_provenance_into(&mut instruction.provenance, mat.provenance);
                        SelectedTerminator::ConditionalBranchZero {
                            instruction,
                            when_zero: when_nonzero,
                            when_nonzero: when_zero,
                        }
                    }
                    SelectedTerminator::ConditionalBranchZero {
                        mut instruction,
                        when_zero,
                        when_nonzero,
                    } => {
                        debug_assert!(!term_is_nonzero);
                        instruction.kind = SelectedInstructionKind::BranchIfNonZeroI64;
                        instruction.operands = cmp.operands;
                        merge_provenance_into(&mut instruction.provenance, cmp.provenance);
                        merge_provenance_into(&mut instruction.provenance, mat.provenance);
                        SelectedTerminator::ConditionalBranch {
                            instruction,
                            when_nonzero: when_zero,
                            when_zero: when_nonzero,
                        }
                    }
                    other @ (SelectedTerminator::EliminateEmpty { .. }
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
                    | SelectedTerminator::TailCall { .. }) => other,
                };
                block.terminator = inverted;
            } else {
                let term = selected_instructions::terminator_instruction_mut(&mut block.terminator);
                term.operands = cmp.operands;
                merge_provenance_into(&mut term.provenance, cmp.provenance);
                merge_provenance_into(&mut term.provenance, mat.provenance);
            }
            any_fused = true;
        }
    }
    any_fused
}

fn eval_select_condition(
    cond: selected_instructions::SelectI64Condition,
    left_operand: u64,
    right_operand: u64,
) -> bool {
    use selected_instructions::SelectI64Condition as C;
    match cond {
        C::Equal => left_operand == right_operand,
        C::NotEqual => left_operand != right_operand,
        C::U64LessThan => left_operand < right_operand,
        C::I64LessThan => (left_operand as i64) < (right_operand as i64),
        C::U64GreaterOrEqual => left_operand >= right_operand,
        C::I64GreaterOrEqual => (left_operand as i64) >= (right_operand as i64),
        C::U64LessOrEqual => left_operand <= right_operand,
        C::I64LessOrEqual => (left_operand as i64) <= (right_operand as i64),
        C::U64GreaterThan => left_operand > right_operand,
        C::I64GreaterThan => (left_operand as i64) > (right_operand as i64),
    }
}

/// Fold constant comparisons feeding `SelectI64`, `MaterializeBoolean*`, or
/// conditional branch terminators (as well as `BranchIfZeroI64`/`BranchIfNonZeroI64`
/// on known constants), replacing decided conditional branches with unconditional
/// `Jump`s and pruning blocks that become unreachable from `entry_block`.
///
/// When `preserve_calls` is true (under `SelectedPackedVectorPromotion`, whose
/// structural postcondition requires `calls_and_entry_unchanged`), any branch fold
/// that would make a call-containing block (or a block ordered before `entry_block`)
/// unreachable from `entry_block` is skipped so neither calls nor `entry_block` can
/// change.
fn lookup_block_pos(
    blocks: &selected_instructions::SelectedBlocks,
    blocks_sorted: bool,
    by_id: &StampMap<usize>,
    block_id: SelectedBlockId,
) -> Option<usize> {
    if blocks_sorted {
        let candidate = block_id.0 as usize;
        if blocks
            .get(candidate)
            .is_some_and(|block| block.id == block_id)
        {
            return Some(candidate);
        }
        let mut low = 0usize;
        let mut high = blocks.len();
        while low < high {
            let mid = low + (high - low) / 2;
            match blocks[mid].id.cmp(&block_id) {
                std::cmp::Ordering::Equal => return Some(mid),
                std::cmp::Ordering::Less => low = mid + 1,
                std::cmp::Ordering::Greater => high = mid,
            }
        }
        None
    } else {
        by_id.get(block_id.0).copied()
    }
}

fn all_protected_reachable_after_fold(
    blocks: &selected_instructions::SelectedBlocks,
    entry_block: SelectedBlockId,
    folded_index: usize,
    live_target: SelectedBlockId,
    protected_blocks: &[usize],
) -> bool {
    if protected_blocks.is_empty() {
        return true;
    }
    let blocks_sorted = blocks.iter().is_sorted_by_key(|block| block.id);
    let mut by_id: StampMap<usize> = StampMap::new();
    if !blocks_sorted {
        for (block_index, block) in blocks.iter().enumerate() {
            by_id.insert(block.id.0, block_index);
        }
    }
    let Some(entry_idx) = lookup_block_pos(blocks, blocks_sorted, &by_id, entry_block) else {
        return false;
    };
    let mut reachable = vec![false; blocks.len()];
    let mut stack = vec![entry_idx];
    reachable[entry_idx] = true;
    while let Some(block_index) = stack.pop() {
        if block_index == folded_index {
            if let Some(next) = lookup_block_pos(blocks, blocks_sorted, &by_id, live_target)
                && !reachable[next]
            {
                reachable[next] = true;
                stack.push(next);
            }
        } else {
            for succ in terminator_successors(&blocks[block_index].terminator) {
                if let Some(next) = lookup_block_pos(blocks, blocks_sorted, &by_id, succ.block)
                    && !reachable[next]
                {
                    reachable[next] = true;
                    stack.push(next);
                }
            }
        }
    }
    protected_blocks
        .iter()
        .all(|&block_index| reachable[block_index])
}

#[derive(Default)]
pub(crate) struct ConstBranchScratch {
    non_global_const: StampSet,
    global_consts: StampMap<u64>,
    flags: super::strength_reduce::FlagLivenessScratch,
    mem_access_insts: StampSet,
    use_counts: StampMap<usize>,
    protected_origin_insts: StampSet,
    settlements: Vec<(SelectedBlockId, usize)>,
    protected_blocks: Vec<usize>,
    local_consts: StampMap<u64>,
    copy_edges: Vec<(VirtualRegisterId, VirtualRegisterId)>,
    candidate_blocks: Vec<usize>,
}

#[cfg(test)]
pub(crate) fn fold_constant_branches(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    is_multi_def: impl Fn(VirtualRegisterId) -> bool,
    preserve_calls: bool,
) -> bool {
    let mut scratch = ConstBranchScratch::default();
    fold_constant_branches_with_scratch(
        function,
        environment,
        keys,
        is_multi_def,
        preserve_calls,
        &mut scratch,
    )
}

pub(crate) fn fold_constant_branches_with_scratch(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    is_multi_def: impl Fn(VirtualRegisterId) -> bool,
    preserve_calls: bool,
    scratch: &mut ConstBranchScratch,
) -> bool {
    let Some(jump_row) = environment.constraint(keys.jump) else {
        return false;
    };
    if !jump_row.operands.is_empty() {
        return false;
    }
    let copy_row = environment.constraint(keys.copy_i64).filter(|row| {
        row.operands.len() == 2
            && row.implicit_uses.is_empty()
            && row.implicit_defs.is_empty()
            && row.clobbers.is_empty()
            && row
                .operands
                .iter()
                .all(|operand| operand.tied_to.is_none() && operand.fixed_view.is_none())
    });
    let mat_row = environment.constraint(keys.materialize_i64).filter(|row| {
        row.operands.len() == 1
            && row.implicit_uses.is_empty()
            && row.implicit_defs.is_empty()
            && row.clobbers.is_empty()
            && row
                .operands
                .iter()
                .all(|operand| operand.tied_to.is_none() && operand.fixed_view.is_none())
    });

    // Early-exit when no `MaterializeI64` or foldable consumer exists.
    let mut has_materialize = false;
    let mut has_fold_consumer = false;
    for block in &function.blocks {
        if !has_fold_consumer
            && matches!(
                block.terminator,
                SelectedTerminator::ConditionalBranch { .. }
                    | SelectedTerminator::ConditionalBranchZero { .. }
                    | SelectedTerminator::ConditionalBranchU64LessThan { .. }
                    | SelectedTerminator::ConditionalBranchI64LessThan { .. }
                    | SelectedTerminator::ConditionalBranchU64GreaterOrEqual { .. }
                    | SelectedTerminator::ConditionalBranchI64GreaterOrEqual { .. }
                    | SelectedTerminator::ConditionalBranchU64LessOrEqual { .. }
                    | SelectedTerminator::ConditionalBranchU64GreaterThan { .. }
            )
        {
            has_fold_consumer = true;
        }
        for inst in &block.instructions {
            if !has_materialize
                && matches!(inst.kind, SelectedInstructionKind::MaterializeI64 { .. })
            {
                has_materialize = true;
            }
            if !has_fold_consumer
                && (matches!(inst.kind, SelectedInstructionKind::SelectI64 { .. })
                    || selected_instructions::SelectI64Condition::from_materialize_boolean(
                        inst.kind,
                    )
                    .is_some())
            {
                has_fold_consumer = true;
            }
            if has_materialize && has_fold_consumer {
                break;
            }
        }
        if has_materialize && has_fold_consumer {
            break;
        }
    }
    if !has_materialize || !has_fold_consumer {
        return false;
    }

    // Exclude any register defined at entry, pinned to a fixed view, or defined
    // on any successor edge from global single-def constant tracking.
    let non_global_const = &mut scratch.non_global_const;
    non_global_const.clear();
    for reg in &function.virtual_registers {
        if reg.origin.is_entry_defined()
            || reg.entry_fixed_view.is_some()
            || matches!(reg.origin, VirtualRegisterOrigin::BlockParameter { .. })
        {
            non_global_const.insert(reg.id.0);
        }
    }
    for block in &function.blocks {
        for succ in terminator_successors(&block.terminator) {
            successor_registers(succ, |role, register| {
                if matches!(role, EdgeRegister::Parameter | EdgeRegister::CaseParameter) {
                    non_global_const.insert(register.0);
                }
            });
        }
    }
    let is_non_global_const = |register: VirtualRegisterId| {
        is_multi_def(register) || non_global_const.contains(register.0)
    };

    let global_consts = &mut scratch.global_consts;
    global_consts.clear();
    let copy_edges = &mut scratch.copy_edges;
    copy_edges.clear();
    let mut has_global_const = false;
    for block in &function.blocks {
        for inst in &block.instructions {
            if let SelectedInstructionKind::MaterializeI64 { value } = inst.kind
                && inst.operands.len() == 1
                && !is_non_global_const(inst.operands[0].virtual_register)
                && let Some(constant) = integer_value_to_u64(value.into_integer_value())
            {
                global_consts.insert(inst.operands[0].virtual_register.0, constant);
                has_global_const = true;
            } else if matches!(inst.kind, SelectedInstructionKind::CopyI64)
                && inst.operands.len() == 2
                && !is_non_global_const(inst.operands[1].virtual_register)
            {
                copy_edges.push((
                    inst.operands[0].virtual_register,
                    inst.operands[1].virtual_register,
                ));
            }
        }
    }
    // Propagate single-def CopyI64 chains without rescanning all blocks.
    if has_global_const && !copy_edges.is_empty() {
        for _ in 0..2 {
            let mut added = false;
            for &(source, destination) in copy_edges.iter() {
                if !global_consts.contains_key(destination.0)
                    && let Some(&constant) = global_consts.get(source.0)
                {
                    global_consts.insert(destination.0, constant);
                    added = true;
                }
            }
            if !added {
                break;
            }
        }
    }

    // Fast block pre-filter: only compute flag liveness, use counts, origin
    // protection, memory-access sets, and protected blocks if at least one block
    // has a constant compare or constant branch target.
    let local_consts = &mut scratch.local_consts;
    let candidate_blocks = &mut scratch.candidate_blocks;
    candidate_blocks.clear();
    for (block_idx, block) in function.blocks.iter().enumerate() {
        local_consts.clear();
        let mut block_has_local_const = false;
        let mut block_has_const_candidate = false;
        for inst in &block.instructions {
            if let SelectedInstructionKind::MaterializeI64 { value } = inst.kind
                && inst.operands.len() == 1
            {
                let destination = inst.operands[0].virtual_register;
                if let Some(constant) = integer_value_to_u64(value.into_integer_value()) {
                    local_consts.insert(destination.0, constant);
                    block_has_local_const = true;
                } else if block_has_local_const {
                    local_consts.remove(destination.0);
                }
                continue;
            }
            if matches!(inst.kind, SelectedInstructionKind::CopyI64) && inst.operands.len() == 2 {
                let source = inst.operands[0].virtual_register;
                let destination = inst.operands[1].virtual_register;
                let source_const = if block_has_local_const {
                    local_consts.get(source.0).copied()
                } else {
                    None
                }
                .or_else(|| {
                    has_global_const
                        .then(|| global_consts.get(source.0).copied())
                        .flatten()
                });
                if let Some(constant) = source_const {
                    local_consts.insert(destination.0, constant);
                    block_has_local_const = true;
                } else if block_has_local_const {
                    local_consts.remove(destination.0);
                }
                continue;
            }
            // Subset pre-filter over the full ISA catalog for constant-compare candidates.
            match inst.kind {
                SelectedInstructionKind::CompareI64 if inst.operands.len() == 2 => {
                    let left_const = (block_has_local_const
                        && local_consts.contains_key(inst.operands[0].virtual_register.0))
                        || (has_global_const
                            && global_consts.contains_key(inst.operands[0].virtual_register.0));
                    let right_const = (block_has_local_const
                        && local_consts.contains_key(inst.operands[1].virtual_register.0))
                        || (has_global_const
                            && global_consts.contains_key(inst.operands[1].virtual_register.0));
                    if left_const && right_const {
                        block_has_const_candidate = true;
                        break;
                    }
                }
                SelectedInstructionKind::CompareI64Immediate { .. }
                | SelectedInstructionKind::CompareI64Zero
                    if inst.operands.len() == 1
                        && ((block_has_local_const
                            && local_consts.contains_key(inst.operands[0].virtual_register.0))
                            || (has_global_const
                                && global_consts
                                    .contains_key(inst.operands[0].virtual_register.0))) =>
                {
                    block_has_const_candidate = true;
                    break;
                }
                SelectedInstructionKind::MaterializeI64 { .. }
                | SelectedInstructionKind::CopyI64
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
                | selected_instructions::selected_instruction_family!(shift)
                | selected_instructions::selected_instruction_family!(extension)
                | selected_instructions::selected_instruction_family!(bitwise)
                | selected_instructions::selected_instruction_family!(division)
                | selected_instructions::selected_instruction_family!(integer_arithmetic) => {}
            }
            if block_has_local_const {
                for operand in &inst.operands {
                    if matches!(
                        operand.access,
                        RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                    ) {
                        local_consts.remove(operand.virtual_register.0);
                    }
                }
            }
        }
        if !block_has_const_candidate {
            match &block.terminator {
                SelectedTerminator::ConditionalBranch { instruction, .. }
                    if instruction.kind == SelectedInstructionKind::BranchIfNonZeroI64
                        && instruction.operands.len() == 1 =>
                {
                    let reg = instruction.operands[0].virtual_register.0;
                    block_has_const_candidate = (block_has_local_const
                        && local_consts.contains_key(reg))
                        || (has_global_const && global_consts.contains_key(reg));
                }
                SelectedTerminator::ConditionalBranchZero { instruction, .. }
                    if instruction.kind == SelectedInstructionKind::BranchIfZeroI64
                        && instruction.operands.len() == 1 =>
                {
                    let reg = instruction.operands[0].virtual_register.0;
                    block_has_const_candidate = (block_has_local_const
                        && local_consts.contains_key(reg))
                        || (has_global_const && global_consts.contains_key(reg));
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
                | SelectedTerminator::TailCall { .. } => {}
            }
        }
        if block_has_const_candidate {
            candidate_blocks.push(block_idx);
        }
    }
    if candidate_blocks.is_empty() {
        return false;
    }

    let flag_units = environment
        .constraint(keys.compare_i64)
        .map(|row| row.implicit_defs.as_slice())
        .unwrap_or(&[]);
    let flags_live_on_entry = scratch.flags.compute(&function.blocks, flag_units);
    let has_mem_accesses = !function.memory_accesses.is_empty();
    let mem_access_insts = &mut scratch.mem_access_insts;
    mem_access_insts.clear();
    if has_mem_accesses {
        for access in &function.memory_accesses {
            mem_access_insts.insert(access.instruction.0);
        }
    }

    let use_counts = &mut scratch.use_counts;
    super::collect_vreg_use_counts_into(function, use_counts);
    let protected_origin_insts = &mut scratch.protected_origin_insts;
    protected_origin_insts.clear();
    for register in &function.virtual_registers {
        if !use_counts.contains_key(register.id.0) {
            continue;
        }
        match register.origin {
            VirtualRegisterOrigin::InstructionScratch { instruction, .. }
            | VirtualRegisterOrigin::StructuralObservation { instruction, .. }
            | VirtualRegisterOrigin::ScalarAbiAddress { instruction, .. }
            | VirtualRegisterOrigin::SpillAddress { instruction, .. }
            | VirtualRegisterOrigin::AbiTransport { instruction, .. }
            | VirtualRegisterOrigin::InstructionResult { instruction, .. } => {
                protected_origin_insts.insert(instruction.0);
            }
            VirtualRegisterOrigin::ActivationOwner
            | VirtualRegisterOrigin::EntryParameter { .. }
            | VirtualRegisterOrigin::StructuralParameter { .. }
            | VirtualRegisterOrigin::BlockParameter { .. } => {}
        }
    }
    let settlements = &mut scratch.settlements;
    settlements.clear();
    for settlement in &function.boundary_settlements {
        settlements.push((settlement.block, settlement.instruction_index as usize));
    }

    let protected_blocks = &mut scratch.protected_blocks;
    protected_blocks.clear();
    if preserve_calls {
        for (block_index, block) in function.blocks.iter().enumerate() {
            let has_call = block_instructions(block).any(|inst| inst.kind.call_target().is_some());
            if has_call || block.id.0 < function.entry_block.0 {
                protected_blocks.push(block_index);
            }
        }
    }

    let mut changed = false;
    let mut any_branch_folded = false;

    for &block_idx in candidate_blocks.iter() {
        let pending_fold = {
            let block = &mut function.blocks[block_idx];
            local_consts.clear();
            let mut last_const_cmp: Option<(usize, u64, u64)> = None;
            let mut cmp_has_remaining_reader = false;

            for instruction_index in 0..block.instructions.len() {
                let lookup = |register: VirtualRegisterId, local: &StampMap<u64>| -> Option<u64> {
                    local
                        .get(register.0)
                        .copied()
                        .or_else(|| global_consts.get(register.0).copied())
                };

                let inst = &mut block.instructions[instruction_index];
                // First, if flags are currently known from a constant compare and this
                // instruction reads flags, fold SelectI64 or MaterializeBoolean* in place.
                if let Some((_, lhs, rhs)) = last_const_cmp
                    && !inst.implicit_uses.is_empty()
                {
                    // Any flag reader other than foldable SelectI64/MaterializeBoolean keeps the compare live.
                    match inst.kind {
                        SelectedInstructionKind::SelectI64 { condition }
                            if inst.operands.len() == 3
                                && inst.implicit_defs.is_empty()
                                && inst.clobbers.is_empty()
                                && inst.operands.iter().all(|operand| {
                                    operand.fixed_view.is_none() && operand.tied_to.is_none()
                                })
                                && copy_row.is_some_and(|row| {
                                    inst.operands[0].class == row.operands[0].class
                                        && inst.operands[1].class == row.operands[0].class
                                        && inst.operands[2].class == row.operands[1].class
                                }) =>
                        {
                            let row = copy_row.unwrap();
                            let chosen = if eval_select_condition(condition, lhs, rhs) {
                                inst.operands[0].virtual_register
                            } else {
                                inst.operands[1].virtual_register
                            };
                            let destination = inst.operands[2].virtual_register;
                            inst.kind = SelectedInstructionKind::CopyI64;
                            inst.constraint = keys.copy_i64;
                            inst.operands = make_operands(row, &[chosen, destination]).into();
                            inst.implicit_uses = (row.implicit_uses.as_slice()).into();
                            inst.implicit_defs = (row.implicit_defs.as_slice()).into();
                            inst.clobbers = (row.clobbers.as_slice()).into();
                            if let Some(constant) = lookup(chosen, local_consts) {
                                local_consts.insert(destination.0, constant);
                            } else {
                                local_consts.remove(destination.0);
                            }
                            changed = true;
                            continue;
                        }
                        kind @ (selected_instructions::selected_instruction_family!(
                            packed_memory
                        )
                        | selected_instructions::selected_instruction_family!(
                            packed_float
                        )
                        | selected_instructions::selected_instruction_family!(
                            packed_integer_arithmetic
                        )
                        | selected_instructions::selected_instruction_family!(
                            packed_shifts
                        )
                        | selected_instructions::selected_instruction_family!(
                            packed_width_changes
                        )
                        | selected_instructions::selected_instruction_family!(
                            packed_permutation
                        )
                        | selected_instructions::selected_instruction_family!(
                            packed_bitwise
                        )
                        | selected_instructions::selected_instruction_family!(
                            packed_register
                        )
                        | selected_instructions::selected_instruction_family!(
                            scalar_float
                        )
                        | selected_instructions::selected_instruction_family!(system)
                        | selected_instructions::selected_instruction_family!(
                            byte_sequence
                        )
                        | selected_instructions::selected_instruction_family!(
                            frame_access
                        )
                        | selected_instructions::selected_instruction_family!(memory)
                        | selected_instructions::selected_instruction_family!(branch)
                        | selected_instructions::selected_instruction_family!(
                            call_return
                        )
                        | selected_instructions::selected_instruction_family!(comparison)
                        | selected_instructions::selected_instruction_family!(bit_count)
                        | selected_instructions::selected_instruction_family!(shift)
                        | selected_instructions::selected_instruction_family!(extension)
                        | selected_instructions::selected_instruction_family!(bitwise)
                        | selected_instructions::selected_instruction_family!(division)
                        | selected_instructions::selected_instruction_family!(
                            integer_arithmetic
                        )) if selected_instructions::SelectI64Condition::from_materialize_boolean(
                            kind,
                        )
                        .is_some()
                            && inst.operands.len() == 1
                            && inst.implicit_defs.is_empty()
                            && inst.clobbers.is_empty()
                            && inst.operands[0].fixed_view.is_none()
                            && inst.operands[0].tied_to.is_none()
                            && mat_row.is_some_and(|row| {
                                inst.operands[0].class == row.operands[0].class
                            }) =>
                        {
                            let cond =
                            selected_instructions::SelectI64Condition::from_materialize_boolean(
                                kind,
                            )
                            .unwrap();
                            let row = mat_row.unwrap();
                            let value = u64::from(eval_select_condition(cond, lhs, rhs));
                            let destination = inst.operands[0].virtual_register;
                            inst.kind = SelectedInstructionKind::MaterializeI64 {
                                value: selected_instructions::SelectedInt64Immediate::unsigned(
                                    value,
                                ),
                            };
                            inst.constraint = keys.materialize_i64;
                            inst.operands = make_operands(row, &[destination]).into();
                            inst.implicit_uses = (row.implicit_uses.as_slice()).into();
                            inst.implicit_defs = (row.implicit_defs.as_slice()).into();
                            inst.clobbers = (row.clobbers.as_slice()).into();
                            local_consts.insert(destination.0, value);
                            changed = true;
                            continue;
                        }
                        SelectedInstructionKind::MaterializeI64 { .. }
                        | SelectedInstructionKind::CopyI64
                        | selected_instructions::selected_instruction_family!(packed_memory)
                        | selected_instructions::selected_instruction_family!(packed_float)
                        | selected_instructions::selected_instruction_family!(
                            packed_integer_arithmetic
                        )
                        | selected_instructions::selected_instruction_family!(packed_shifts)
                        | selected_instructions::selected_instruction_family!(
                            packed_width_changes
                        )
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
                        | selected_instructions::selected_instruction_family!(integer_arithmetic) =>
                        {
                            cmp_has_remaining_reader = true;
                        }
                    }
                }

                // Track constant comparisons and flag clobbers.
                // Any non-compare instruction invalidates last_const_cmp if it writes flags or clobbers units.
                match inst.kind {
                    SelectedInstructionKind::CompareI64 if inst.operands.len() == 2 => {
                        let left = lookup(inst.operands[0].virtual_register, local_consts);
                        let right = lookup(inst.operands[1].virtual_register, local_consts);
                        if let (Some(left_value), Some(right_value)) = (left, right) {
                            last_const_cmp = Some((instruction_index, left_value, right_value));
                            cmp_has_remaining_reader = false;
                        } else {
                            last_const_cmp = None;
                        }
                    }
                    SelectedInstructionKind::CompareI64Immediate { immediate }
                        if inst.operands.len() == 1 =>
                    {
                        let left = lookup(inst.operands[0].virtual_register, local_consts);
                        let right = integer_value_to_u64(immediate.into_integer_value());
                        if let (Some(left_value), Some(right_value)) = (left, right) {
                            last_const_cmp = Some((instruction_index, left_value, right_value));
                            cmp_has_remaining_reader = false;
                        } else {
                            last_const_cmp = None;
                        }
                    }
                    SelectedInstructionKind::CompareI64Zero if inst.operands.len() == 1 => {
                        if let Some(left_value) =
                            lookup(inst.operands[0].virtual_register, local_consts)
                        {
                            last_const_cmp = Some((instruction_index, left_value, 0));
                            cmp_has_remaining_reader = false;
                        } else {
                            last_const_cmp = None;
                        }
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
                        if !inst.implicit_defs.is_empty() || !inst.clobbers.is_empty() {
                            last_const_cmp = None;
                        }
                    }
                }

                // Track local constant definitions / invalidations.
                // Non-constant-producing instructions conservatively invalidate all defined operands in local_consts.
                match inst.kind {
                    SelectedInstructionKind::MaterializeI64 { value }
                        if inst.operands.len() == 1 =>
                    {
                        let destination = inst.operands[0].virtual_register;
                        if let Some(constant) = integer_value_to_u64(value.into_integer_value()) {
                            local_consts.insert(destination.0, constant);
                        } else {
                            local_consts.remove(destination.0);
                        }
                    }
                    SelectedInstructionKind::CopyI64 if inst.operands.len() == 2 => {
                        let source = inst.operands[0].virtual_register;
                        let destination = inst.operands[1].virtual_register;
                        if let Some(constant) = lookup(source, local_consts) {
                            local_consts.insert(destination.0, constant);
                        } else {
                            local_consts.remove(destination.0);
                        }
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
                        for operand in &inst.operands {
                            if matches!(
                                operand.access,
                                RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                            ) {
                                local_consts.remove(operand.virtual_register.0);
                            }
                        }
                    }
                }
            }

            // Check if the block terminator is a conditional branch whose decision is known.
            let decision: Option<(bool, Option<usize>)> = match &block.terminator {
                SelectedTerminator::ConditionalBranch { instruction, .. }
                    if instruction.kind == SelectedInstructionKind::BranchIfNonZeroI64
                        && instruction.operands.len() == 1 =>
                {
                    let register = instruction.operands[0].virtual_register;
                    local_consts
                        .get(register.0)
                        .copied()
                        .or_else(|| global_consts.get(register.0).copied())
                        .map(|constant| (constant != 0, None))
                }
                SelectedTerminator::ConditionalBranchZero { instruction, .. }
                    if instruction.kind == SelectedInstructionKind::BranchIfZeroI64
                        && instruction.operands.len() == 1 =>
                {
                    let register = instruction.operands[0].virtual_register;
                    local_consts
                        .get(register.0)
                        .copied()
                        .or_else(|| global_consts.get(register.0).copied())
                        .map(|constant| (constant == 0, None))
                }
                SelectedTerminator::ConditionalBranch { instruction, .. }
                    if instruction.operands.is_empty() =>
                {
                    last_const_cmp.map(|(cmp_index, left, right)| (left != right, Some(cmp_index)))
                }
                SelectedTerminator::ConditionalBranchZero { instruction, .. }
                    if instruction.operands.is_empty() =>
                {
                    last_const_cmp.map(|(cmp_index, left, right)| (left == right, Some(cmp_index)))
                }
                SelectedTerminator::ConditionalBranchU64LessThan { instruction, .. }
                    if instruction.operands.is_empty() =>
                {
                    last_const_cmp.map(|(cmp_index, left, right)| (left < right, Some(cmp_index)))
                }
                SelectedTerminator::ConditionalBranchI64LessThan { instruction, .. }
                    if instruction.operands.is_empty() =>
                {
                    last_const_cmp.map(|(cmp_index, left, right)| {
                        ((left as i64) < (right as i64), Some(cmp_index))
                    })
                }
                SelectedTerminator::ConditionalBranchU64GreaterOrEqual { instruction, .. }
                    if instruction.operands.is_empty() =>
                {
                    last_const_cmp.map(|(cmp_index, left, right)| (left >= right, Some(cmp_index)))
                }
                SelectedTerminator::ConditionalBranchI64GreaterOrEqual { instruction, .. }
                    if instruction.operands.is_empty() =>
                {
                    last_const_cmp.map(|(cmp_index, left, right)| {
                        ((left as i64) >= (right as i64), Some(cmp_index))
                    })
                }
                SelectedTerminator::ConditionalBranchU64LessOrEqual { instruction, .. }
                    if instruction.operands.is_empty() =>
                {
                    last_const_cmp.map(|(cmp_index, left, right)| (left <= right, Some(cmp_index)))
                }
                SelectedTerminator::ConditionalBranchU64GreaterThan { instruction, .. }
                    if instruction.operands.is_empty() =>
                {
                    last_const_cmp.map(|(cmp_index, left, right)| (left > right, Some(cmp_index)))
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
                | SelectedTerminator::TailCall { .. } => None,
            };

            decision.and_then(|(take_first, cmp_idx_opt)| {
                let target_info = match &block.terminator {
                    SelectedTerminator::ConditionalBranch {
                        instruction,
                        when_nonzero,
                        when_zero,
                    } => Some((
                        instruction,
                        if take_first { when_nonzero } else { when_zero },
                        if take_first { when_zero } else { when_nonzero },
                    )),
                    SelectedTerminator::ConditionalBranchZero {
                        instruction,
                        when_zero,
                        when_nonzero,
                    } => Some((
                        instruction,
                        if take_first { when_zero } else { when_nonzero },
                        if take_first { when_nonzero } else { when_zero },
                    )),
                    SelectedTerminator::ConditionalBranchU64LessThan {
                        instruction,
                        when_less,
                        when_not_less,
                    }
                    | SelectedTerminator::ConditionalBranchI64LessThan {
                        instruction,
                        when_less,
                        when_not_less,
                    } => Some((
                        instruction,
                        if take_first { when_less } else { when_not_less },
                        if take_first { when_not_less } else { when_less },
                    )),
                    SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
                        instruction,
                        when_not_less,
                        when_less,
                    }
                    | SelectedTerminator::ConditionalBranchI64GreaterOrEqual {
                        instruction,
                        when_not_less,
                        when_less,
                    } => Some((
                        instruction,
                        if take_first { when_not_less } else { when_less },
                        if take_first { when_less } else { when_not_less },
                    )),
                    SelectedTerminator::ConditionalBranchU64LessOrEqual {
                        instruction,
                        when_less_or_equal,
                        when_greater,
                    } => Some((
                        instruction,
                        if take_first {
                            when_less_or_equal
                        } else {
                            when_greater
                        },
                        if take_first {
                            when_greater
                        } else {
                            when_less_or_equal
                        },
                    )),
                    SelectedTerminator::ConditionalBranchU64GreaterThan {
                        instruction,
                        when_greater,
                        when_less_or_equal,
                    } => Some((
                        instruction,
                        if take_first {
                            when_greater
                        } else {
                            when_less_or_equal
                        },
                        if take_first {
                            when_less_or_equal
                        } else {
                            when_greater
                        },
                    )),
                    SelectedTerminator::EliminateEmpty { .. }
                    | SelectedTerminator::InvokeNoNormal { .. }
                    | SelectedTerminator::OperationInvokeNoNormal { .. }
                    | SelectedTerminator::OperationTrap { .. }
                    | SelectedTerminator::Crash { .. }
                    | SelectedTerminator::PrivilegeExit { .. }
                    | SelectedTerminator::HostedExitProcess { .. }
                    | SelectedTerminator::Jump { .. }
                    | SelectedTerminator::Return { .. }
                    | SelectedTerminator::TailCall { .. } => None,
                };
                target_info.and_then(|(term_inst, live_succ, dead_succ)| {
                    if live_succ.structural_case.is_some()
                        || dead_succ.structural_case.is_some()
                        || matches!(
                            live_succ.role,
                            SelectedSuccessorRole::CaseDispatchContinuation
                        )
                        || matches!(
                            dead_succ.role,
                            SelectedSuccessorRole::CaseDispatchContinuation
                        )
                    {
                        return None;
                    }
                    let jump_inst = SelectedInstruction {
                        id: term_inst.id,
                        kind: SelectedInstructionKind::Jump,
                        constraint: keys.jump,
                        operands: Default::default(),
                        implicit_uses: (jump_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (jump_row.implicit_defs.as_slice()).into(),
                        clobbers: (jump_row.clobbers.as_slice()).into(),
                        provenance: term_inst.provenance.clone(),
                    };
                    let live_succ_owned = live_succ.clone();
                    let live_succ_reads_flags = flag_units.is_empty()
                        || matches!(
                            flags_live_on_entry.get(live_succ_owned.block.0 as usize),
                            None | Some(true)
                        );
                    let removable_cmp = cmp_idx_opt.filter(|&cmp_idx| {
                        let cmp_inst = &block.instructions[cmp_idx];
                        let work_barrier_between = !cmp_inst.provenance.work_slice().is_empty()
                            && block.instructions[cmp_idx + 1..].iter().any(|mid| {
                                mid.kind.effect().may_trap
                                    || mid.kind.is_call_or_barrier()
                                    || mid.provenance.has_any_obligations()
                            });
                        !cmp_has_remaining_reader
                            && !live_succ_reads_flags
                            && !work_barrier_between
                            && !protected_origin_insts.contains(cmp_inst.id.0)
                            && (!has_mem_accesses || !mem_access_insts.contains(cmp_inst.id.0))
                            && cmp_inst.operands.iter().all(|operand| {
                                operand.fixed_view.is_none() && operand.tied_to.is_none()
                            })
                            && cmp_inst.provenance.edges_slice().is_empty()
                            && !cmp_inst.provenance.has_any_obligations()
                            && cmp_inst.provenance.work_settles_only_claimed_sites()
                            && jump_inst.provenance.work_settles_only_claimed_sites()
                            && (!matches!(
                                live_succ_owned.role,
                                SelectedSuccessorRole::OperationContinuation { .. }
                            ) || cmp_inst.provenance.work_slice().is_empty())
                            && settlements.iter().all(|&(blk, settlement_index)| {
                                blk != block.id || settlement_index < cmp_idx
                            })
                    });
                    Some((jump_inst, live_succ_owned, removable_cmp))
                })
            })
        };

        let Some((mut jump_inst, live_succ_owned, removable_cmp)) = pending_fold else {
            continue;
        };
        if preserve_calls
            && !protected_blocks.is_empty()
            && !all_protected_reachable_after_fold(
                &function.blocks,
                function.entry_block,
                block_idx,
                live_succ_owned.block,
                protected_blocks,
            )
        {
            continue;
        }
        let block = &mut function.blocks[block_idx];
        if let Some(cmp_idx) = removable_cmp {
            let removed_cmp = block.instructions.remove(cmp_idx);
            merge_provenance_into(&mut jump_inst.provenance, removed_cmp.provenance);
        }
        block.terminator = SelectedTerminator::Jump {
            instruction: jump_inst,
            successor: live_succ_owned,
        };
        changed = true;
        any_branch_folded = true;
    }

    if any_branch_folded {
        // Prune blocks now unreachable from `entry_block`.
        let blocks_sorted = function.blocks.iter().is_sorted_by_key(|block| block.id);
        let mut by_id: StampMap<usize> = StampMap::new();
        if !blocks_sorted {
            for (block_index, block) in function.blocks.iter().enumerate() {
                by_id.insert(block.id.0, block_index);
            }
        }
        let mut reachable = vec![false; function.blocks.len()];
        if let Some(entry_idx) = lookup_block_pos(
            &function.blocks,
            blocks_sorted,
            &by_id,
            function.entry_block,
        ) {
            let mut stack = vec![entry_idx];
            reachable[entry_idx] = true;
            // Also preserve any block named by boundary_settlements (and its successors).
            for settlement in &function.boundary_settlements {
                if let Some(block_index) =
                    lookup_block_pos(&function.blocks, blocks_sorted, &by_id, settlement.block)
                    && !reachable[block_index]
                {
                    reachable[block_index] = true;
                    stack.push(block_index);
                }
            }
            while let Some(block_index) = stack.pop() {
                for succ in terminator_successors(&function.blocks[block_index].terminator) {
                    if let Some(next) =
                        lookup_block_pos(&function.blocks, blocks_sorted, &by_id, succ.block)
                        && !reachable[next]
                    {
                        reachable[next] = true;
                        stack.push(next);
                    }
                }
            }
            if reachable.iter().any(|&is_reachable| !is_reachable) {
                let mut dead_blocks: StampSet = StampSet::new();
                let mut dead_insts: StampSet = StampSet::new();
                let mut live_vregs: StampSet = StampSet::new();
                let mut live_outgoing_slots: Vec<selected_instructions::OutgoingArgumentSlotId> =
                    Vec::new();
                let mut dead_outgoing_slots: Vec<selected_instructions::OutgoingArgumentSlotId> =
                    Vec::new();
                let mut live_non_tail_call_insts: StampSet = StampSet::new();
                let mut has_live_non_tail_call = false;
                for (block_index, block) in function.blocks.iter().enumerate() {
                    if reachable[block_index] {
                        for inst in block_instructions(block) {
                            for operand in &inst.operands {
                                live_vregs.insert(operand.virtual_register.0);
                            }
                            if let Some(access) = inst.kind.frame_slot_access()
                                && let selected_instructions::FrameStorageSlotId::Outgoing(slot) =
                                    access.slot
                                && !live_outgoing_slots.contains(&slot)
                            {
                                live_outgoing_slots.push(slot);
                            }
                            if matches!(
                                inst.kind,
                                SelectedInstructionKind::CallScalar { .. }
                                    | SelectedInstructionKind::CallUnit { .. }
                                    | SelectedInstructionKind::CallAggregate { .. }
                                    | SelectedInstructionKind::InvokeNoNormal { .. }
                                    | SelectedInstructionKind::NormalizedForeignCall { .. }
                            ) {
                                live_non_tail_call_insts.insert(inst.id.0);
                                has_live_non_tail_call = true;
                            }
                        }
                        for succ in terminator_successors(&block.terminator) {
                            successor_registers(succ, |_, register| {
                                live_vregs.insert(register.0);
                            });
                        }
                    } else {
                        dead_blocks.insert(block.id.0);
                        for inst in block_instructions(block) {
                            dead_insts.insert(inst.id.0);
                            if let Some(access) = inst.kind.frame_slot_access()
                                && let selected_instructions::FrameStorageSlotId::Outgoing(slot) =
                                    access.slot
                                && !dead_outgoing_slots.contains(&slot)
                            {
                                dead_outgoing_slots.push(slot);
                            }
                        }
                    }
                }
                for reg in &function.virtual_registers {
                    if let VirtualRegisterOrigin::SpillAddress {
                        instruction,
                        register,
                    } = reg.origin
                        && !dead_insts.contains(instruction.0)
                    {
                        live_vregs.insert(register.0);
                    }
                }
                for slot in &function.local_storage_slots {
                    if let LocalStorageSlotId::Spill { register } = slot.id {
                        live_vregs.insert(register.0);
                    }
                }
                for access in &function.memory_accesses {
                    if !dead_insts.contains(access.instruction.0)
                        && let Some(register) =
                            super::strength_reduce::spill_register_of_memory_access(access.role)
                    {
                        live_vregs.insert(register.0);
                    }
                }
                let origin_escaped = function.virtual_registers.iter().any(|reg| {
                    live_vregs.contains(reg.id.0)
                        && match reg.origin {
                            VirtualRegisterOrigin::BlockParameter { block, .. } => {
                                dead_blocks.contains(block.0)
                            }
                            VirtualRegisterOrigin::InstructionScratch { instruction, .. }
                            | VirtualRegisterOrigin::StructuralObservation {
                                instruction, ..
                            }
                            | VirtualRegisterOrigin::ScalarAbiAddress { instruction, .. }
                            | VirtualRegisterOrigin::SpillAddress { instruction, .. }
                            | VirtualRegisterOrigin::AbiTransport { instruction, .. }
                            | VirtualRegisterOrigin::InstructionResult { instruction, .. } => {
                                dead_insts.contains(instruction.0)
                            }
                            VirtualRegisterOrigin::ActivationOwner
                            | VirtualRegisterOrigin::EntryParameter { .. }
                            | VirtualRegisterOrigin::StructuralParameter { .. } => false,
                        }
                });
                let drops_protected = preserve_calls
                    && protected_blocks
                        .iter()
                        .any(|&block_index| !reachable[block_index]);
                // Frame layout rejects outgoing argument slots when no non-tail call survives.
                let outgoing_escaped = !live_outgoing_slots.is_empty() && !has_live_non_tail_call;
                if !origin_escaped && !drops_protected && !outgoing_escaped {
                    let calls_before = function.calls.len();
                    let foreign_before = function.normalized_foreign_calls.len();
                    function
                        .blocks
                        .retain_indexed(|block_index, _| reachable[block_index]);
                    function
                        .calls
                        .retain(|call| !dead_insts.contains(call.instruction.0));
                    function
                        .normalized_foreign_calls
                        .retain(|foreign_call| !dead_insts.contains(foreign_call.instruction.0));
                    function
                        .memory_accesses
                        .retain(|access| !dead_insts.contains(access.instruction.0));
                    if (function.calls.len() != calls_before
                        || function.normalized_foreign_calls.len() != foreign_before)
                        && !function.outgoing_arguments.is_empty()
                    {
                        for access in &function.memory_accesses {
                            if let SelectedMemoryAccessRole::WriteOutgoing { slot }
                            | SelectedMemoryAccessRole::AddressOutgoing { slot } = access.role
                                && !live_outgoing_slots.contains(&slot)
                            {
                                live_outgoing_slots.push(slot);
                            }
                        }
                        let mut live_non_tail_sites: Vec<semantic_vocabulary::InvocationSite> =
                            Vec::new();
                        for call in &function.calls {
                            if !live_non_tail_call_insts.contains(call.instruction.0) {
                                continue;
                            }
                            let site = match call.owner {
                                target_vocabulary::CallSiteOwner::Operation(operation)
                                | target_vocabulary::CallSiteOwner::Installation {
                                    operation,
                                    ..
                                } => semantic_vocabulary::InvocationSite::Operation(operation),
                                target_vocabulary::CallSiteOwner::InvokeNoNormal(edge) => {
                                    semantic_vocabulary::InvocationSite::InvokeNoNormal(edge)
                                }
                                target_vocabulary::CallSiteOwner::ExternalCompletion(edge) => {
                                    semantic_vocabulary::InvocationSite::ExternalCompletion(edge)
                                }
                                target_vocabulary::CallSiteOwner::CleanupAction {
                                    edge,
                                    action_ordinal,
                                } => semantic_vocabulary::InvocationSite::Cleanup {
                                    edge,
                                    action_ordinal,
                                },
                            };
                            if !live_non_tail_sites.contains(&site) {
                                live_non_tail_sites.push(site);
                            }
                        }
                        for foreign in &function.normalized_foreign_calls {
                            if !live_non_tail_sites.contains(&foreign.invocation_site) {
                                live_non_tail_sites.push(foreign.invocation_site);
                            }
                        }
                        function.outgoing_arguments.retain(|slot| {
                            live_outgoing_slots.contains(&slot.id)
                                || (!dead_outgoing_slots.contains(&slot.id)
                                    && live_non_tail_sites.contains(&slot.id.invocation_site))
                        });
                    }
                    function.virtual_registers.retain(|reg| match reg.origin {
                        VirtualRegisterOrigin::BlockParameter { block, .. } => {
                            !dead_blocks.contains(block.0)
                        }
                        VirtualRegisterOrigin::InstructionScratch { instruction, .. }
                        | VirtualRegisterOrigin::StructuralObservation { instruction, .. }
                        | VirtualRegisterOrigin::ScalarAbiAddress { instruction, .. }
                        | VirtualRegisterOrigin::SpillAddress { instruction, .. }
                        | VirtualRegisterOrigin::AbiTransport { instruction, .. }
                        | VirtualRegisterOrigin::InstructionResult { instruction, .. } => {
                            !dead_insts.contains(instruction.0)
                        }
                        VirtualRegisterOrigin::ActivationOwner
                        | VirtualRegisterOrigin::EntryParameter { .. }
                        | VirtualRegisterOrigin::StructuralParameter { .. } => true,
                    });
                }
            }
        }
    }

    changed
}
