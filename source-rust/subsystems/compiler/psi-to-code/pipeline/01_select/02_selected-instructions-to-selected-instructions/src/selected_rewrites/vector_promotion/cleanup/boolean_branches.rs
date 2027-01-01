// Boolean materialization and conditional-branch fusion.

use super::*;

fn is_materialize_boolean(kind: &SelectedInstructionKind) -> bool {
    matches!(
        kind,
        SelectedInstructionKind::MaterializeBooleanEqual
            | SelectedInstructionKind::MaterializeBooleanNotEqual
            | SelectedInstructionKind::MaterializeBooleanU64LessThan
            | SelectedInstructionKind::MaterializeBooleanI64LessThan
            | SelectedInstructionKind::MaterializeBooleanU64LessOrEqual
            | SelectedInstructionKind::MaterializeBooleanI64LessOrEqual
    )
}

fn is_scalar_compare(kind: &SelectedInstructionKind) -> bool {
    matches!(
        kind,
        SelectedInstructionKind::CompareI64
            | SelectedInstructionKind::CompareI64Zero
            | SelectedInstructionKind::CompareI64Immediate { .. }
    )
}

/// Collected alongside definition counts before the first promotion or during
/// the early scalar RPO statewalk.
#[derive(Default)]
pub(in crate::selected_rewrites::vector_promotion) struct BooleanBranchFacts {
    candidate: bool,
    conditional: bool,
    pending_compare: bool,
}

impl BooleanBranchFacts {
    #[cfg(test)]
    #[inline]
    pub(in crate::selected_rewrites::vector_promotion) fn is_candidate(&self) -> bool {
        self.candidate
    }

    #[inline]
    pub(in crate::selected_rewrites::vector_promotion) fn observe_inst(
        &mut self,
        instruction: &SelectedInstruction,
        flag_units: &[register_model::RegisterUnitId],
    ) {
        if self.candidate {
            return;
        }
        if is_materialize_boolean(&instruction.kind) {
            self.candidate = true;
            return;
        }
        if self.pending_compare {
            let reads_flags = instruction
                .implicit_uses
                .iter()
                .any(|unit| flag_units.contains(unit));
            if reads_flags {
                self.pending_compare = false;
            } else {
                let writes_flags = instruction
                    .implicit_defs
                    .iter()
                    .any(|unit| flag_units.contains(unit))
                    || instruction
                        .clobbers
                        .iter()
                        .any(|unit| flag_units.contains(unit));
                if writes_flags || is_scalar_compare(&instruction.kind) {
                    self.candidate = true;
                    return;
                }
            }
        }
        if !flag_units.is_empty() && is_scalar_compare(&instruction.kind) {
            self.pending_compare = true;
        }
    }

    #[inline]
    pub(in crate::selected_rewrites::vector_promotion) fn observe_terminator(
        &mut self,
        block: &SelectedBlock,
        instruction: &SelectedInstruction,
        flag_units: &[register_model::RegisterUnitId],
    ) {
        if matches!(
            block.terminator,
            SelectedTerminator::ConditionalBranch { .. }
                | SelectedTerminator::ConditionalBranchZero { .. }
        ) {
            self.conditional = true;
        }
        if self.pending_compare {
            self.pending_compare = false;
            if !self.candidate {
                let reads_flags = instruction
                    .implicit_uses
                    .iter()
                    .any(|unit| flag_units.contains(unit));
                if !reads_flags {
                    self.candidate = true;
                }
            }
        }
    }

    #[inline]
    pub(in crate::selected_rewrites::vector_promotion) fn observe(
        &mut self,
        block: &SelectedBlock,
        index: usize,
        instruction: &SelectedInstruction,
        flag_units: &[register_model::RegisterUnitId],
    ) {
        if index == block.instructions.len() {
            self.observe_terminator(block, instruction, flag_units);
        } else {
            self.observe_inst(instruction, flag_units);
        }
    }
}

#[derive(Default)]
pub(in crate::selected_rewrites::vector_promotion) struct BooleanBranchScratch {
    flags: crate::selected_rewrites::vector_promotion::strength_reduce::FlagLivenessScratch,
    mem_access_insts: StampSet,
    settled_blocks: StampSet,
    remove_indices: Vec<usize>,
    use_counts: StampMap<usize>,
    origins: selected_instructions::compaction::OriginInstructionIndex,
    fallthrough_pred_counts: StampMap<usize>,
    fallthrough_next: StampMap<SelectedBlockId>,
}

/// Eliminate dead `MaterializeBoolean*` / `CompareI64*` pairs (such as fallthrough
/// `cmp x, #0; cset dead, eq`) and fuse `Compare + MaterializeBoolean + CompareZero +
/// ConditionalBranch` directly into `Compare + ConditionalBranch*`.
#[cfg(test)]
pub(in crate::selected_rewrites::vector_promotion) fn fold_boolean_branches(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    is_multi_def: impl Fn(VirtualRegisterId) -> bool,
) -> bool {
    let mut scratch = BooleanBranchScratch::default();
    fold_boolean_branches_with_scratch(function, environment, is_multi_def, &mut scratch, None)
}

pub(in crate::selected_rewrites::vector_promotion) fn fold_boolean_branches_with_scratch(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    is_multi_def: impl Fn(VirtualRegisterId) -> bool,
    scratch: &mut BooleanBranchScratch,
    initial: Option<BooleanBranchFacts>,
) -> bool {
    let keys = environment.selected_keys();
    let flag_units = environment
        .constraint(keys.compare_i64)
        .map(|row| row.implicit_defs.as_slice())
        .unwrap_or(&[]);
    let facts = initial.unwrap_or_else(|| {
        let mut facts = BooleanBranchFacts::default();
        for block in &function.blocks {
            for instruction in &block.instructions {
                facts.observe_inst(instruction, flag_units);
            }
            facts.observe_terminator(block, terminator_instruction(&block.terminator), flag_units);
        }
        facts
    });
    if !facts.candidate {
        return false;
    }
    let has_cond_branch = facts.conditional;

    let settled_blocks = &mut scratch.settled_blocks;
    let has_settlements = collect_settled_blocks_into(function, settled_blocks);
    let has_mem_accesses = !function.memory_accesses.is_empty();
    let mem_access_insts = &mut scratch.mem_access_insts;
    mem_access_insts.clear();
    if has_mem_accesses {
        for access in &function.memory_accesses {
            mem_access_insts.insert(access.instruction.0);
        }
    }
    let has_unpinned_operands = |inst: &SelectedInstruction| {
        inst.operands.iter().all(|operand| {
            operand.fixed_view.is_none() && operand.tied_to.is_none() && !operand.early_clobber
        })
    };
    let mut flags_live_on_entry = scratch.flags.compute(&function.blocks, flag_units);

    let mut changed = false;

    // Pass 1: Remove dead `MaterializeBoolean*` and dead `CompareI64*` (moving their
    // provenance onto the block terminator so work/operation accounting is preserved).
    let use_counts = &mut scratch.use_counts;
    let origin_index = &mut scratch.origins;
    collect_vreg_uses(function, use_counts, Some(origin_index));
    let remove_indices = &mut scratch.remove_indices;
    remove_indices.clear();

    for block in &mut function.blocks {
        if has_settlements && settled_blocks.contains(block.id.0) {
            continue;
        }
        let can_transfer_to_term = !matches!(
            block.terminator,
            SelectedTerminator::OperationInvokeNoNormal { .. }
                | SelectedTerminator::OperationTrap { .. }
        ) && !terminator_successors(&block.terminator).iter().any(
            |successor| {
                matches!(
                    successor.role,
                    SelectedSuccessorRole::OperationContinuation { .. }
                )
            },
        );
        let term_inst = terminator_instruction(&block.terminator);
        let term_work_claim_ok = term_inst.provenance.work_settles_only_claimed_sites();
        let mut work_barrier_after = term_inst.provenance.has_any_obligations()
            || term_inst.kind.is_call_or_barrier()
            || term_inst.kind.effect().may_trap;
        let term_reads_flags = term_inst
            .implicit_uses
            .iter()
            .any(|register_unit| flag_units.contains(register_unit));
        let term_writes_flags = term_inst
            .implicit_defs
            .iter()
            .any(|register_unit| flag_units.contains(register_unit))
            || term_inst
                .clobbers
                .iter()
                .any(|register_unit| flag_units.contains(register_unit));
        let mut nzcv_live = flag_units.is_empty()
            || term_reads_flags
            || (!term_writes_flags
                && !flags_dead_into_successors(&block.terminator, flags_live_on_entry));
        remove_indices.clear();
        for idx in (0..block.instructions.len()).rev() {
            let inst = &block.instructions[idx];
            let not_mem = !has_mem_accesses || !mem_access_insts.contains(inst.id.0);
            let work_movable = inst.provenance.work_slice().is_empty()
                || (can_transfer_to_term && term_work_claim_ok && !work_barrier_after);
            if is_materialize_boolean(&inst.kind) && inst.operands.len() == 1 {
                let destination_register = inst.operands[0].virtual_register;
                if use_counts.get(destination_register.0).copied().unwrap_or(0) == 0
                    && !is_multi_def(destination_register)
                    && !origin_index.has_other(inst.id, destination_register)
                    && not_mem
                    && has_unpinned_operands(inst)
                    && inst.implicit_defs.is_empty()
                    && inst.provenance.edges_slice().is_empty()
                    && !inst.provenance.has_any_obligations()
                    && inst.provenance.work_settles_only_claimed_sites()
                    && work_movable
                {
                    remove_indices.push(idx);
                    continue;
                }
                nzcv_live = true;
            } else if is_scalar_compare(&inst.kind) {
                if !nzcv_live
                    && !origin_index.has_any(inst.id)
                    && not_mem
                    && has_unpinned_operands(inst)
                    && inst
                        .implicit_defs
                        .iter()
                        .all(|register_unit| flag_units.contains(register_unit))
                    && inst.provenance.edges_slice().is_empty()
                    && !inst.provenance.has_any_obligations()
                    && inst.provenance.work_settles_only_claimed_sites()
                    && work_movable
                {
                    remove_indices.push(idx);
                    continue;
                }
                nzcv_live = false;
            } else if inst
                .implicit_uses
                .iter()
                .any(|register_unit| flag_units.contains(register_unit))
            {
                nzcv_live = true;
            } else if inst
                .implicit_defs
                .iter()
                .any(|register_unit| flag_units.contains(register_unit))
                || inst
                    .clobbers
                    .iter()
                    .any(|register_unit| flag_units.contains(register_unit))
            {
                nzcv_live = false;
            }
            if inst.kind.is_call_or_barrier()
                || inst.kind.effect().may_trap
                || inst.provenance.has_any_obligations()
            {
                work_barrier_after = true;
            }
        }
        if !remove_indices.is_empty() {
            let mut removed_provs = Vec::with_capacity(remove_indices.len());
            for idx in remove_indices.drain(..) {
                let inst = block.instructions.remove(idx);
                removed_provs.push(inst.provenance);
            }
            let tp = term_prov_mut(&mut block.terminator);
            merge_transfers(tp, removed_provs.into_iter().rev());
            changed = true;
        }
    }

    if !has_cond_branch {
        return changed;
    }

    // Pass 2: Fuse `[Compare, MaterializeBoolean, (CompareZero, MaterializeBooleanEqual)*,
    // CompareZero|CompareImmediate(1)] + ConditionalBranch` directly into
    // `[Compare] + ConditionalBranch*`.
    if changed {
        collect_vreg_use_counts_into(function, use_counts);
        flags_live_on_entry = scratch.flags.compute(&function.blocks, flag_units);
    }
    let fallthrough_pred_counts = &mut scratch.fallthrough_pred_counts;
    let fallthrough_next = &mut scratch.fallthrough_next;
    fallthrough_pred_counts.clear();
    fallthrough_next.clear();
    let mut fallthrough_next_count = 0usize;
    for block in &function.blocks {
        let fallthrough = match &block.terminator {
            SelectedTerminator::ConditionalBranch { when_zero, .. }
            | SelectedTerminator::ConditionalBranchZero {
                when_nonzero: when_zero,
                ..
            }
            | SelectedTerminator::ConditionalBranchU64LessThan {
                when_not_less: when_zero,
                ..
            }
            | SelectedTerminator::ConditionalBranchI64LessThan {
                when_not_less: when_zero,
                ..
            }
            | SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
                when_less: when_zero,
                ..
            }
            | SelectedTerminator::ConditionalBranchI64GreaterOrEqual {
                when_less: when_zero,
                ..
            }
            | SelectedTerminator::ConditionalBranchU64LessOrEqual {
                when_greater: when_zero,
                ..
            }
            | SelectedTerminator::ConditionalBranchU64GreaterThan {
                when_less_or_equal: when_zero,
                ..
            } => Some(when_zero.block),
            SelectedTerminator::Jump { .. }
            | SelectedTerminator::EliminateEmpty { .. }
            | SelectedTerminator::InvokeNoNormal { .. }
            | SelectedTerminator::OperationInvokeNoNormal { .. }
            | SelectedTerminator::OperationTrap { .. }
            | SelectedTerminator::Crash { .. }
            | SelectedTerminator::PrivilegeExit { .. }
            | SelectedTerminator::HostedExitProcess { .. }
            | SelectedTerminator::Return { .. }
            | SelectedTerminator::TailCall { .. } => None,
        };
        if let Some(target) = fallthrough {
            *fallthrough_pred_counts.get_or_insert_with(target.0, || 0) += 1;
            if !fallthrough_next.contains_key(block.id.0) {
                fallthrough_next_count += 1;
            }
            fallthrough_next.insert(block.id.0, target);
        }
    }
    let entry_block = function.entry_block;

    #[derive(Clone, Copy)]
    enum BooleanBranchFoldPlan {
        KeepEqual {
            want_branch_zero: bool,
        },
        LessThan {
            signed: bool,
            swap_cmp_operands: bool,
            bump_imm: Option<u64>,
            invert_branch: bool,
        },
    }

    let can_invert_fallthrough = |block_id: SelectedBlockId,
                                  old_taken: SelectedBlockId,
                                  old_fallthrough: SelectedBlockId,
                                  fallthrough_pred_counts: &StampMap<usize>,
                                  fallthrough_next: &StampMap<SelectedBlockId>,
                                  fallthrough_next_count: usize|
     -> bool {
        if old_taken == entry_block
            || old_taken == block_id
            || old_taken == old_fallthrough
            || fallthrough_pred_counts
                .get(old_taken.0)
                .copied()
                .unwrap_or(0)
                != 0
        {
            return false;
        }
        let mut cursor = Some(old_taken);
        for _ in 0..=fallthrough_next_count {
            let Some(next) = cursor else {
                return true;
            };
            if next == block_id {
                return false;
            }
            cursor = fallthrough_next.get(next.0).copied();
        }
        false
    };

    let cond_branch_row = environment
        .constraint(keys.conditional_branch)
        .filter(|row| row.operands.is_empty());

    for block in &mut function.blocks {
        if (has_settlements && settled_blocks.contains(block.id.0))
            || flag_units.is_empty()
            || !flags_dead_into_successors(&block.terminator, flags_live_on_entry)
        {
            continue;
        }
        const MAX_NON_ADJACENT_SCAN: usize = 16;
        let reads_flags = |inst: &SelectedInstruction| {
            inst.implicit_uses
                .iter()
                .any(|register_unit| flag_units.contains(register_unit))
        };
        let writes_flags = |inst: &SelectedInstruction| {
            inst.implicit_defs
                .iter()
                .any(|register_unit| flag_units.contains(register_unit))
                || inst
                    .clobbers
                    .iter()
                    .any(|register_unit| flag_units.contains(register_unit))
        };
        let preserves_flags = |inst: &SelectedInstruction| {
            !reads_flags(inst)
                && !writes_flags(inst)
                && !is_scalar_compare(&inst.kind)
                && !is_materialize_boolean(&inst.kind)
        };
        let blocks_work_motion = |inst: &SelectedInstruction| {
            inst.kind.is_call_or_barrier()
                || inst.kind.effect().may_trap
                || inst.provenance.has_any_obligations()
        };

        while matches!(
            block.terminator,
            SelectedTerminator::ConditionalBranch { .. }
                | SelectedTerminator::ConditionalBranchZero { .. }
        ) {
            let instruction_count = block.instructions.len();
            let (mut true_is_when_zero, mut cur_vreg, cmp_final_idx, from_branch_if_zero) =
                match &block.terminator {
                    SelectedTerminator::ConditionalBranch { instruction, .. }
                        if instruction.kind == SelectedInstructionKind::BranchIfNonZeroI64
                            && instruction.operands.len() == 1
                            && instruction.operands[0].access == RegisterOperandAccess::Use
                            && instruction.operands[0].fixed_view.is_none()
                            && instruction.operands[0].tied_to.is_none()
                            && !instruction.operands[0].early_clobber
                            && cond_branch_row.is_some()
                            && instruction_count >= 2 =>
                    {
                        (false, instruction.operands[0].virtual_register, None, true)
                    }
                    SelectedTerminator::ConditionalBranch { instruction, .. }
                        if instruction.kind
                            == SelectedInstructionKind::ConditionalBranchNonZero
                            && instruction_count >= 3 =>
                    {
                        let mut found_cmp_idx = None;
                        let scan_floor =
                            instruction_count.saturating_sub(MAX_NON_ADJACENT_SCAN + 1);
                        for idx in (scan_floor..instruction_count).rev() {
                            let candidate = &block.instructions[idx];
                            if preserves_flags(candidate) {
                                continue;
                            }
                            found_cmp_idx = Some(idx);
                            break;
                        }
                        let Some(cmp_idx) = found_cmp_idx else {
                            break;
                        };
                        let cmp_final = &block.instructions[cmp_idx];
                        #[allow(clippy::wildcard_enum_match_arm)]
                        let tiwz = match cmp_final.kind {
                            SelectedInstructionKind::CompareI64Zero
                                if cmp_final.operands.len() == 1 =>
                            {
                                false
                            }
                            SelectedInstructionKind::CompareI64Immediate { immediate }
                                if cmp_final.operands.len() == 1
                                    && matches!(
                                        immediate.into_integer_value(),
                                        semantic_vocabulary::IntegerValue::Unsigned(1)
                                            | semantic_vocabulary::IntegerValue::Signed(1)
                                    ) =>
                            {
                                true
                            }
                            _ => break,
                        };
                        if !cmp_final.provenance.edges_slice().is_empty()
                            || cmp_final.provenance.has_any_obligations()
                            || !cmp_final.provenance.work_settles_only_claimed_sites()
                            || origin_index.has_any(cmp_final.id)
                            || (has_mem_accesses && mem_access_insts.contains(cmp_final.id.0))
                            || !has_unpinned_operands(cmp_final)
                        {
                            break;
                        }
                        (
                            tiwz,
                            cmp_final.operands[0].virtual_register,
                            Some(cmp_idx),
                            false,
                        )
                    }
                    SelectedTerminator::ConditionalBranchZero { instruction, .. }
                        if instruction.kind == SelectedInstructionKind::ConditionalBranchZero
                            && instruction_count >= 3 =>
                    {
                        let mut found_cmp_idx = None;
                        let scan_floor =
                            instruction_count.saturating_sub(MAX_NON_ADJACENT_SCAN + 1);
                        for idx in (scan_floor..instruction_count).rev() {
                            let candidate = &block.instructions[idx];
                            if preserves_flags(candidate) {
                                continue;
                            }
                            found_cmp_idx = Some(idx);
                            break;
                        }
                        let Some(cmp_idx) = found_cmp_idx else {
                            break;
                        };
                        let cmp_final = &block.instructions[cmp_idx];
                        #[allow(clippy::wildcard_enum_match_arm)]
                        // For `ConditionalBranchZero` (`je`), taken=ordinal 0 when ZF=1:
                        // `CompareI64Zero(cur)` -> taken iff `cur == 0` (`true_is_when_zero = true`).
                        // `CompareI64Immediate(1)(cur)` -> taken iff `cur == 1` (`true_is_when_zero = false`).
                        let tiwz = match cmp_final.kind {
                            SelectedInstructionKind::CompareI64Zero
                                if cmp_final.operands.len() == 1 =>
                            {
                                true
                            }
                            SelectedInstructionKind::CompareI64Immediate { immediate }
                                if cmp_final.operands.len() == 1
                                    && matches!(
                                        immediate.into_integer_value(),
                                        semantic_vocabulary::IntegerValue::Unsigned(1)
                                            | semantic_vocabulary::IntegerValue::Signed(1)
                                    ) =>
                            {
                                false
                            }
                            _ => break,
                        };
                        if !cmp_final.provenance.edges_slice().is_empty()
                            || cmp_final.provenance.has_any_obligations()
                            || !cmp_final.provenance.work_settles_only_claimed_sites()
                            || origin_index.has_any(cmp_final.id)
                            || (has_mem_accesses && mem_access_insts.contains(cmp_final.id.0))
                            || !has_unpinned_operands(cmp_final)
                        {
                            break;
                        }
                        (
                            tiwz,
                            cmp_final.operands[0].virtual_register,
                            Some(cmp_idx),
                            false,
                        )
                    }
                    SelectedTerminator::ConditionalBranch { .. }
                    | SelectedTerminator::ConditionalBranchZero { .. }
                    | SelectedTerminator::ConditionalBranchU64LessThan { .. }
                    | SelectedTerminator::ConditionalBranchI64LessThan { .. }
                    | SelectedTerminator::ConditionalBranchU64GreaterOrEqual { .. }
                    | SelectedTerminator::ConditionalBranchI64GreaterOrEqual { .. }
                    | SelectedTerminator::ConditionalBranchU64LessOrEqual { .. }
                    | SelectedTerminator::ConditionalBranchU64GreaterThan { .. }
                    | SelectedTerminator::Jump { .. }
                    | SelectedTerminator::EliminateEmpty { .. }
                    | SelectedTerminator::InvokeNoNormal { .. }
                    | SelectedTerminator::OperationInvokeNoNormal { .. }
                    | SelectedTerminator::OperationTrap { .. }
                    | SelectedTerminator::Crash { .. }
                    | SelectedTerminator::PrivilegeExit { .. }
                    | SelectedTerminator::HostedExitProcess { .. }
                    | SelectedTerminator::Return { .. }
                    | SelectedTerminator::TailCall { .. } => break,
                };

            // Scan backward from `scan_end` past up to `MAX_NON_ADJACENT_SCAN` instructions
            // to locate the defining `MaterializeBoolean*` for `cur_vreg`. If any intervening
            // instruction writes/clobbers flags (such as x86 `ExactAddI64Immediate` for a loop
            // step `offset + 128`), we can still fuse by sinking `cmp_base` to `cmp_final_idx`
            // provided no intervening instruction reads flags or overwrites `cmp_base`'s inputs.
            let scan_end = cmp_final_idx.unwrap_or(instruction_count);
            let mut initial_cursor = None;
            let mut need_sink_cmp = false;
            let cset_scan_floor = scan_end.saturating_sub(MAX_NON_ADJACENT_SCAN + 1);
            for idx in (cset_scan_floor..scan_end).rev() {
                let candidate = &block.instructions[idx];
                if is_materialize_boolean(&candidate.kind)
                    && candidate.operands.len() == 1
                    && candidate.operands[0].virtual_register == cur_vreg
                {
                    initial_cursor = Some(idx + 1);
                    break;
                }
                if preserves_flags(candidate) {
                    continue;
                }
                if cmp_final_idx.is_some()
                    && !reads_flags(candidate)
                    && !is_materialize_boolean(&candidate.kind)
                    && !candidate.kind.is_call_or_barrier()
                    && !candidate.kind.effect().may_trap
                    && !candidate.provenance.has_any_obligations()
                {
                    need_sink_cmp = true;
                    continue;
                }
                break;
            }
            let Some(initial_cursor) = initial_cursor else {
                break;
            };
            if let Some(cmp_idx) = cmp_final_idx
                && cmp_idx > initial_cursor
                && !block.instructions[cmp_idx]
                    .provenance
                    .work_slice()
                    .is_empty()
                && block.instructions[initial_cursor..cmp_idx]
                    .iter()
                    .any(blocks_work_motion)
            {
                break;
            }
            let mut cursor = initial_cursor;

            // Absorb any trailing `BooleanNot` pairs `[CompareI64Zero(prev), MaterializeBooleanEqual(cur)]`
            // only when another `[Compare, MaterializeBoolean]` feeds `prev`.
            while cursor >= 4 {
                let cset_not = &block.instructions[cursor - 1];
                let cmp_not = &block.instructions[cursor - 2];
                if cset_not.kind != SelectedInstructionKind::MaterializeBooleanEqual
                    || cset_not.operands.len() != 1
                    || cmp_not.kind != SelectedInstructionKind::CompareI64Zero
                    || cmp_not.operands.len() != 1
                {
                    break;
                }
                let v_out = cset_not.operands[0].virtual_register;
                let v_in = cmp_not.operands[0].virtual_register;
                if v_out != cur_vreg
                    || use_counts.get(v_out.0).copied().unwrap_or(0) != 1
                    || is_multi_def(v_out)
                    || !cset_not.provenance.edges_slice().is_empty()
                    || cset_not.provenance.has_any_obligations()
                    || !cset_not.provenance.work_settles_only_claimed_sites()
                    || !cmp_not.provenance.edges_slice().is_empty()
                    || cmp_not.provenance.has_any_obligations()
                    || !cmp_not.provenance.work_settles_only_claimed_sites()
                    || origin_index.has_any(cmp_not.id)
                    || origin_index.has_other(cset_not.id, v_out)
                    || (has_mem_accesses
                        && (mem_access_insts.contains(cmp_not.id.0)
                            || mem_access_insts.contains(cset_not.id.0)))
                    || !has_unpinned_operands(cmp_not)
                    || !has_unpinned_operands(cset_not)
                {
                    break;
                }
                let prev_cset = &block.instructions[cursor - 3];
                let prev_cmp = &block.instructions[cursor - 4];
                if !is_scalar_compare(&prev_cmp.kind)
                    || !is_materialize_boolean(&prev_cset.kind)
                    || prev_cset.operands.len() != 1
                    || prev_cset.operands[0].virtual_register != v_in
                    || use_counts.get(v_in.0).copied().unwrap_or(0) != 1
                    || is_multi_def(v_in)
                    || !prev_cset.provenance.edges_slice().is_empty()
                    || prev_cset.provenance.has_any_obligations()
                    || !prev_cset.provenance.work_settles_only_claimed_sites()
                    || (has_mem_accesses && mem_access_insts.contains(prev_cset.id.0))
                    || !has_unpinned_operands(prev_cset)
                {
                    break;
                }
                true_is_when_zero = !true_is_when_zero;
                cur_vreg = v_in;
                cursor -= 2;
            }

            if cursor < 2 {
                break;
            }
            let cmp_base_idx = cursor - 2;
            let cmp_base = &block.instructions[cmp_base_idx];
            let cset_base = &block.instructions[cursor - 1];
            if !is_scalar_compare(&cmp_base.kind)
                || !is_materialize_boolean(&cset_base.kind)
                || cset_base.operands.len() != 1
                || cset_base.operands[0].virtual_register != cur_vreg
                || use_counts.get(cur_vreg.0).copied().unwrap_or(0) != 1
                || is_multi_def(cur_vreg)
                || !cset_base.provenance.edges_slice().is_empty()
                || cset_base.provenance.has_any_obligations()
                || !cset_base.provenance.work_settles_only_claimed_sites()
                || !cmp_base.provenance.work_settles_only_claimed_sites()
                || origin_index.has_other(cset_base.id, cur_vreg)
                || (has_mem_accesses && mem_access_insts.contains(cset_base.id.0))
                || !has_unpinned_operands(cset_base)
            {
                break;
            }
            if need_sink_cmp {
                let Some(cmp_idx) = cmp_final_idx else {
                    break;
                };
                let cmp_base_movable = cmp_base.provenance.edges_slice().is_empty()
                    && !cmp_base.provenance.has_any_obligations()
                    && !origin_index.has_any(cmp_base.id)
                    && (!has_mem_accesses || !mem_access_insts.contains(cmp_base.id.0))
                    && has_unpinned_operands(cmp_base);
                let intervening = &block.instructions[initial_cursor..cmp_idx];
                let clobbers_cmp_input = intervening.iter().any(|mid| {
                    mid.operands.iter().any(|mid_op| {
                        let written_reg = mid_op.access.writes().then_some(mid_op.virtual_register);
                        let tied_consumed_reg = mid_op
                            .tied_to
                            .and_then(|tied_idx| mid.operands.get(usize::from(tied_idx)))
                            .filter(|tied_op| tied_op.virtual_register != mid_op.virtual_register)
                            .map(|tied_op| tied_op.virtual_register);
                        cmp_base.operands.iter().any(|cmp_op| {
                            cmp_op.access.reads()
                                && (written_reg == Some(cmp_op.virtual_register)
                                    || tied_consumed_reg == Some(cmp_op.virtual_register))
                        })
                    })
                });
                let work_blocked = !cmp_base.provenance.work_slice().is_empty()
                    && intervening.iter().any(blocks_work_motion);
                if !cmp_base_movable || clobbers_cmp_input || work_blocked {
                    break;
                }
            }

            let (taken_succ, fallthrough_succ) = match &block.terminator {
                SelectedTerminator::ConditionalBranch {
                    when_nonzero,
                    when_zero,
                    ..
                } => (when_nonzero, when_zero),
                SelectedTerminator::ConditionalBranchZero {
                    when_zero,
                    when_nonzero,
                    ..
                } => (when_zero, when_nonzero),
                SelectedTerminator::ConditionalBranchU64LessThan { .. }
                | SelectedTerminator::ConditionalBranchI64LessThan { .. }
                | SelectedTerminator::ConditionalBranchU64GreaterOrEqual { .. }
                | SelectedTerminator::ConditionalBranchI64GreaterOrEqual { .. }
                | SelectedTerminator::ConditionalBranchU64LessOrEqual { .. }
                | SelectedTerminator::ConditionalBranchU64GreaterThan { .. }
                | SelectedTerminator::Jump { .. }
                | SelectedTerminator::EliminateEmpty { .. }
                | SelectedTerminator::InvokeNoNormal { .. }
                | SelectedTerminator::OperationInvokeNoNormal { .. }
                | SelectedTerminator::OperationTrap { .. }
                | SelectedTerminator::Crash { .. }
                | SelectedTerminator::PrivilegeExit { .. }
                | SelectedTerminator::HostedExitProcess { .. }
                | SelectedTerminator::Return { .. }
                | SelectedTerminator::TailCall { .. } => unreachable!(),
            };
            let can_change_to_less_than = taken_succ.role
                != SelectedSuccessorRole::CaseDispatchContinuation
                && fallthrough_succ.role != SelectedSuccessorRole::CaseDispatchContinuation;
            let can_invert = can_invert_fallthrough(
                block.id,
                taken_succ.block,
                fallthrough_succ.block,
                fallthrough_pred_counts,
                fallthrough_next,
                fallthrough_next_count,
            );

            #[allow(clippy::wildcard_enum_match_arm)]
            let plan = match cset_base.kind {
                SelectedInstructionKind::MaterializeBooleanEqual => {
                    // `cur = (lhs == rhs)` => `cur != 0` iff `ZF == 1`.
                    // `true_is_when_zero` means taken iff `cur == 0` (i.e. `ZF == 0`, `jne`).
                    // `!true_is_when_zero` means taken iff `cur != 0` (i.e. `ZF == 1`, `je`).
                    Some(BooleanBranchFoldPlan::KeepEqual {
                        want_branch_zero: !true_is_when_zero,
                    })
                }
                SelectedInstructionKind::MaterializeBooleanNotEqual => {
                    // `cur = (lhs != rhs)` => `cur != 0` iff `ZF == 0`.
                    // `true_is_when_zero` means taken iff `cur == 0` (i.e. `ZF == 1`, `je`).
                    // `!true_is_when_zero` means taken iff `cur != 0` (i.e. `ZF == 0`, `jne`).
                    Some(BooleanBranchFoldPlan::KeepEqual {
                        want_branch_zero: true_is_when_zero,
                    })
                }
                SelectedInstructionKind::MaterializeBooleanU64LessThan
                | SelectedInstructionKind::MaterializeBooleanI64LessThan
                    if can_change_to_less_than =>
                {
                    let signed =
                        cset_base.kind == SelectedInstructionKind::MaterializeBooleanI64LessThan;
                    if !true_is_when_zero {
                        Some(BooleanBranchFoldPlan::LessThan {
                            signed,
                            swap_cmp_operands: false,
                            bump_imm: None,
                            invert_branch: false,
                        })
                    } else if can_invert {
                        Some(BooleanBranchFoldPlan::LessThan {
                            signed,
                            swap_cmp_operands: false,
                            bump_imm: None,
                            invert_branch: true,
                        })
                    } else {
                        None
                    }
                }
                SelectedInstructionKind::MaterializeBooleanU64LessOrEqual
                | SelectedInstructionKind::MaterializeBooleanI64LessOrEqual
                    if can_change_to_less_than =>
                {
                    let signed =
                        cset_base.kind == SelectedInstructionKind::MaterializeBooleanI64LessOrEqual;
                    if cmp_base.kind == SelectedInstructionKind::CompareI64
                        && cmp_base.operands.len() == 2
                        && cmp_base.operands[0].access == RegisterOperandAccess::Use
                        && cmp_base.operands[1].access == RegisterOperandAccess::Use
                        && cmp_base.operands[0].class == cmp_base.operands[1].class
                        && cmp_base.operands[0].fixed_view.is_none()
                        && cmp_base.operands[1].fixed_view.is_none()
                        && cmp_base.operands[0].tied_to.is_none()
                        && cmp_base.operands[1].tied_to.is_none()
                        && !cmp_base.operands[0].early_clobber
                        && !cmp_base.operands[1].early_clobber
                    {
                        if true_is_when_zero {
                            Some(BooleanBranchFoldPlan::LessThan {
                                signed,
                                swap_cmp_operands: true,
                                bump_imm: None,
                                invert_branch: false,
                            })
                        } else if can_invert {
                            Some(BooleanBranchFoldPlan::LessThan {
                                signed,
                                swap_cmp_operands: true,
                                bump_imm: None,
                                invert_branch: true,
                            })
                        } else {
                            None
                        }
                    } else if let SelectedInstructionKind::CompareI64Immediate { immediate } =
                        cmp_base.kind
                        && let Some(imm) = integer_value_to_u64(immediate.into_integer_value())
                        && let Some(bumped) = imm.checked_add(1)
                        && (!signed || bumped <= i64::MAX as u64)
                        && environment.admits_scalar_unsigned_immediate(bumped)
                    {
                        if !true_is_when_zero {
                            Some(BooleanBranchFoldPlan::LessThan {
                                signed,
                                swap_cmp_operands: false,
                                bump_imm: Some(bumped),
                                invert_branch: false,
                            })
                        } else if can_invert {
                            Some(BooleanBranchFoldPlan::LessThan {
                                signed,
                                swap_cmp_operands: false,
                                bump_imm: Some(bumped),
                                invert_branch: true,
                            })
                        } else {
                            None
                        }
                    } else {
                        None
                    }
                }
                _ => None,
            };
            let Some(plan) = plan else {
                break;
            };

            let cmp_inst_pos = if need_sink_cmp {
                let cmp_idx = cmp_final_idx.expect("checked above");
                let removed_cmp_final = block.instructions.remove(cmp_idx);
                let removed_cset_chain: Vec<_> = block
                    .instructions
                    .drain((cursor - 1)..initial_cursor)
                    .collect();
                let mut sunk_cmp = block.instructions.remove(cmp_base_idx);
                for inst in removed_cset_chain {
                    merge_provenance_into(&mut sunk_cmp.provenance, inst.provenance);
                }
                merge_provenance_into(&mut sunk_cmp.provenance, removed_cmp_final.provenance);
                let insert_pos = cmp_idx - (initial_cursor - (cursor - 1)) - 1;
                block.instructions.insert(insert_pos, sunk_cmp);
                insert_pos
            } else {
                let removed_cmp_final =
                    cmp_final_idx.map(|cmp_idx| block.instructions.remove(cmp_idx));
                let removed_cset_chain: Vec<_> = block
                    .instructions
                    .drain((cursor - 1)..initial_cursor)
                    .collect();
                let cmp_inst = &mut block.instructions[cmp_base_idx];
                for inst in removed_cset_chain {
                    merge_provenance_into(&mut cmp_inst.provenance, inst.provenance);
                }
                if let Some(cmp_final_inst) = removed_cmp_final {
                    merge_provenance_into(&mut cmp_inst.provenance, cmp_final_inst.provenance);
                }
                cmp_base_idx
            };
            let cmp_inst = &mut block.instructions[cmp_inst_pos];

            let (mut instruction, mut taken_succ, mut fallthrough_succ) =
                match block.terminator.clone() {
                    SelectedTerminator::ConditionalBranch {
                        instruction,
                        when_nonzero,
                        when_zero,
                    } => (instruction, when_nonzero, when_zero),
                    SelectedTerminator::ConditionalBranchZero {
                        instruction,
                        when_zero,
                        when_nonzero,
                    } => (instruction, when_zero, when_nonzero),
                    SelectedTerminator::ConditionalBranchU64LessThan { .. }
                    | SelectedTerminator::ConditionalBranchI64LessThan { .. }
                    | SelectedTerminator::ConditionalBranchU64GreaterOrEqual { .. }
                    | SelectedTerminator::ConditionalBranchI64GreaterOrEqual { .. }
                    | SelectedTerminator::ConditionalBranchU64LessOrEqual { .. }
                    | SelectedTerminator::ConditionalBranchU64GreaterThan { .. }
                    | SelectedTerminator::Jump { .. }
                    | SelectedTerminator::EliminateEmpty { .. }
                    | SelectedTerminator::InvokeNoNormal { .. }
                    | SelectedTerminator::OperationInvokeNoNormal { .. }
                    | SelectedTerminator::OperationTrap { .. }
                    | SelectedTerminator::Crash { .. }
                    | SelectedTerminator::PrivilegeExit { .. }
                    | SelectedTerminator::HostedExitProcess { .. }
                    | SelectedTerminator::Return { .. }
                    | SelectedTerminator::TailCall { .. } => unreachable!(),
                };
            if from_branch_if_zero {
                let cb_row = cond_branch_row.expect("checked above");
                instruction.kind = SelectedInstructionKind::ConditionalBranchNonZero;
                instruction.constraint = keys.conditional_branch;
                instruction.operands.clear();
                instruction.implicit_uses = (cb_row.implicit_uses.as_slice()).into();
                instruction.implicit_defs = (cb_row.implicit_defs.as_slice()).into();
                instruction.clobbers = (cb_row.clobbers.as_slice()).into();
            }
            let invert_branch = match plan {
                BooleanBranchFoldPlan::KeepEqual { .. } => false,
                BooleanBranchFoldPlan::LessThan {
                    swap_cmp_operands,
                    bump_imm,
                    invert_branch,
                    ..
                } => {
                    if swap_cmp_operands {
                        let lhs = cmp_inst.operands[0].virtual_register;
                        cmp_inst.operands[0].virtual_register =
                            cmp_inst.operands[1].virtual_register;
                        cmp_inst.operands[1].virtual_register = lhs;
                    }
                    if let Some(new_imm) = bump_imm {
                        cmp_inst.kind = SelectedInstructionKind::CompareI64Immediate {
                            immediate: selected_instructions::SelectedInt64Immediate::unsigned(
                                new_imm,
                            ),
                        };
                    }
                    invert_branch
                }
            };
            if invert_branch {
                if let Some(count) = fallthrough_pred_counts.get_mut(fallthrough_succ.block.0) {
                    *count = count.saturating_sub(1);
                }
                std::mem::swap(&mut taken_succ, &mut fallthrough_succ);
                *fallthrough_pred_counts.get_or_insert_with(fallthrough_succ.block.0, || 0) += 1;
                if !fallthrough_next.contains_key(block.id.0) {
                    fallthrough_next_count += 1;
                }
                fallthrough_next.insert(block.id.0, fallthrough_succ.block);
            }
            block.terminator = match plan {
                BooleanBranchFoldPlan::KeepEqual {
                    want_branch_zero: false,
                } => {
                    instruction.kind = SelectedInstructionKind::ConditionalBranchNonZero;
                    SelectedTerminator::ConditionalBranch {
                        instruction,
                        when_nonzero: taken_succ,
                        when_zero: fallthrough_succ,
                    }
                }
                BooleanBranchFoldPlan::KeepEqual {
                    want_branch_zero: true,
                } => {
                    instruction.kind = SelectedInstructionKind::ConditionalBranchZero;
                    SelectedTerminator::ConditionalBranchZero {
                        instruction,
                        when_zero: taken_succ,
                        when_nonzero: fallthrough_succ,
                    }
                }
                BooleanBranchFoldPlan::LessThan { signed: true, .. } => {
                    instruction.kind = SelectedInstructionKind::ConditionalBranchI64LessThan;
                    SelectedTerminator::ConditionalBranchI64LessThan {
                        instruction,
                        when_less: taken_succ,
                        when_not_less: fallthrough_succ,
                    }
                }
                BooleanBranchFoldPlan::LessThan { signed: false, .. } => {
                    instruction.kind = SelectedInstructionKind::ConditionalBranchU64LessThan;
                    SelectedTerminator::ConditionalBranchU64LessThan {
                        instruction,
                        when_less: taken_succ,
                        when_not_less: fallthrough_succ,
                    }
                }
            };
            changed = true;
        }
    }

    changed
}

#[cfg(test)]
mod boolean_branch_facts_tests {
    use super::*;
    use register_environment::baseline_target_register_environment;

    fn build_inst(
        id: u32,
        kind: SelectedInstructionKind,
        row: &RegisterInstructionConstraint,
        vregs: &[VirtualRegisterId],
    ) -> SelectedInstruction {
        SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: row.key,
            operands: make_operands(row, vregs).into(),
            implicit_uses: row.implicit_uses.as_slice().into(),
            implicit_defs: row.implicit_defs.as_slice().into(),
            clobbers: row.clobbers.as_slice().into(),
            provenance: SelectedInstructionProvenance::default(),
        }
    }

    #[test]
    fn facts_distinguish_live_compare_across_copy_from_clobbered_dead_compare() {
        let env = baseline_target_register_environment(target::NativeTarget::linux_x64()).unwrap();
        let keys = env.selected_keys();
        let flag_units = env
            .constraint(keys.compare_i64)
            .map(|row| row.implicit_defs.as_slice())
            .unwrap_or(&[]);
        assert!(!flag_units.is_empty());

        let cmp_row = env.constraint(keys.compare_i64).unwrap();
        let copy_row = env.constraint(keys.copy_i64).unwrap();
        let branch_row = env.constraint(keys.conditional_branch).unwrap();
        let add_row = env.constraint(keys.add_i64).unwrap();

        let v0 = VirtualRegisterId(0);
        let v1 = VirtualRegisterId(1);
        let v2 = VirtualRegisterId(2);

        let cmp_inst = build_inst(1, SelectedInstructionKind::CompareI64, cmp_row, &[v0, v1]);
        let copy_inst = build_inst(2, SelectedInstructionKind::CopyI64, copy_row, &[v0, v2]);
        let branch_inst = build_inst(
            3,
            SelectedInstructionKind::ConditionalBranchNonZero,
            branch_row,
            &[],
        );

        let source_block = semantic_vocabulary::BlockId::new(1).unwrap();
        let make_succ = |block_id: u32| selected_instructions::SelectedSuccessor {
            role: SelectedSuccessorRole::Semantic,
            psi_edge: None,
            block: SelectedBlockId(block_id),
            source_target: source_block,
            bindings: Vec::new(),
            structural_bindings: Vec::new(),
            structural_case: None,
            work: Vec::new(),
        };
        let terminator = SelectedTerminator::ConditionalBranch {
            instruction: branch_inst,
            when_nonzero: make_succ(1),
            when_zero: make_succ(2),
        };
        let live_block = SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(source_block),
            instructions: vec![cmp_inst.clone(), copy_inst],
            terminator: terminator.clone(),
        };
        let mut live_facts = BooleanBranchFacts::default();
        for inst in &live_block.instructions {
            live_facts.observe_inst(inst, flag_units);
        }
        live_facts.observe_terminator(
            &live_block,
            terminator_instruction(&live_block.terminator),
            flag_units,
        );
        assert!(
            !live_facts.is_candidate(),
            "compare whose flags survive an intervening CopyI64 to ConditionalBranch is live, not a dead-compare candidate"
        );

        // Negative twin: intervening flag-clobbering AddI64 kills the compare before the branch.
        let mut clobber_add = build_inst(
            4,
            SelectedInstructionKind::WrappingAddI64,
            add_row,
            &[v0, v1, v2],
        );
        clobber_add.clobbers = flag_units.into();
        let dead_block = SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(source_block),
            instructions: vec![cmp_inst, clobber_add],
            terminator,
        };
        let mut dead_facts = BooleanBranchFacts::default();
        for inst in &dead_block.instructions {
            dead_facts.observe_inst(inst, flag_units);
        }
        dead_facts.observe_terminator(
            &dead_block,
            terminator_instruction(&dead_block.terminator),
            flag_units,
        );
        assert!(
            dead_facts.is_candidate(),
            "compare overwritten by a flag-clobbering instruction must be flagged as a candidate"
        );
    }

    #[test]
    fn fold_boolean_branches_scans_past_lea_sinks_past_independent_clobber_and_refuses_input_clobber()
     {
        let env = baseline_target_register_environment(target::NativeTarget::linux_x64()).unwrap();
        let keys = env.selected_keys();
        let cmp_zero_row = env.constraint(keys.compare_i64_zero).unwrap();
        let mat_eq_row = env.constraint(keys.materialize_boolean).unwrap();
        let add_imm_row = env.constraint(keys.add_i64_immediate).unwrap();
        let branch_row = env.constraint(keys.conditional_branch).unwrap();
        let ret_row = env.constraint(keys.return_unit).unwrap();
        let gpr64 = cmp_zero_row.operands[0].class;

        let flag_units = env
            .constraint(keys.compare_i64)
            .map(|row| row.implicit_defs.as_slice())
            .unwrap_or(&[]);

        let source_block = semantic_vocabulary::BlockId::new(1).unwrap();
        let make_succ = |block_id: u32| selected_instructions::SelectedSuccessor {
            role: SelectedSuccessorRole::Semantic,
            psi_edge: None,
            block: SelectedBlockId(block_id),
            source_target: source_block,
            bindings: Vec::new(),
            structural_bindings: Vec::new(),
            structural_case: None,
            work: Vec::new(),
        };

        let make_fn = |mid_clobbers_flags: bool, clobber_mask_input: bool, branch_zero: bool| {
            let v_mask = VirtualRegisterId(0);
            let v_offset = VirtualRegisterId(1);
            let v_is_miss = VirtualRegisterId(2);
            let v_next = VirtualRegisterId(3);
            let mid_dst = if clobber_mask_input { v_mask } else { v_next };
            let mut mid = build_inst(
                3,
                SelectedInstructionKind::WrappingAddI64Immediate { offset: 128 },
                add_imm_row,
                &[v_offset, mid_dst],
            );
            if mid_clobbers_flags {
                mid.clobbers = flag_units.into();
            } else {
                mid.implicit_defs = Default::default();
            }
            let terminator = if branch_zero {
                SelectedTerminator::ConditionalBranchZero {
                    instruction: build_inst(
                        5,
                        SelectedInstructionKind::ConditionalBranchZero,
                        branch_row,
                        &[],
                    ),
                    when_zero: make_succ(1),
                    when_nonzero: make_succ(2),
                }
            } else {
                SelectedTerminator::ConditionalBranch {
                    instruction: build_inst(
                        5,
                        SelectedInstructionKind::ConditionalBranchNonZero,
                        branch_row,
                        &[],
                    ),
                    when_nonzero: make_succ(1),
                    when_zero: make_succ(2),
                }
            };
            let block0 = SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(source_block),
                instructions: vec![
                    build_inst(
                        1,
                        SelectedInstructionKind::CompareI64Zero,
                        cmp_zero_row,
                        &[v_mask],
                    ),
                    build_inst(
                        2,
                        SelectedInstructionKind::MaterializeBooleanEqual,
                        mat_eq_row,
                        &[v_is_miss],
                    ),
                    mid,
                    build_inst(
                        4,
                        SelectedInstructionKind::CompareI64Zero,
                        cmp_zero_row,
                        &[v_is_miss],
                    ),
                ],
                terminator,
            };
            let make_ret_block = |block_id: u32, inst_id: u32| SelectedBlock {
                id: SelectedBlockId(block_id),
                origin: SelectedBlockOrigin::Source(source_block),
                instructions: Vec::new(),
                terminator: SelectedTerminator::Return {
                    psi_return_edge: semantic_vocabulary::EdgeId::new(1).unwrap(),
                    instruction: build_inst(
                        inst_id,
                        SelectedInstructionKind::ReturnUnit,
                        ret_row,
                        &[],
                    ),
                },
            };
            let u64_ty = semantic_vocabulary::ScalarType::Integer(
                semantic_vocabulary::IntegerType::new(
                    semantic_vocabulary::IntegerSign::Unsigned,
                    64,
                )
                .unwrap(),
            );
            let vreg = |id: u32, origin| VirtualRegister {
                id: VirtualRegisterId(id),
                class: gpr64,
                scalar_type: u64_ty,
                origin,
                entry_fixed_view: None,
                definition_site: None,
            };
            SelectedFunction {
                contracts: std::sync::Arc::new(selected_instructions::SelectedFunctionContracts {
                    provenance: target_vocabulary::TerminalPsiProvenance {
                        operations: std::sync::Arc::from([]),
                        edges: std::sync::Arc::from([]),
                    },
                    ..crate::selected_rewrites::vector_promotion::fixtures::empty_contracts(
                        semantic_vocabulary::MachineId::new(1).unwrap(),
                        vec![
                            vreg(
                                0,
                                VirtualRegisterOrigin::EntryParameter {
                                    parameter_index: 0,
                                    source_value: semantic_vocabulary::ValueId::new(10).unwrap(),
                                },
                            ),
                            vreg(
                                1,
                                VirtualRegisterOrigin::EntryParameter {
                                    parameter_index: 1,
                                    source_value: semantic_vocabulary::ValueId::new(11).unwrap(),
                                },
                            ),
                            vreg(
                                2,
                                VirtualRegisterOrigin::InstructionResult {
                                    instruction: SelectedInstructionId(2),
                                    source_value: semantic_vocabulary::ValueId::new(1).unwrap(),
                                },
                            ),
                            vreg(
                                3,
                                VirtualRegisterOrigin::InstructionResult {
                                    instruction: SelectedInstructionId(3),
                                    source_value: semantic_vocabulary::ValueId::new(2).unwrap(),
                                },
                            ),
                        ],
                    )
                }),
                entry_block: SelectedBlockId(0),
                blocks: vec![block0, make_ret_block(1, 6), make_ret_block(2, 7)].into(),
            }
        };

        // Positive twin 1: flag-preserving LEA between MaterializeBoolean and CompareI64Zero
        // folds in place while keeping the LEA after CompareI64Zero, switching to ConditionalBranchZero
        // without swapping fallthrough targets.
        let mut positive_lea = make_fn(false, false, false);
        assert!(fold_boolean_branches(&mut positive_lea, &env, |_| false));
        assert_eq!(positive_lea.blocks[0].instructions.len(), 2);
        assert_eq!(
            positive_lea.blocks[0].instructions[0].kind,
            SelectedInstructionKind::CompareI64Zero
        );
        assert_eq!(
            positive_lea.blocks[0].instructions[1].kind,
            SelectedInstructionKind::WrappingAddI64Immediate { offset: 128 }
        );
        assert!(matches!(
            positive_lea.blocks[0].terminator,
            SelectedTerminator::ConditionalBranchZero {
                when_zero: ref z,
                when_nonzero: ref nz,
                ..
            } if z.block == SelectedBlockId(1) && nz.block == SelectedBlockId(2)
        ));

        // Positive twin 2: independent flag-clobbering add between MaterializeBooleanEqual and
        // CompareI64Zero + ConditionalBranchZero sinks CompareI64Zero(v_mask) after the add and
        // flips ConditionalBranchZero -> ConditionalBranch without swapping fallthroughs.
        let mut positive_sink = make_fn(true, false, true);
        assert!(fold_boolean_branches(&mut positive_sink, &env, |_| false));
        assert_eq!(positive_sink.blocks[0].instructions.len(), 2);
        assert_eq!(
            positive_sink.blocks[0].instructions[0].kind,
            SelectedInstructionKind::WrappingAddI64Immediate { offset: 128 }
        );
        assert_eq!(
            positive_sink.blocks[0].instructions[1].kind,
            SelectedInstructionKind::CompareI64Zero
        );
        assert!(matches!(
            positive_sink.blocks[0].terminator,
            SelectedTerminator::ConditionalBranch {
                when_nonzero: ref nz,
                when_zero: ref z,
                ..
            } if nz.block == SelectedBlockId(1) && z.block == SelectedBlockId(2)
        ));

        // Negative twin 1: intervening flag-clobbering instruction that overwrites CompareI64Zero's
        // input register (`v_mask`) blocks compare sinking.
        let mut negative = make_fn(true, true, true);
        assert!(!fold_boolean_branches(&mut negative, &env, |_| false));
        assert_eq!(negative.blocks[0].instructions.len(), 4);

        // Negative twin 2: intervening 2-address tied instruction (`v_next = add v_mask, 128`,
        // where `v_next` is tied to `v_mask`) consumes `v_mask` without redefining it in SSA;
        // sinking `CompareI64Zero(v_mask)` past it would cause `TiedRegistersInterfere`.
        let mut tied_negative = make_fn(true, false, true);
        tied_negative.blocks[0].instructions[2].operands[0].virtual_register = VirtualRegisterId(0);
        tied_negative.blocks[0].instructions[2].operands[1].tied_to = Some(0);
        assert!(!fold_boolean_branches(&mut tied_negative, &env, |_| false));
        assert_eq!(tied_negative.blocks[0].instructions.len(), 4);
    }
}
