// Post-promotion cleanup driver and shared helpers for selected functions. We own the
// core CFG/dataflow cleanup passes — boolean-branch fusion (`fold_boolean_branches`),
// backward byte-level dead local store elimination (`eliminate_dead_local_stores_cfg`),
// dead entry zero-init removal (`eliminate_entry_block_dead_zero_init`), and fixed-point
// copy propagation + load CSE + dead-instruction/edge-binding removal (`dce_and_copy_prop`) —
// and re-export the specialized peephole and constant-folding passes from `cleanup_passes.rs`
// and `scalar_immediates.rs`. We also host the shared virtual-register use counters,
// provenance merging helpers, memory-access reconciliation, and symbolic byte matchers
// that those sibling passes call.
//
// We never drop semantic provenance or break foreign-call and boundary-settlement contracts:
// blocks referenced by `boundary_settlements` are shielded from instruction reindexing,
// foreign-call argument/return transport instructions and obligation-bearing reads stay
// anchored, deleted or fused instructions merge their `SelectedInstructionProvenance` into
// a surviving instruction or the block terminator, and `memory_accesses` are reconciled
// against surviving instruction IDs after every deletion pass.

pub(crate) use super::cleanup_passes::fold_constant_branches;
pub(super) use super::cleanup_passes::{
    elide_x86_mul_high_round_scale_clamp, eliminate_redundant_extensions,
    forward_split_store32_to_load64, fuse_compare_zero_branches, fuse_packed_reg_ops,
    fuse_rotate_right_in_place, pair_aarch64_packed_128_frame_transfers, split_x86_tbl_u8x16,
};
#[cfg(test)]
pub(super) use super::scalar_immediates::fold_scalar_immediates;
pub(super) use super::scalar_immediates::{ScalarImmScratch, fold_scalar_immediates_with_scratch};
use super::strength_reduce::{
    compute_flags_live_on_entry, flags_dead_into_successors, spill_register_of_memory_access,
};
use super::*;
use selected_instructions::scratch::{StampMap, StampSet};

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

pub(super) fn collect_vreg_use_counts_into(
    function: &SelectedFunction,
    counts: &mut StampMap<usize>,
) {
    counts.clear();
    counts.prepare_len(function.virtual_registers.len());
    for reg in &function.virtual_registers {
        if let VirtualRegisterOrigin::SpillAddress { register, .. } = reg.origin {
            *counts.get_or_insert_with(register.0, || 0) += 1;
        }
    }
    for slot in &function.local_storage_slots {
        if let LocalStorageSlotId::Spill { register } = slot.id {
            *counts.get_or_insert_with(register.0, || 0) += 1;
        }
    }
    for access in &function.memory_accesses {
        if let Some(register) = spill_register_of_memory_access(access.role) {
            *counts.get_or_insert_with(register.0, || 0) += 1;
        }
    }
    for block in &function.blocks {
        for inst in &block.instructions {
            for op in &inst.operands {
                if matches!(
                    op.access,
                    RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
                ) {
                    *counts.get_or_insert_with(op.virtual_register.0, || 0) += 1;
                }
            }
        }
        let term = terminator_instruction(&block.terminator);
        for op in &term.operands {
            *counts.get_or_insert_with(op.virtual_register.0, || 0) += 1;
        }
        for succ in terminator_successors(&block.terminator) {
            successor_registers(succ, |role, register| {
                if !matches!(role, EdgeRegister::Parameter | EdgeRegister::CaseParameter) {
                    *counts.get_or_insert_with(register.0, || 0) += 1;
                }
            });
        }
    }
}

pub(super) fn collect_vreg_use_counts(function: &SelectedFunction) -> StampMap<usize> {
    let mut counts = StampMap::new();
    collect_vreg_use_counts_into(function, &mut counts);
    counts
}

mod provenance;
pub(super) use provenance::{merge_provenance_into, merge_transfers};

pub(super) fn term_prov_mut(term: &mut SelectedTerminator) -> &mut SelectedInstructionProvenance {
    match term {
        SelectedTerminator::EliminateEmpty { instruction, .. }
        | SelectedTerminator::InvokeNoNormal { instruction, .. }
        | SelectedTerminator::OperationInvokeNoNormal { instruction, .. }
        | SelectedTerminator::OperationTrap { instruction, .. }
        | SelectedTerminator::Crash { instruction, .. }
        | SelectedTerminator::PrivilegeExit { instruction, .. }
        | SelectedTerminator::HostedExitProcess { instruction, .. }
        | SelectedTerminator::Jump { instruction, .. }
        | SelectedTerminator::ConditionalBranch { instruction, .. }
        | SelectedTerminator::ConditionalBranchZero { instruction, .. }
        | SelectedTerminator::ConditionalBranchU64LessThan { instruction, .. }
        | SelectedTerminator::ConditionalBranchI64LessThan { instruction, .. }
        | SelectedTerminator::ConditionalBranchU64GreaterOrEqual { instruction, .. }
        | SelectedTerminator::ConditionalBranchI64GreaterOrEqual { instruction, .. }
        | SelectedTerminator::ConditionalBranchU64LessOrEqual { instruction, .. }
        | SelectedTerminator::ConditionalBranchU64GreaterThan { instruction, .. }
        | SelectedTerminator::Return { instruction, .. }
        | SelectedTerminator::TailCall { instruction, .. } => &mut instruction.provenance,
    }
}

pub(super) fn collect_settled_blocks(function: &SelectedFunction) -> (bool, StampSet) {
    let has_settlements = !function.boundary_settlements.is_empty();
    let mut settled_blocks = StampSet::new();
    if has_settlements {
        for settlement in &function.boundary_settlements {
            settled_blocks.insert(settlement.block.0);
        }
    }
    (has_settlements, settled_blocks)
}

/// Eliminate dead `MaterializeBoolean*` / `CompareI64*` pairs (such as fallthrough
/// `cmp x, #0; cset dead, eq`) and fuse `Compare + MaterializeBoolean + CompareZero +
/// ConditionalBranch` directly into `Compare + ConditionalBranch*`.
pub(super) fn fold_boolean_branches(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    is_multi_def: impl Fn(VirtualRegisterId) -> bool,
) -> bool {
    let mut has_bool_or_cmp = false;
    let mut has_cond_branch = false;
    for block in &function.blocks {
        if matches!(
            block.terminator,
            SelectedTerminator::ConditionalBranch { .. }
        ) {
            has_cond_branch = true;
        }
        if !has_bool_or_cmp
            && block
                .instructions
                .iter()
                .any(|inst| is_materialize_boolean(&inst.kind) || is_scalar_compare(&inst.kind))
        {
            has_bool_or_cmp = true;
        }
        if has_bool_or_cmp && has_cond_branch {
            break;
        }
    }
    if !has_bool_or_cmp {
        return false;
    }

    let (has_settlements, settled_blocks) = collect_settled_blocks(function);
    let keys = environment.selected_keys();
    let flag_units = environment
        .constraint(keys.compare_i64)
        .map(|row| row.implicit_defs.as_slice())
        .unwrap_or(&[]);
    let has_mem_accesses = !function.memory_accesses.is_empty();
    let mut mem_access_insts = StampSet::new();
    for access in &function.memory_accesses {
        mem_access_insts.insert(access.instruction.0);
    }
    let has_unpinned_operands = |inst: &SelectedInstruction| {
        inst.operands
            .iter()
            .all(|op| op.fixed_view.is_none() && op.tied_to.is_none() && !op.early_clobber)
    };
    let mut flags_live_on_entry = compute_flags_live_on_entry(&function.blocks, flag_units);

    let mut changed = false;

    // Pass 1: Remove dead `MaterializeBoolean*` and dead `CompareI64*` (moving their
    // provenance onto the block terminator so work/operation accounting is preserved).
    let mut use_counts = collect_vreg_use_counts(function);
    let origin_index =
        selected_instructions::compaction::OriginInstructionIndex::from_function(function);

    for block in &mut function.blocks {
        if has_settlements && settled_blocks.contains(block.id.0) {
            continue;
        }
        let can_transfer_to_term = !matches!(
            block.terminator,
            SelectedTerminator::OperationInvokeNoNormal { .. }
                | SelectedTerminator::OperationTrap { .. }
        ) && !terminator_successors(&block.terminator)
            .iter()
            .any(|s| matches!(s.role, SelectedSuccessorRole::OperationContinuation { .. }));
        let term_inst = terminator_instruction(&block.terminator);
        let term_work_claim_ok = term_inst.provenance.work_settles_only_claimed_sites();
        let mut work_barrier_after = term_inst.provenance.has_any_obligations()
            || term_inst.kind.is_call_or_barrier()
            || term_inst.kind.effect().may_trap;
        let term_reads_flags = term_inst
            .implicit_uses
            .iter()
            .any(|u| flag_units.contains(u));
        let term_writes_flags = term_inst
            .implicit_defs
            .iter()
            .any(|u| flag_units.contains(u))
            || term_inst.clobbers.iter().any(|u| flag_units.contains(u));
        let mut nzcv_live = flag_units.is_empty()
            || term_reads_flags
            || (!term_writes_flags
                && !flags_dead_into_successors(&block.terminator, &flags_live_on_entry));
        let mut remove_indices = Vec::new();
        for idx in (0..block.instructions.len()).rev() {
            let inst = &block.instructions[idx];
            let not_mem = !has_mem_accesses || !mem_access_insts.contains(inst.id.0);
            let work_movable = inst.provenance.work.is_empty()
                || (can_transfer_to_term && term_work_claim_ok && !work_barrier_after);
            if is_materialize_boolean(&inst.kind) && inst.operands.len() == 1 {
                let dst = inst.operands[0].virtual_register;
                if use_counts.get(dst.0).copied().unwrap_or(0) == 0
                    && !is_multi_def(dst)
                    && !origin_index.has_other(inst.id, dst)
                    && not_mem
                    && has_unpinned_operands(inst)
                    && inst.implicit_defs.is_empty()
                    && inst.provenance.edges.is_empty()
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
                    && inst.implicit_defs.iter().all(|u| flag_units.contains(u))
                    && inst.provenance.edges.is_empty()
                    && !inst.provenance.has_any_obligations()
                    && inst.provenance.work_settles_only_claimed_sites()
                    && work_movable
                {
                    remove_indices.push(idx);
                    continue;
                }
                nzcv_live = false;
            } else if inst.implicit_uses.iter().any(|u| flag_units.contains(u)) {
                nzcv_live = true;
            } else if inst.implicit_defs.iter().any(|u| flag_units.contains(u))
                || inst.clobbers.iter().any(|u| flag_units.contains(u))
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
            for idx in remove_indices {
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
        collect_vreg_use_counts_into(function, &mut use_counts);
        flags_live_on_entry = compute_flags_live_on_entry(&function.blocks, flag_units);
    }
    let mut fallthrough_pred_counts: StampMap<usize> = StampMap::new();
    let mut fallthrough_next: StampMap<SelectedBlockId> = StampMap::new();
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
            invert_branch: bool,
        },
        LessThan {
            signed: bool,
            swap_cmp_operands: bool,
            bump_imm: Option<u64>,
            invert_branch: bool,
        },
    }

    let can_invert_fallthrough = |block_id: SelectedBlockId,
                                  old_nonzero: SelectedBlockId,
                                  old_zero: SelectedBlockId,
                                  fallthrough_pred_counts: &StampMap<usize>,
                                  fallthrough_next: &StampMap<SelectedBlockId>,
                                  fallthrough_next_count: usize|
     -> bool {
        if old_nonzero == entry_block
            || old_nonzero == block_id
            || old_nonzero == old_zero
            || fallthrough_pred_counts
                .get(old_nonzero.0)
                .copied()
                .unwrap_or(0)
                != 0
        {
            return false;
        }
        let mut cursor = Some(old_nonzero);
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
            || !flags_dead_into_successors(&block.terminator, &flags_live_on_entry)
        {
            continue;
        }
        while matches!(
            block.terminator,
            SelectedTerminator::ConditionalBranch { .. }
        ) {
            let n = block.instructions.len();
            let (mut true_is_when_zero, mut cur_vreg, mut cursor, from_branch_if_zero) =
                match &block.terminator {
                    SelectedTerminator::ConditionalBranch { instruction, .. }
                        if instruction.kind == SelectedInstructionKind::BranchIfNonZeroI64
                            && instruction.operands.len() == 1
                            && instruction.operands[0].access == RegisterOperandAccess::Use
                            && instruction.operands[0].fixed_view.is_none()
                            && instruction.operands[0].tied_to.is_none()
                            && !instruction.operands[0].early_clobber
                            && cond_branch_row.is_some()
                            && n >= 2 =>
                    {
                        (false, instruction.operands[0].virtual_register, n, true)
                    }
                    SelectedTerminator::ConditionalBranch { instruction, .. }
                        if instruction.kind
                            == SelectedInstructionKind::ConditionalBranchNonZero
                            && n >= 3 =>
                    {
                        let cmp_final = &block.instructions[n - 1];
                        #[allow(clippy::wildcard_enum_match_arm)]
                        // Targeted boolean-compare peephole; non-compare instructions abort the fold.
                        let tiwz = match cmp_final.kind {
                            SelectedInstructionKind::CompareI64Zero
                                if cmp_final.operands.len() == 1 =>
                            {
                                false
                            }
                            SelectedInstructionKind::CompareI64Immediate { immediate }
                                if cmp_final.operands.len() == 1
                                    && matches!(
                                        immediate,
                                        IntegerValue::Unsigned(1) | IntegerValue::Signed(1)
                                    ) =>
                            {
                                true
                            }
                            _ => break,
                        };
                        if !cmp_final.provenance.edges.is_empty()
                            || cmp_final.provenance.has_any_obligations()
                            || !cmp_final.provenance.work_settles_only_claimed_sites()
                            || origin_index.has_any(cmp_final.id)
                            || (has_mem_accesses && mem_access_insts.contains(cmp_final.id.0))
                            || !has_unpinned_operands(cmp_final)
                        {
                            break;
                        }
                        (tiwz, cmp_final.operands[0].virtual_register, n - 1, false)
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
                    || !cset_not.provenance.edges.is_empty()
                    || cset_not.provenance.has_any_obligations()
                    || !cset_not.provenance.work_settles_only_claimed_sites()
                    || !cmp_not.provenance.edges.is_empty()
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
                    || !prev_cset.provenance.edges.is_empty()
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
            let cmp_base = &block.instructions[cursor - 2];
            let cset_base = &block.instructions[cursor - 1];
            if !is_scalar_compare(&cmp_base.kind)
                || !is_materialize_boolean(&cset_base.kind)
                || cset_base.operands.len() != 1
                || cset_base.operands[0].virtual_register != cur_vreg
                || use_counts.get(cur_vreg.0).copied().unwrap_or(0) != 1
                || is_multi_def(cur_vreg)
                || !cset_base.provenance.edges.is_empty()
                || cset_base.provenance.has_any_obligations()
                || !cset_base.provenance.work_settles_only_claimed_sites()
                || !cmp_base.provenance.work_settles_only_claimed_sites()
                || origin_index.has_other(cset_base.id, cur_vreg)
                || (has_mem_accesses && mem_access_insts.contains(cset_base.id.0))
                || !has_unpinned_operands(cset_base)
            {
                break;
            }

            let SelectedTerminator::ConditionalBranch {
                when_nonzero,
                when_zero,
                ..
            } = &block.terminator
            else {
                unreachable!()
            };
            let can_change_to_less_than = when_nonzero.role
                != SelectedSuccessorRole::CaseDispatchContinuation
                && when_zero.role != SelectedSuccessorRole::CaseDispatchContinuation;
            let can_invert = can_invert_fallthrough(
                block.id,
                when_nonzero.block,
                when_zero.block,
                &fallthrough_pred_counts,
                &fallthrough_next,
                fallthrough_next_count,
            );

            #[allow(clippy::wildcard_enum_match_arm)]
            // Outer check ensures `is_materialize_boolean(&cset_base.kind)`; unmatched kinds return None.
            let plan = match cset_base.kind {
                SelectedInstructionKind::MaterializeBooleanEqual => {
                    if true_is_when_zero {
                        Some(BooleanBranchFoldPlan::KeepEqual {
                            invert_branch: false,
                        })
                    } else if can_invert {
                        Some(BooleanBranchFoldPlan::KeepEqual {
                            invert_branch: true,
                        })
                    } else {
                        None
                    }
                }
                SelectedInstructionKind::MaterializeBooleanNotEqual => {
                    if !true_is_when_zero {
                        Some(BooleanBranchFoldPlan::KeepEqual {
                            invert_branch: false,
                        })
                    } else if can_invert {
                        Some(BooleanBranchFoldPlan::KeepEqual {
                            invert_branch: true,
                        })
                    } else {
                        None
                    }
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
                        && let Some(imm) = integer_value_to_u64(immediate)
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

            let removed_tail: Vec<_> = block.instructions.drain((cursor - 1)..).collect();
            let cmp_inst = block.instructions.last_mut().unwrap();
            for inst in removed_tail {
                merge_provenance_into(&mut cmp_inst.provenance, inst.provenance);
            }

            let SelectedTerminator::ConditionalBranch {
                mut instruction,
                mut when_nonzero,
                mut when_zero,
            } = block.terminator.clone()
            else {
                unreachable!()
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
                BooleanBranchFoldPlan::KeepEqual { invert_branch } => invert_branch,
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
                            immediate: IntegerValue::Unsigned(u128::from(new_imm)),
                        };
                    }
                    invert_branch
                }
            };
            if invert_branch {
                if let Some(count) = fallthrough_pred_counts.get_mut(when_zero.block.0) {
                    *count = count.saturating_sub(1);
                }
                std::mem::swap(&mut when_nonzero, &mut when_zero);
                *fallthrough_pred_counts.get_or_insert_with(when_zero.block.0, || 0) += 1;
                if !fallthrough_next.contains_key(block.id.0) {
                    fallthrough_next_count += 1;
                }
                fallthrough_next.insert(block.id.0, when_zero.block);
            }
            block.terminator = match plan {
                BooleanBranchFoldPlan::KeepEqual { .. } => SelectedTerminator::ConditionalBranch {
                    instruction,
                    when_nonzero,
                    when_zero,
                },
                BooleanBranchFoldPlan::LessThan { signed: true, .. } => {
                    instruction.kind = SelectedInstructionKind::ConditionalBranchI64LessThan;
                    SelectedTerminator::ConditionalBranchI64LessThan {
                        instruction,
                        when_less: when_nonzero,
                        when_not_less: when_zero,
                    }
                }
                BooleanBranchFoldPlan::LessThan { signed: false, .. } => {
                    instruction.kind = SelectedInstructionKind::ConditionalBranchU64LessThan;
                    SelectedTerminator::ConditionalBranchU64LessThan {
                        instruction,
                        when_less: when_nonzero,
                        when_not_less: when_zero,
                    }
                }
            };
            changed = true;
        }
    }

    changed
}

fn collect_const_u64_into(
    function: &SelectedFunction,
    is_multi_def: impl Fn(VirtualRegisterId) -> bool,
    table: &mut StampMap<usize>,
) {
    table.clear();
    table.prepare_len(function.virtual_registers.len());
    for block in &function.blocks {
        for inst in &block.instructions {
            if let SelectedInstructionKind::MaterializeI64 { value } = inst.kind
                && inst.operands.len() == 1
                && let v = inst.operands[0].virtual_register
                && !is_multi_def(v)
                && let Some(val) = integer_value_to_u64(value)
                && let Ok(len) = usize::try_from(val)
            {
                table.insert(v.0, len);
            }
        }
    }
}

#[inline]
fn bitset_set_range(words: &mut [u64], start: usize, end: usize) {
    if start >= end {
        return;
    }
    let first_word = start / 64;
    let last_word = (end - 1) / 64;
    let first_mask = !0u64 << (start % 64);
    let last_bits = end % 64;
    let last_mask = if last_bits == 0 {
        !0u64
    } else {
        (1u64 << last_bits) - 1
    };
    if first_word == last_word {
        words[first_word] |= first_mask & last_mask;
    } else {
        words[first_word] |= first_mask;
        words[first_word + 1..last_word].fill(!0u64);
        words[last_word] |= last_mask;
    }
}

#[inline]
fn bitset_clear_range(words: &mut [u64], start: usize, end: usize) {
    if start >= end {
        return;
    }
    let first_word = start / 64;
    let last_word = (end - 1) / 64;
    let first_mask = !0u64 << (start % 64);
    let last_bits = end % 64;
    let last_mask = if last_bits == 0 {
        !0u64
    } else {
        (1u64 << last_bits) - 1
    };
    if first_word == last_word {
        words[first_word] &= !(first_mask & last_mask);
    } else {
        words[first_word] &= !first_mask;
        words[first_word + 1..last_word].fill(0u64);
        words[last_word] &= !last_mask;
    }
}

#[inline]
fn bitset_any_in_range(words: &[u64], start: usize, end: usize) -> bool {
    if start >= end {
        return false;
    }
    let first_word = start / 64;
    let last_word = (end - 1) / 64;
    let first_mask = !0u64 << (start % 64);
    let last_bits = end % 64;
    let last_mask = if last_bits == 0 {
        !0u64
    } else {
        (1u64 << last_bits) - 1
    };
    if first_word == last_word {
        (words[first_word] & first_mask & last_mask) != 0
    } else {
        (words[first_word] & first_mask) != 0
            || words[first_word + 1..last_word].iter().any(|&w| w != 0)
            || (words[last_word] & last_mask) != 0
    }
}

fn is_obligation_memory_role(role: &SelectedMemoryAccessRole) -> bool {
    matches!(
        role,
        SelectedMemoryAccessRole::ReadByteSpan { .. }
            | SelectedMemoryAccessRole::WriteByteSpan { .. }
            | SelectedMemoryAccessRole::WriteByteSequence { .. }
            | SelectedMemoryAccessRole::ReadByteSequence { .. }
            | SelectedMemoryAccessRole::WriteIndexedPrimitive { .. }
            | SelectedMemoryAccessRole::WriteIndexedStructural { .. }
            | SelectedMemoryAccessRole::ReadIndexedPrimitive { .. }
            | SelectedMemoryAccessRole::ReadElementView { .. }
            | SelectedMemoryAccessRole::WriteElementView { .. }
    )
}

fn can_transfer_work_between(
    insts: &[SelectedInstruction],
    src_pos: usize,
    dst_pos: usize,
) -> bool {
    if src_pos == dst_pos {
        return true;
    }
    let range = if src_pos < dst_pos {
        (src_pos + 1)..dst_pos
    } else {
        dst_pos..src_pos
    };
    for mid in &insts[range] {
        if mid.kind.is_call_or_barrier()
            || mid.kind.effect().may_trap
            || mid.provenance.has_any_obligations()
        {
            return false;
        }
    }
    true
}

#[derive(Default)]
struct DseScratch {
    active_slot_index: SlotMap<usize>,
    candidate_slots: Vec<(LocalStorageSlotId, usize)>,
    slot_has_store: Vec<bool>,
    slot_endpoints_flat: Vec<(usize, usize)>,
    flat_endpoints: Vec<usize>,
    slot_base: SlotMap<CompressedSlotLayout>,
    succ_offsets: Vec<usize>,
    succ_targets: Vec<usize>,
    id_to_idx: StampMap<usize>,
}

#[derive(Clone, Copy)]
struct CompressedSlotLayout {
    bit_base: usize,
    bit_len: usize,
    byte_size: usize,
    endpoints_start: usize,
    endpoints_len: usize,
}

#[cfg(test)]
pub(super) fn eliminate_dead_local_stores_cfg(
    function: &mut SelectedFunction,
    slot_sizes: &SlotMap<usize>,
    local_slots: &FlatSet<LocalStorageSlotId>,
    frame_slot_ptr: &StampMap<(FrameStorageSlotId, u32)>,
    structural_edge_read_slots: &FlatMap<usize, FlatSet<LocalStorageSlotId>>,
    const_u64: &StampMap<usize>,
    protected_origin_insts: &StampSet,
) -> bool {
    let mut scratch = DseScratch::default();
    eliminate_dead_local_stores_cfg_with_scratch(
        function,
        slot_sizes,
        local_slots,
        frame_slot_ptr,
        structural_edge_read_slots,
        const_u64,
        protected_origin_insts,
        &mut scratch,
    )
}

#[allow(clippy::too_many_arguments)]
fn eliminate_dead_local_stores_cfg_with_scratch(
    function: &mut SelectedFunction,
    slot_sizes: &SlotMap<usize>,
    local_slots: &FlatSet<LocalStorageSlotId>,
    frame_slot_ptr: &StampMap<(FrameStorageSlotId, u32)>,
    structural_edge_read_slots: &FlatMap<usize, FlatSet<LocalStorageSlotId>>,
    const_u64: &StampMap<usize>,
    protected_origin_insts: &StampSet,
    dse_scratch: &mut DseScratch,
) -> bool {
    if local_slots.is_empty() || function.blocks.is_empty() {
        return false;
    }
    let slot_ptr = |v: VirtualRegisterId| frame_slot_ptr.get(v.0).copied();
    let const_len = |v: VirtualRegisterId| const_u64.get(v.0).copied();
    let is_protected = |id: SelectedInstructionId| protected_origin_insts.contains(id.0);

    let active_slot_index = &mut dse_scratch.active_slot_index;
    active_slot_index.clear();
    let candidate_slots = &mut dse_scratch.candidate_slots;
    candidate_slots.clear();
    for &s in local_slots {
        let sz = slot_sizes.get(&s).copied().unwrap_or(0);
        if sz > 0 {
            let idx = candidate_slots.len();
            active_slot_index.insert(s, idx);
            candidate_slots.push((s, sz));
        }
    }
    if candidate_slots.is_empty() {
        return false;
    }
    let slot_has_store = &mut dse_scratch.slot_has_store;
    slot_has_store.clear();
    slot_has_store.resize(candidate_slots.len(), false);
    let slot_endpoints_flat = &mut dse_scratch.slot_endpoints_flat;
    slot_endpoints_flat.clear();
    let mut record_interval = |slot_idx: usize, lo: usize, hi: usize| {
        slot_endpoints_flat.push((slot_idx, lo));
        slot_endpoints_flat.push((slot_idx, hi));
    };
    let mut any_store_candidate = false;
    for block in &function.blocks {
        for inst in &block.instructions {
            if inst.kind == SelectedInstructionKind::ZeroBytes && inst.operands.len() == 3 {
                if let Some((FrameStorageSlotId::Local(s), off)) =
                    slot_ptr(inst.operands[0].virtual_register)
                    && let Some(&slot_idx) = active_slot_index.get(&s)
                    && let Some(len) = const_len(inst.operands[1].virtual_register)
                {
                    let sz = candidate_slots[slot_idx].1;
                    let start = off as usize;
                    if len > 0 && start.checked_add(len).is_some_and(|end| end <= sz) {
                        slot_has_store[slot_idx] = true;
                        any_store_candidate = true;
                        record_interval(slot_idx, start, start + len);
                    }
                }
                continue;
            }
            if let Some((slot, writes, byte_offset, width)) = direct_frame_access(&inst.kind) {
                if let FrameStorageSlotId::Local(s) = slot
                    && let Some(&slot_idx) = active_slot_index.get(&s)
                {
                    let sz = candidate_slots[slot_idx].1;
                    let off = byte_offset as usize;
                    if let Some(end) = off.checked_add(width)
                        && end <= sz
                    {
                        if writes {
                            slot_has_store[slot_idx] = true;
                            any_store_candidate = true;
                        }
                        record_interval(slot_idx, off, end);
                    }
                }
                continue;
            }
            if let Some((writes, byte_offset, width)) = pointer_access(&inst.kind) {
                if let Some((FrameStorageSlotId::Local(s), off)) = inst
                    .operands
                    .first()
                    .and_then(|o| slot_ptr(o.virtual_register))
                    && let Some(&slot_idx) = active_slot_index.get(&s)
                {
                    let sz = candidate_slots[slot_idx].1;
                    if let Some(total_off) = (off as usize).checked_add(byte_offset as usize)
                        && let Some(end) = total_off.checked_add(width)
                        && end <= sz
                    {
                        if writes {
                            slot_has_store[slot_idx] = true;
                            any_store_candidate = true;
                        }
                        record_interval(slot_idx, total_off, end);
                    }
                }
                continue;
            }
            if let Some(spec) = packed_op_spec(&inst.kind) {
                if let Some((FrameStorageSlotId::Local(s), off)) = inst
                    .operands
                    .get(spec.in_count)
                    .and_then(|o| slot_ptr(o.virtual_register))
                    && let Some(&slot_idx) = active_slot_index.get(&s)
                {
                    let sz = candidate_slots[slot_idx].1;
                    let total_off = off as usize;
                    let w = spec.out_bytes as usize;
                    if let Some(end) = total_off.checked_add(w)
                        && end <= sz
                    {
                        record_interval(slot_idx, total_off, end);
                    }
                }
                for (i, &width) in spec.in_widths.iter().take(spec.in_count).enumerate() {
                    if let Some((FrameStorageSlotId::Local(s), off)) = inst
                        .operands
                        .get(i)
                        .and_then(|o| slot_ptr(o.virtual_register))
                        && let Some(&slot_idx) = active_slot_index.get(&s)
                    {
                        let sz = candidate_slots[slot_idx].1;
                        let total_off = off as usize;
                        let w = width as usize;
                        if let Some(end) = total_off.checked_add(w)
                            && end <= sz
                        {
                            record_interval(slot_idx, total_off, end);
                        }
                    }
                }
            }
        }
    }
    if !any_store_candidate {
        return false;
    }

    for (slot_idx, &(_, sz)) in candidate_slots.iter().enumerate() {
        if slot_has_store[slot_idx] {
            slot_endpoints_flat.push((slot_idx, 0));
            slot_endpoints_flat.push((slot_idx, sz));
        }
    }
    slot_endpoints_flat.sort_unstable();
    slot_endpoints_flat.dedup();

    let slot_base = &mut dse_scratch.slot_base;
    slot_base.clear();
    let flat_endpoints = &mut dse_scratch.flat_endpoints;
    flat_endpoints.clear();
    let mut total_bits = 0usize;
    let mut cursor = 0usize;
    while cursor < slot_endpoints_flat.len() {
        let slot_idx = slot_endpoints_flat[cursor].0;
        let endpoints_start = flat_endpoints.len();
        while cursor < slot_endpoints_flat.len() && slot_endpoints_flat[cursor].0 == slot_idx {
            flat_endpoints.push(slot_endpoints_flat[cursor].1);
            cursor += 1;
        }
        if !slot_has_store[slot_idx] {
            flat_endpoints.truncate(endpoints_start);
            continue;
        }
        let (s, sz) = candidate_slots[slot_idx];
        let endpoints_len = flat_endpoints.len() - endpoints_start;
        let bit_len = endpoints_len.saturating_sub(1);
        if bit_len == 0 {
            flat_endpoints.truncate(endpoints_start);
            continue;
        }
        slot_base.insert(
            s,
            CompressedSlotLayout {
                bit_base: total_bits,
                bit_len,
                byte_size: sz,
                endpoints_start,
                endpoints_len,
            },
        );
        total_bits += bit_len;
    }
    if total_bits == 0 {
        return false;
    }

    let bit_range_for = |layout: CompressedSlotLayout, lo: usize, hi: usize| -> (usize, usize) {
        if lo == 0 && hi == layout.byte_size {
            return (layout.bit_base, layout.bit_base + layout.bit_len);
        }
        let eps =
            &flat_endpoints[layout.endpoints_start..layout.endpoints_start + layout.endpoints_len];
        let lo_idx = eps
            .binary_search(&lo)
            .expect("recorded interval start endpoint");
        let hi_idx = eps
            .binary_search(&hi)
            .expect("recorded interval end endpoint");
        (layout.bit_base + lo_idx, layout.bit_base + hi_idx)
    };

    let n = function.blocks.len();
    let words = total_bits.div_ceil(64);
    let succ_offsets = &mut dse_scratch.succ_offsets;
    succ_offsets.clear();
    let succ_targets = &mut dse_scratch.succ_targets;
    succ_targets.clear();
    if n == 1 {
        let single_id = function.blocks[0].id;
        succ_offsets.push(0);
        for e in terminator_successors(&function.blocks[0].terminator) {
            if e.block == single_id {
                succ_targets.push(0);
            }
        }
        succ_offsets.push(succ_targets.len());
    } else {
        let id_to_idx = &mut dse_scratch.id_to_idx;
        id_to_idx.clear();
        for (i, b) in function.blocks.iter().enumerate() {
            id_to_idx.insert(b.id.0, i);
        }
        // Flat CSR successor indices (2 Vecs instead of `n` heap Vecs).
        for b in &function.blocks {
            succ_offsets.push(succ_targets.len());
            for e in terminator_successors(&b.terminator) {
                if let Some(&target) = id_to_idx.get(e.block.0) {
                    succ_targets.push(target);
                }
            }
        }
        succ_offsets.push(succ_targets.len());
    }

    let zero_bytes_range =
        |inst: &SelectedInstruction| -> Option<(LocalStorageSlotId, usize, usize)> {
            if inst.kind != SelectedInstructionKind::ZeroBytes || inst.operands.len() != 3 {
                return None;
            }
            let (FrameStorageSlotId::Local(s), off) = slot_ptr(inst.operands[0].virtual_register)?
            else {
                return None;
            };
            let layout = *slot_base.get(&s)?;
            let len = const_len(inst.operands[1].virtual_register)?;
            let start = off as usize;
            (len > 0
                && start
                    .checked_add(len)
                    .is_some_and(|end| end <= layout.byte_size))
            .then_some((s, start, len))
        };

    // Applies an instruction's backward byte effect to `gen` and optionally
    // `not_kill` (`Some` during one-time per-block summarization; `None` during
    // the final per-block dead-store walk over `cur`).
    let apply_inst_backward_bits =
        |inst: &SelectedInstruction, gen_bits: &mut [u64], mut not_kill: Option<&mut [u64]>| {
            let mut apply_bit_range = |bit_lo: usize, bit_hi: usize, is_live: bool| {
                if is_live {
                    bitset_set_range(gen_bits, bit_lo, bit_hi);
                } else {
                    bitset_clear_range(gen_bits, bit_lo, bit_hi);
                }
                if let Some(nk) = not_kill.as_deref_mut() {
                    bitset_clear_range(nk, bit_lo, bit_hi);
                }
            };
            if let Some((s, off, len)) = zero_bytes_range(inst) {
                let layout = slot_base[&s];
                let (bit_lo, bit_hi) = bit_range_for(layout, off, off + len);
                apply_bit_range(bit_lo, bit_hi, false);
                return;
            }
            if let Some((slot, writes, byte_offset, width)) = direct_frame_access(&inst.kind) {
                if let FrameStorageSlotId::Local(s) = slot
                    && let Some(&layout) = slot_base.get(&s)
                {
                    let off = byte_offset as usize;
                    if let Some(end) = off.checked_add(width)
                        && end <= layout.byte_size
                    {
                        let (bit_lo, bit_hi) = bit_range_for(layout, off, end);
                        apply_bit_range(bit_lo, bit_hi, !writes);
                    } else {
                        apply_bit_range(layout.bit_base, layout.bit_base + layout.bit_len, true);
                    }
                }
                return;
            }
            if let Some((writes, byte_offset, width)) = pointer_access(&inst.kind) {
                if let Some((FrameStorageSlotId::Local(s), off)) = inst
                    .operands
                    .first()
                    .and_then(|o| slot_ptr(o.virtual_register))
                    && let Some(&layout) = slot_base.get(&s)
                {
                    if let Some(total_off) = (off as usize).checked_add(byte_offset as usize)
                        && let Some(end) = total_off.checked_add(width)
                        && end <= layout.byte_size
                    {
                        let (bit_lo, bit_hi) = bit_range_for(layout, total_off, end);
                        apply_bit_range(bit_lo, bit_hi, !writes);
                    } else {
                        apply_bit_range(layout.bit_base, layout.bit_base + layout.bit_len, true);
                    }
                }
                for op in inst.operands.iter().skip(1) {
                    if !matches!(op.access, RegisterOperandAccess::Def)
                        && let Some((FrameStorageSlotId::Local(s), _)) =
                            slot_ptr(op.virtual_register)
                        && let Some(&layout) = slot_base.get(&s)
                    {
                        apply_bit_range(layout.bit_base, layout.bit_base + layout.bit_len, true);
                    }
                }
                return;
            }
            if let Some(spec) = packed_op_spec(&inst.kind) {
                if let Some((FrameStorageSlotId::Local(s), off)) = inst
                    .operands
                    .get(spec.in_count)
                    .and_then(|o| slot_ptr(o.virtual_register))
                    && let Some(&layout) = slot_base.get(&s)
                {
                    let total_off = off as usize;
                    let w = spec.out_bytes as usize;
                    if let Some(end) = total_off.checked_add(w)
                        && end <= layout.byte_size
                    {
                        let (bit_lo, bit_hi) = bit_range_for(layout, total_off, end);
                        apply_bit_range(bit_lo, bit_hi, false);
                    }
                }
                for (i, &width) in spec.in_widths.iter().take(spec.in_count).enumerate() {
                    if let Some((FrameStorageSlotId::Local(s), off)) = inst
                        .operands
                        .get(i)
                        .and_then(|o| slot_ptr(o.virtual_register))
                        && let Some(&layout) = slot_base.get(&s)
                    {
                        let total_off = off as usize;
                        let w = width as usize;
                        if let Some(end) = total_off.checked_add(w)
                            && end <= layout.byte_size
                        {
                            let (bit_lo, bit_hi) = bit_range_for(layout, total_off, end);
                            apply_bit_range(bit_lo, bit_hi, true);
                        } else {
                            apply_bit_range(
                                layout.bit_base,
                                layout.bit_base + layout.bit_len,
                                true,
                            );
                        }
                    }
                }
                return;
            }
            if !matches!(
                inst.kind,
                SelectedInstructionKind::CopyI64
                    | SelectedInstructionKind::AddressOffset { .. }
                    | SelectedInstructionKind::FrameAddress { .. }
            ) {
                for op in &inst.operands {
                    if !matches!(op.access, RegisterOperandAccess::Def)
                        && let Some((FrameStorageSlotId::Local(s), _)) =
                            slot_ptr(op.virtual_register)
                        && let Some(&layout) = slot_base.get(&s)
                    {
                        apply_bit_range(layout.bit_base, layout.bit_base + layout.bit_len, true);
                    }
                }
            }
        };

    let mut live_out = vec![0u64; n * words];
    let mut cur = vec![0u64; words];

    if n == 1 && succ_targets.is_empty() {
        if let Some(read_slots) = structural_edge_read_slots.get(&0) {
            for s in read_slots {
                if let Some(&layout) = slot_base.get(s) {
                    bitset_set_range(
                        &mut live_out,
                        layout.bit_base,
                        layout.bit_base + layout.bit_len,
                    );
                }
            }
        }
    } else {
        // Summarize each block's gen/not-kill bitsets once before the CFG fixpoint.
        let mut block_gen = vec![0u64; n * words];
        let mut block_not_kill = vec![!0u64; n * words];
        let mut block_edge_reads = vec![0u64; n * words];
        for b_idx in 0..n {
            let range = b_idx * words..(b_idx + 1) * words;
            if let Some(read_slots) = structural_edge_read_slots.get(&b_idx) {
                let edge_row = &mut block_edge_reads[range.clone()];
                for s in read_slots {
                    if let Some(&layout) = slot_base.get(s) {
                        bitset_set_range(
                            edge_row,
                            layout.bit_base,
                            layout.bit_base + layout.bit_len,
                        );
                    }
                }
            }
            let gen_row = &mut block_gen[range.clone()];
            let nk_row = &mut block_not_kill[range];
            for inst in function.blocks[b_idx].instructions.iter().rev() {
                apply_inst_backward_bits(inst, gen_row, Some(nk_row));
            }
        }

        let mut live_in = vec![0u64; n * words];
        solve_dead_store_liveness_worklist(
            n,
            words,
            succ_offsets,
            succ_targets,
            &block_edge_reads,
            &block_gen,
            &block_not_kill,
            &mut live_in,
            &mut live_out,
            &mut cur,
        );
    }

    let (has_settlements, settled_blocks) = collect_settled_blocks(function);
    let mut obligation_mem_insts = StampSet::new();
    for access in &function.memory_accesses {
        if is_obligation_memory_role(&access.role) {
            obligation_mem_insts.insert(access.instruction.0);
        }
    }
    let protected_foreign_ops = if function.normalized_foreign_calls.is_empty() {
        Vec::new()
    } else {
        collect_protected_foreign_ops(function)
    };
    let mut any_removed = false;
    let mut removed: Vec<bool> = Vec::new();
    for b_idx in 0..n {
        if has_settlements && settled_blocks.contains(function.blocks[b_idx].id.0) {
            continue;
        }
        let can_transfer_to_term = !matches!(
            function.blocks[b_idx].terminator,
            SelectedTerminator::OperationInvokeNoNormal { .. }
                | SelectedTerminator::OperationTrap { .. }
        ) && !terminator_successors(&function.blocks[b_idx].terminator)
            .iter()
            .any(|s| matches!(s.role, SelectedSuccessorRole::OperationContinuation { .. }));
        let can_transfer_edges_to_term = can_transfer_to_term
            && matches!(
                function.blocks[b_idx].origin,
                SelectedBlockOrigin::EdgeTransfer { .. }
            )
            && matches!(
                function.blocks[b_idx].terminator,
                SelectedTerminator::Jump { .. }
            );
        let host_pos = if can_transfer_to_term {
            None
        } else {
            function.blocks[b_idx]
                .instructions
                .iter()
                .rposition(|inst| {
                    is_provenance_transfer_host(inst)
                        && inst.kind != SelectedInstructionKind::ZeroBytes
                        && !matches!(
                            direct_frame_access(&inst.kind),
                            Some((FrameStorageSlotId::Local(_), true, ..))
                        )
                        && !pointer_access(&inst.kind).is_some_and(|(writes, ..)| writes)
                })
        };
        let can_transfer_work = can_transfer_to_term || host_pos.is_some();
        let target_work_claim_ok = if can_transfer_to_term {
            terminator_instruction(&function.blocks[b_idx].terminator)
                .provenance
                .work_settles_only_claimed_sites()
        } else if let Some(h_pos) = host_pos {
            function.blocks[b_idx].instructions[h_pos]
                .provenance
                .work_settles_only_claimed_sites()
        } else {
            false
        };
        let insts = &mut function.blocks[b_idx].instructions;
        let dst_pos = if can_transfer_to_term {
            insts.len()
        } else {
            host_pos.unwrap_or(insts.len())
        };
        cur.copy_from_slice(&live_out[b_idx * words..(b_idx + 1) * words]);
        removed.clear();
        removed.resize(insts.len(), false);

        for (idx, inst) in insts.iter().enumerate().rev() {
            let write_loc = match direct_frame_access(&inst.kind) {
                Some((FrameStorageSlotId::Local(s), true, byte_offset, width))
                    if slot_base.contains_key(&s) =>
                {
                    Some((s, byte_offset as usize, width))
                }
                _ => {
                    if let Some((s, off, len)) = zero_bytes_range(inst) {
                        Some((s, off, len))
                    } else if let Some((true, byte_offset, width)) = pointer_access(&inst.kind)
                        && let Some((FrameStorageSlotId::Local(s), off)) = inst
                            .operands
                            .first()
                            .and_then(|o| slot_ptr(o.virtual_register))
                        && slot_base.contains_key(&s)
                        && let Some(total_off) = (off as usize).checked_add(byte_offset as usize)
                    {
                        Some((s, total_off, width))
                    } else {
                        None
                    }
                }
            };
            if let Some((s, off, width)) = write_loc {
                let layout = slot_base[&s];
                if let Some(end) = off.checked_add(width)
                    && end <= layout.byte_size
                {
                    let (bit_lo, bit_hi) = bit_range_for(layout, off, end);
                    let work_ok = inst.provenance.work.is_empty()
                        || (can_transfer_work
                            && target_work_claim_ok
                            && inst.provenance.work_settles_only_claimed_sites()
                            && can_transfer_work_between(insts, idx, dst_pos));
                    let prov_ok = is_pure_provenance(&inst.provenance)
                        || (can_transfer_work
                            && work_ok
                            && !inst.provenance.has_any_obligations()
                            && (inst.provenance.edges.is_empty() || can_transfer_edges_to_term));
                    if !bitset_any_in_range(&cur, bit_lo, bit_hi)
                        && prov_ok
                        && inst.implicit_defs.is_empty()
                        && !is_protected(inst.id)
                        && !obligation_mem_insts.contains(inst.id.0)
                        && !has_protected_foreign_op(inst, &protected_foreign_ops)
                    {
                        removed[idx] = true;
                        continue;
                    }
                }
            }
            apply_inst_backward_bits(inst, &mut cur, None);
        }

        if removed.iter().any(|&r| r) {
            any_removed = true;
            let mut transferred_provs: Vec<SelectedInstructionProvenance> = Vec::new();
            let mut keep = Vec::with_capacity(insts.len());
            for (idx, inst) in std::mem::take(insts).into_iter().enumerate() {
                if removed[idx] {
                    if !is_pure_provenance(&inst.provenance) {
                        transferred_provs.push(inst.provenance);
                    }
                } else {
                    keep.push(inst);
                }
            }
            *insts = keep;
            if !transferred_provs.is_empty() {
                if can_transfer_to_term {
                    let tp = term_prov_mut(&mut function.blocks[b_idx].terminator);
                    merge_transfers(tp, transferred_provs);
                } else if let Some(host) = insts
                    .iter_mut()
                    .rev()
                    .find(|inst| is_provenance_transfer_host(inst))
                {
                    merge_transfers(&mut host.provenance, transferred_provs);
                }
            }
        }
    }
    any_removed
}

fn intervals_cover_range(intervals: &[(usize, usize)], start: usize, end: usize) -> bool {
    if start >= end || intervals.is_empty() {
        return false;
    }
    // Allocation-free frontier expansion for small interval sets (backported from cleanup.omg).
    if intervals.len() <= 16 {
        let mut covered = start;
        loop {
            let mut next_covered = covered;
            for &(lo, hi) in intervals {
                if lo <= next_covered && hi > next_covered {
                    next_covered = hi;
                    if next_covered >= end {
                        return true;
                    }
                }
            }
            if next_covered == covered {
                return false;
            }
            covered = next_covered;
        }
    }
    let mut clipped: Vec<(usize, usize)> = intervals
        .iter()
        .filter_map(|&(lo, hi)| {
            if hi <= start || lo >= end {
                None
            } else {
                Some((lo.max(start), hi.min(end)))
            }
        })
        .collect();
    if clipped.is_empty() {
        return false;
    }
    if !clipped.is_sorted() {
        clipped.sort_unstable();
    }
    let mut covered = start;
    for (lo, hi) in clipped {
        if lo > covered {
            return false;
        }
        covered = covered.max(hi);
        if covered >= end {
            return true;
        }
    }
    covered >= end
}

/// Sound, conservative entry-block dead-store elision for local structural/inlined
/// slots (including slots that later escape to a call or return): before a slot's
/// address first escapes in a predecessor-free entry block and before any intervening
/// read, call, or barrier, any store (`ZeroBytes`, `PackedStore128`, `Store`,
/// `Store64`, `PackedStore128Frame`, etc.) whose entire byte range is unconditionally
/// overwritten by subsequent stores in the same entry block is dead and removed.
pub(super) fn eliminate_entry_block_dead_zero_init(
    function: &mut SelectedFunction,
    slot_sizes: &SlotMap<usize>,
    frame_slot_ptr: &StampMap<(FrameStorageSlotId, u32)>,
    is_multi_def: impl Fn(VirtualRegisterId) -> bool,
    const_u64: &StampMap<usize>,
    protected_origin_insts: &StampSet,
) -> bool {
    if slot_sizes.is_empty() {
        return false;
    }
    let slot_ptr = |v: VirtualRegisterId| frame_slot_ptr.get(v.0).copied();
    let const_len = |v: VirtualRegisterId| const_u64.get(v.0).copied();
    let is_protected = |id: SelectedInstructionId| protected_origin_insts.contains(id.0);
    let Some(entry_idx) = function
        .blocks
        .iter()
        .position(|b| b.id == function.entry_block)
    else {
        return false;
    };
    let entry_id = function.entry_block;
    let entry_block = &function.blocks[entry_idx];
    if entry_block.instructions.is_empty()
        || function
            .boundary_settlements
            .iter()
            .any(|s| s.block == entry_id)
    {
        return false;
    }
    // Fast entry-block pre-check: this pass can only delete a write in the
    // entry block that is overwritten by a later write in the same entry block
    // to the same `Structural` or `Inlined` local slot. If the entry block does
    // not even contain at least two candidate writes to such slots, skip all
    // whole-function scans and `memory_accesses` indexing.
    let local_slot_of = |slot: FrameStorageSlotId| match slot {
        FrameStorageSlotId::Local(s) => Some(s),
        FrameStorageSlotId::ActivationBase
        | FrameStorageSlotId::Incoming { .. }
        | FrameStorageSlotId::Outgoing(_) => None,
    };
    let mut entry_candidate_writes = 0usize;
    for inst in &entry_block.instructions {
        let local_slot = if inst.kind == SelectedInstructionKind::ZeroBytes
            && inst.operands.len() == 3
        {
            slot_ptr(inst.operands[0].virtual_register).and_then(|(slot, _)| local_slot_of(slot))
        } else if inst.kind == SelectedInstructionKind::CopyBytes && inst.operands.len() == 5 {
            slot_ptr(inst.operands[1].virtual_register).and_then(|(slot, _)| local_slot_of(slot))
        } else if let Some((FrameStorageSlotId::Local(s), true, _, _)) =
            direct_frame_access(&inst.kind)
        {
            Some(s)
        } else if pointer_access(&inst.kind).is_some_and(|(writes, _, _)| writes) {
            inst.operands
                .first()
                .and_then(|o| slot_ptr(o.virtual_register))
                .and_then(|(slot, _)| local_slot_of(slot))
        } else {
            None
        };
        if let Some(s) = local_slot
            && matches!(
                s,
                LocalStorageSlotId::Structural { .. } | LocalStorageSlotId::Inlined { .. }
            )
            && slot_sizes.get(&s).copied().unwrap_or(0) > 0
        {
            entry_candidate_writes += 1;
            if entry_candidate_writes >= 2 {
                break;
            }
        }
    }
    if entry_candidate_writes < 2 {
        return false;
    }
    let entry_has_preds = function.blocks.iter().any(|b| {
        terminator_successors(&b.terminator)
            .into_iter()
            .any(|e| e.block == entry_id)
    });
    if entry_has_preds {
        return false;
    }

    let mut forbidden_slots: FlatSet<LocalStorageSlotId> = FlatSet::new();
    for record in &function.normalized_foreign_calls {
        if let Some((operation, result)) = record
            .call
            .result
            .structural_home()
            .and_then(|home| home.operation_result())
        {
            forbidden_slots.insert(LocalStorageSlotId::Structural {
                operation,
                place: result.place,
            });
        }
    }
    for vreg in &function.virtual_registers {
        if let VirtualRegisterOrigin::SpillAddress { register, .. } = vreg.origin {
            for r in [register, vreg.id] {
                if let Some((FrameStorageSlotId::Local(s), _)) = slot_ptr(r) {
                    forbidden_slots.insert(s);
                }
            }
        }
    }
    // Reject slots that have any malformed/multi-def `FrameAddress` derivation.
    for block in &function.blocks {
        for inst in &block.instructions {
            if let SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(s),
                ..
            } = inst.kind
                && (inst.operands.len() != 1
                    || is_multi_def(inst.operands[0].virtual_register)
                    || slot_ptr(inst.operands[0].virtual_register).is_none())
            {
                forbidden_slots.insert(s);
            }
        }
    }

    let entry_block = &function.blocks[entry_idx];
    let inst_count = entry_block.instructions.len();
    let is_candidate_slot = |s: LocalStorageSlotId| -> bool {
        matches!(
            s,
            LocalStorageSlotId::Structural { .. } | LocalStorageSlotId::Inlined { .. }
        ) && !forbidden_slots.contains(&s)
            && slot_sizes.get(&s).copied().unwrap_or(0) > 0
    };

    let mut entry_inst_ids = StampSet::new();
    for inst in &entry_block.instructions {
        entry_inst_ids.insert(inst.id.0);
    }
    let mut obligation_mem_insts = StampSet::new();
    let mut entry_local_access_slots: FlatMap<SelectedInstructionId, Vec<LocalStorageSlotId>> =
        FlatMap::new();
    for access in &function.memory_accesses {
        if !entry_inst_ids.contains(access.instruction.0) {
            continue;
        }
        if is_obligation_memory_role(&access.role) {
            obligation_mem_insts.insert(access.instruction.0);
        }
        if let SelectedMemoryAccessRole::ReadLocal { slot }
        | SelectedMemoryAccessRole::WriteLocal { slot } = access.role
        {
            entry_local_access_slots
                .entry(access.instruction)
                .or_default()
                .push(slot);
        }
    }
    let protected_foreign_ops = if function.normalized_foreign_calls.is_empty() {
        Vec::new()
    } else {
        collect_protected_foreign_ops(function)
    };

    // Forward scan in the entry block to find each slot's earliest escape point.
    let mut first_escape: SlotMap<usize> = SlotMap::new();
    for (i_pos, inst) in entry_block.instructions.iter().enumerate() {
        let mut is_recognized_entry_access = matches!(
            inst.kind,
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(_),
                ..
            }
        );
        if let Some((FrameStorageSlotId::Local(s), _, byte_offset, width)) =
            direct_frame_access(&inst.kind)
        {
            let in_bounds = slot_sizes.get(&s).copied().is_some_and(|sz| {
                (byte_offset as usize)
                    .checked_add(width)
                    .is_some_and(|end| end <= sz)
            });
            if in_bounds {
                is_recognized_entry_access = true;
            } else {
                first_escape.entry(s).or_insert(i_pos);
            }
        } else if let Some(s) = inst.kind.local_slot()
            && !matches!(inst.kind, SelectedInstructionKind::FrameAddress { .. })
        {
            first_escape.entry(s).or_insert(i_pos);
        }
        let is_tracked_addr_copy = matches!(
            inst.kind,
            SelectedInstructionKind::CopyI64 | SelectedInstructionKind::AddressOffset { .. }
        ) && inst.operands.len() == 2
            && inst.operands[0].access == RegisterOperandAccess::Use
            && inst.operands[1].access == RegisterOperandAccess::Def
            && inst.operands[0].fixed_view.is_none()
            && inst.operands[1].fixed_view.is_none()
            && inst.operands[0].tied_to.is_none()
            && inst.operands[1].tied_to.is_none()
            && !inst.operands[0].early_clobber
            && !inst.operands[1].early_clobber
            && inst.clobbers.is_empty()
            && inst.implicit_defs.is_empty()
            && inst.implicit_uses.is_empty()
            && slot_ptr(inst.operands[1].virtual_register).is_some();
        let is_safe_copy_bytes = inst.kind == SelectedInstructionKind::CopyBytes
            && inst.operands.len() == 5
            && inst.operands[0].access == RegisterOperandAccess::Use
            && inst.operands[1].access == RegisterOperandAccess::Use
            && inst.operands[2].access == RegisterOperandAccess::Use;
        let is_safe_zero_bytes = inst.kind == SelectedInstructionKind::ZeroBytes
            && inst.operands.len() == 3
            && inst.operands[0].access == RegisterOperandAccess::Use
            && inst.operands[1].access == RegisterOperandAccess::Use
            && inst.operands[2].access == RegisterOperandAccess::Def
            && !inst.operands.iter().any(|op| op.early_clobber)
            && inst.implicit_defs.is_empty()
            && inst.implicit_uses.is_empty()
            && slot_ptr(inst.operands[0].virtual_register).is_some_and(|(slot, off)| {
                let FrameStorageSlotId::Local(s) = slot else {
                    return false;
                };
                const_len(inst.operands[1].virtual_register).is_some_and(|len| {
                    len > 0
                        && (off as usize)
                            .checked_add(len)
                            .is_some_and(|end| end <= slot_sizes.get(&s).copied().unwrap_or(0))
                })
            });
        let is_safe_ptr_access = pointer_access(&inst.kind).is_some_and(|(writes, off, width)| {
            let expected_op1 = if writes {
                RegisterOperandAccess::Use
            } else {
                RegisterOperandAccess::Def
            };
            inst.operands.len() == 2
                && inst.operands[0].access == RegisterOperandAccess::Use
                && inst.operands[1].access == expected_op1
                && inst.operands[0].fixed_view.is_none()
                && inst.operands[0].tied_to.is_none()
                && !inst.operands[0].early_clobber
                && !inst.operands[1].early_clobber
                && inst.clobbers.is_empty()
                && inst.implicit_defs.is_empty()
                && slot_ptr(inst.operands[0].virtual_register).is_some_and(|(slot, base_off)| {
                    let FrameStorageSlotId::Local(s) = slot else {
                        return false;
                    };
                    (base_off as usize)
                        .checked_add(off as usize)
                        .and_then(|start| start.checked_add(width))
                        .is_some_and(|end| end <= slot_sizes.get(&s).copied().unwrap_or(0))
                })
        });
        if is_safe_copy_bytes || is_safe_zero_bytes || is_safe_ptr_access {
            is_recognized_entry_access = true;
        }
        if !is_recognized_entry_access && let Some(slots) = entry_local_access_slots.get(&inst.id) {
            for &s in slots {
                first_escape.entry(s).or_insert(i_pos);
            }
        }
        for (op_pos, op) in inst.operands.iter().enumerate() {
            if matches!(op.access, RegisterOperandAccess::Def) {
                continue;
            }
            let Some((FrameStorageSlotId::Local(s), _)) = slot_ptr(op.virtual_register) else {
                continue;
            };
            let safe_pos = if is_tracked_addr_copy {
                op_pos == 0
            } else if is_safe_copy_bytes {
                op_pos == 0 || op_pos == 1
            } else {
                (is_safe_zero_bytes || is_safe_ptr_access) && op_pos == 0
            };
            if !safe_pos {
                first_escape.entry(s).or_insert(i_pos);
            }
        }
    }

    let can_transfer_to_term = !matches!(
        entry_block.terminator,
        SelectedTerminator::OperationInvokeNoNormal { .. }
            | SelectedTerminator::OperationTrap { .. }
    ) && !terminator_successors(&entry_block.terminator)
        .iter()
        .any(|s| matches!(s.role, SelectedSuccessorRole::OperationContinuation { .. }));
    let host_pos = if can_transfer_to_term {
        None
    } else {
        entry_block.instructions.iter().position(|inst| {
            is_provenance_transfer_host(inst)
                && matches!(inst.kind, SelectedInstructionKind::FrameAddress { .. })
        })
    };
    let can_transfer_work = can_transfer_to_term || host_pos.is_some();
    let dst_pos = if can_transfer_to_term {
        inst_count
    } else {
        host_pos.unwrap_or(inst_count)
    };
    let target_work_claim_ok = if can_transfer_to_term {
        terminator_instruction(&entry_block.terminator)
            .provenance
            .work_settles_only_claimed_sites()
    } else if let Some(h_pos) = host_pos {
        entry_block.instructions[h_pos]
            .provenance
            .work_settles_only_claimed_sites()
    } else {
        false
    };

    let mut overwritten: SlotMap<Vec<(usize, usize)>> = SlotMap::new();
    let mut removed = vec![false; inst_count];

    for (i_pos, inst) in entry_block.instructions.iter().enumerate().rev() {
        if inst.kind.effect().call_or_barrier {
            overwritten.clear();
            continue;
        }
        if inst.kind == SelectedInstructionKind::CopyBytes
            && inst.operands.len() == 5
            && inst.operands[0].access == RegisterOperandAccess::Use
            && inst.operands[1].access == RegisterOperandAccess::Use
            && inst.operands[2].access == RegisterOperandAccess::Use
        {
            let src_slot = slot_ptr(inst.operands[0].virtual_register);
            let dst_slot = slot_ptr(inst.operands[1].virtual_register);
            if let Some((FrameStorageSlotId::Local(s_src), _)) = src_slot {
                overwritten.remove(&s_src);
            }
            if let Some((FrameStorageSlotId::Local(s_dst), dst_off)) = dst_slot
                && src_slot.map(|(slot, _)| slot) != Some(FrameStorageSlotId::Local(s_dst))
                && is_candidate_slot(s_dst)
                && i_pos < first_escape.get(&s_dst).copied().unwrap_or(inst_count)
                && let Some(len) = const_len(inst.operands[2].virtual_register)
                && len > 0
                && let Some(end) = (dst_off as usize).checked_add(len)
                && end <= slot_sizes[&s_dst]
            {
                overwritten
                    .entry(s_dst)
                    .or_default()
                    .push((dst_off as usize, end));
            }
            continue;
        }

        // Direct frame access (read or write).
        if let Some((FrameStorageSlotId::Local(s), writes, byte_offset, width)) =
            direct_frame_access(&inst.kind)
        {
            if is_candidate_slot(s) && i_pos < first_escape.get(&s).copied().unwrap_or(inst_count) {
                let start = byte_offset as usize;
                let end = start.saturating_add(width);
                if end <= slot_sizes[&s] {
                    if !writes {
                        if let Some(ranges) = overwritten.get_mut(&s) {
                            ranges.retain(|&(w_s, w_e)| !(w_s < end && start < w_e));
                        }
                    } else {
                        let covered = overwritten
                            .get(&s)
                            .is_some_and(|ranges| intervals_cover_range(ranges, start, end));
                        let work_ok = inst.provenance.work.is_empty()
                            || (can_transfer_work
                                && target_work_claim_ok
                                && inst.provenance.work_settles_only_claimed_sites()
                                && can_transfer_work_between(
                                    &entry_block.instructions,
                                    i_pos,
                                    dst_pos,
                                ));
                        let prov_ok = is_pure_provenance(&inst.provenance)
                            || (can_transfer_work
                                && work_ok
                                && !inst.provenance.has_any_obligations()
                                && inst.provenance.edges.is_empty());
                        if covered
                            && prov_ok
                            && inst.implicit_defs.is_empty()
                            && inst.implicit_uses.is_empty()
                            && !is_protected(inst.id)
                            && !obligation_mem_insts.contains(inst.id.0)
                            && !has_protected_foreign_op(inst, &protected_foreign_ops)
                        {
                            removed[i_pos] = true;
                            continue;
                        }
                        overwritten.entry(s).or_default().push((start, end));
                    }
                } else {
                    overwritten.remove(&s);
                }
            }
            continue;
        }

        // Pointer-based load/store access.
        if let Some((writes, byte_offset, width)) = pointer_access(&inst.kind) {
            if let Some((FrameStorageSlotId::Local(s), off)) = inst
                .operands
                .first()
                .and_then(|o| slot_ptr(o.virtual_register))
                && is_candidate_slot(s)
                && i_pos < first_escape.get(&s).copied().unwrap_or(inst_count)
            {
                let start = (off as usize).saturating_add(byte_offset as usize);
                let end = start.saturating_add(width);
                if end <= slot_sizes[&s] {
                    if !writes {
                        if let Some(ranges) = overwritten.get_mut(&s) {
                            ranges.retain(|&(w_s, w_e)| !(w_s < end && start < w_e));
                        }
                    } else {
                        let covered = overwritten
                            .get(&s)
                            .is_some_and(|ranges| intervals_cover_range(ranges, start, end));
                        let work_ok = inst.provenance.work.is_empty()
                            || (can_transfer_work
                                && target_work_claim_ok
                                && inst.provenance.work_settles_only_claimed_sites()
                                && can_transfer_work_between(
                                    &entry_block.instructions,
                                    i_pos,
                                    dst_pos,
                                ));
                        let prov_ok = is_pure_provenance(&inst.provenance)
                            || (can_transfer_work
                                && work_ok
                                && !inst.provenance.has_any_obligations()
                                && inst.provenance.edges.is_empty());
                        if covered
                            && prov_ok
                            && inst.implicit_defs.is_empty()
                            && inst.implicit_uses.is_empty()
                            && !is_protected(inst.id)
                            && !obligation_mem_insts.contains(inst.id.0)
                            && !has_protected_foreign_op(inst, &protected_foreign_ops)
                        {
                            removed[i_pos] = true;
                            continue;
                        }
                        overwritten.entry(s).or_default().push((start, end));
                    }
                } else {
                    overwritten.remove(&s);
                }
            }
            continue;
        }

        // Constant-size `ZeroBytes`.
        if inst.kind == SelectedInstructionKind::ZeroBytes && inst.operands.len() == 3 {
            if let Some((FrameStorageSlotId::Local(s), off)) =
                slot_ptr(inst.operands[0].virtual_register)
                && is_candidate_slot(s)
                && i_pos < first_escape.get(&s).copied().unwrap_or(inst_count)
            {
                if let Some(len) = const_len(inst.operands[1].virtual_register)
                    && len > 0
                    && let Some(end) = (off as usize).checked_add(len)
                    && end <= slot_sizes[&s]
                {
                    let start = off as usize;
                    let covered = overwritten
                        .get(&s)
                        .is_some_and(|ranges| intervals_cover_range(ranges, start, end));
                    let work_ok = inst.provenance.work.is_empty()
                        || (can_transfer_work
                            && target_work_claim_ok
                            && inst.provenance.work_settles_only_claimed_sites()
                            && can_transfer_work_between(
                                &entry_block.instructions,
                                i_pos,
                                dst_pos,
                            ));
                    let prov_ok = is_pure_provenance(&inst.provenance)
                        || (can_transfer_work
                            && work_ok
                            && !inst.provenance.has_any_obligations()
                            && inst.provenance.edges.is_empty());
                    if covered
                        && prov_ok
                        && inst.implicit_defs.is_empty()
                        && inst.implicit_uses.is_empty()
                        && !is_protected(inst.id)
                        && !obligation_mem_insts.contains(inst.id.0)
                        && !has_protected_foreign_op(inst, &protected_foreign_ops)
                    {
                        removed[i_pos] = true;
                        continue;
                    }
                    overwritten.entry(s).or_default().push((start, end));
                } else {
                    overwritten.remove(&s);
                }
            }
            continue;
        }

        // Any other instruction touching a local pointer conservatively clears that slot
        // unless it is a tracked address copy or FrameAddress.
        let is_tracked_addr_copy = matches!(
            inst.kind,
            SelectedInstructionKind::CopyI64 | SelectedInstructionKind::AddressOffset { .. }
        ) && inst.operands.len() == 2
            && inst.operands[0].access == RegisterOperandAccess::Use
            && inst.operands[1].access == RegisterOperandAccess::Def
            && slot_ptr(inst.operands[1].virtual_register).is_some();
        if !is_tracked_addr_copy
            && !matches!(inst.kind, SelectedInstructionKind::FrameAddress { .. })
        {
            for op in &inst.operands {
                if !matches!(op.access, RegisterOperandAccess::Def)
                    && let Some((FrameStorageSlotId::Local(s), _)) = slot_ptr(op.virtual_register)
                {
                    overwritten.remove(&s);
                }
            }
        }
    }

    if !removed.iter().any(|&r| r) {
        return false;
    }

    let insts = &mut function.blocks[entry_idx].instructions;
    let mut transferred_provs: Vec<SelectedInstructionProvenance> = Vec::new();
    let mut keep = Vec::with_capacity(insts.len());
    for (idx, inst) in std::mem::take(insts).into_iter().enumerate() {
        if removed[idx] {
            if !is_pure_provenance(&inst.provenance) {
                transferred_provs.push(inst.provenance);
            }
        } else {
            keep.push(inst);
        }
    }
    *insts = keep;
    if !transferred_provs.is_empty() {
        if can_transfer_to_term {
            let tp = term_prov_mut(&mut function.blocks[entry_idx].terminator);
            merge_transfers(tp, transferred_provs);
        } else if let Some(host) = insts
            .iter_mut()
            .find(|inst| matches!(inst.kind, SelectedInstructionKind::FrameAddress { .. }))
        {
            merge_transfers(&mut host.provenance, transferred_provs);
        }
    }
    true
}

/// Collect every `OperationId` pinned by a `NormalizedForeignCall` in
/// `function`: the foreign call's own operations (argument setup, stack
/// restore, and result normalization) plus each scalar argument's
/// `defining_operation` whose exact producer Stage 03 (`foreign_call_plans`)
/// validates.
pub(crate) fn collect_protected_foreign_ops(
    function: &SelectedFunction,
) -> Vec<semantic_vocabulary::OperationId> {
    let mut ops = Vec::new();
    collect_protected_foreign_ops_into(function, &mut ops);
    ops
}

pub(crate) fn collect_protected_foreign_ops_into(
    function: &SelectedFunction,
    ops: &mut Vec<semantic_vocabulary::OperationId>,
) {
    use target_vocabulary::TargetUnitScalarArgumentSource as Src;

    ops.clear();
    ops.extend(
        function
            .blocks
            .iter()
            .flat_map(|b| b.instructions.iter())
            .filter(|inst| {
                matches!(
                    inst.kind,
                    SelectedInstructionKind::NormalizedForeignCall { .. }
                )
            })
            .flat_map(|inst| inst.provenance.operations.iter().copied()),
    );
    for record in &function.normalized_foreign_calls {
        if let Some(op) = record.invocation_site.operation() {
            ops.push(op);
        }
        for arg in &record.call.scalar_arguments {
            let op = match arg.source {
                Src::Home(home) => Some(home.defining_operation),
                Src::IntegerImmediate {
                    defining_operation, ..
                }
                | Src::BooleanImmediate {
                    defining_operation, ..
                }
                | Src::IeeeFloatImmediate {
                    defining_operation, ..
                } => Some(defining_operation),
                Src::BlockParameter(_) | Src::Parameter { .. } => None,
            };
            if let Some(op) = op {
                ops.push(op);
            }
        }
    }
    if ops.len() > 1 && !ops.is_sorted() {
        ops.sort_unstable();
    }
    ops.dedup();
}

pub(crate) fn has_protected_foreign_op(
    inst: &SelectedInstruction,
    protected_foreign_ops: &[semantic_vocabulary::OperationId],
) -> bool {
    !protected_foreign_ops.is_empty()
        && inst
            .provenance
            .operations
            .iter()
            .any(|op| protected_foreign_ops.binary_search(op).is_ok())
}

/// Collect sorted, deduplicated instruction IDs belonging to every normalized
/// foreign call's return-transport sequence (`call_position..=normalization_position`),
/// including any `follow_copies` `CopyI64` instructions whose `provenance.operations`
/// may be empty.
pub(crate) fn collect_protected_foreign_return_transport_inst_ids(
    function: &SelectedFunction,
) -> Vec<SelectedInstructionId> {
    if function.normalized_foreign_calls.is_empty() {
        return Vec::new();
    }
    let mut ids = Vec::new();
    for record in &function.normalized_foreign_calls {
        ids.push(record.instruction);
        let Some(block_index) = function.blocks.instruction_block(record.instruction) else {
            continue;
        };
        let block = &function.blocks[block_index];
        if let Some(transport) =
            selected_instructions::calls::normalized_foreign::return_transport::resolve(
                function, block, record,
            )
        {
            let end = transport
                .normalization_position
                .min(block.instructions.len().saturating_sub(1));
            for inst in &block.instructions[transport.call_position..=end] {
                ids.push(inst.id);
            }
        }
    }
    ids.sort_unstable();
    ids.dedup();
    ids
}

/// Offsets prove non-overlap only relative to the very same address.
/// A different pointer can alias any byte of the stored interval.
fn disjoint_pointer_access(
    (load_base, load_offset, load_width): (VirtualRegisterId, u32, u8),
    (store_base, store_offset, store_width): (VirtualRegisterId, u32, u8),
) -> bool {
    load_base == store_base
        && (u64::from(load_offset) + u64::from(load_width) <= u64::from(store_offset)
            || u64::from(store_offset) + u64::from(store_width) <= u64::from(load_offset))
}

/// Exact `u64` interval non-overlap check for cached frame-slot loads against a write
/// (backported from `cleanup.omg::invalidate_overlapping_frame_loads`).
#[inline]
fn disjoint_frame_range(
    load_offset: u32,
    load_width: u8,
    write_offset: u32,
    write_width: u32,
) -> bool {
    load_width > 0
        && write_width > 0
        && (u64::from(load_offset) + u64::from(load_width) <= u64::from(write_offset)
            || u64::from(write_offset) + u64::from(write_width) <= u64::from(load_offset))
}

#[derive(Clone, Copy)]
struct DceVregMeta {
    class: RegisterClassId,
    scalar_type: ScalarType,
    source_value: Option<semantic_vocabulary::ValueId>,
}

const VREG_FLAG_HARD_FIXED: u8 = 1;
const VREG_FLAG_COPY_SRC: u8 = 2;
const VREG_FLAG_FIXED_ENTRY: u8 = 4;

#[derive(Default)]
pub(super) struct DceScratch {
    vreg_meta: Vec<Option<DceVregMeta>>,
    vreg_flags: Vec<u8>,
    def_counts: Vec<u8>,
    vreg_to_prot_slot: Vec<usize>,
    block_id_to_idx: Vec<usize>,
    plain_reads: StampMap<bool>,
    obligation_read_insts: StampSet,
    write_place_pairs: Vec<(SelectedInstructionId, semantic_vocabulary::PlaceId)>,
    vreg_single_block: StampMap<usize>,
    frame_slot_ptr: StampMap<(FrameStorageSlotId, u32)>,
    cse_removable_loads: StampSet,
    copy_map: StampMap<VirtualRegisterId>,
    float_to_bits_src: StampMap<(VirtualRegisterId, bool)>,
    ext_source: StampMap<(VirtualRegisterId, u8)>,
    known_frame_loads: FlatMap<(FrameStorageSlotId, u32, u8), VirtualRegisterId>,
    known_ptr_loads: FlatMap<(VirtualRegisterId, u32, u8), VirtualRegisterId>,
    known_view_loads: FlatMap<(semantic_vocabulary::PlaceId, u32), VirtualRegisterId>,
    known_byte_view_addrs: FlatMap<(VirtualRegisterId, VirtualRegisterId), VirtualRegisterId>,
    protected_origin_insts: StampSet,
    protected_foreign_ops: Vec<semantic_vocabulary::OperationId>,
    last_use_in_block: StampMap<usize>,
    defined_in_block: StampSet,
    used: StampSet,
    const_u64: StampMap<usize>,
    protected_ids: Vec<VirtualRegisterId>,
    prot_succ_offsets: Vec<usize>,
    prot_succ_targets: Vec<usize>,
    prot_pred_offsets: Vec<usize>,
    prot_pred_targets: Vec<usize>,
    prot_write_cursors: Vec<usize>,
    view_places: Vec<semantic_vocabulary::PlaceId>,
    borrowed_types: Vec<semantic_vocabulary::StructuralTypeId>,
    prot_worklist: Vec<usize>,
    prot_in_worklist: Vec<bool>,
    block_params: Vec<u64>,
    protected_use_before_def: Vec<u64>,
    protected_def: Vec<u64>,
    protected_live_in: Vec<u64>,
    protected_live_out: Vec<u64>,
    dse_scratch: DseScratch,
    fptr_edges: Vec<(VirtualRegisterId, VirtualRegisterId, u32)>,
    escaped_slots_buf: Vec<FrameStorageSlotId>,
    et_accessed_slots: Vec<LocalStorageSlotId>,
    ptr_origin_info: licm::PtrOriginInfo,
    ptr_origin_scratch: licm::PtrOriginScratch,
    settled_blocks_buf: StampSet,
}

#[cfg(test)]
pub(super) fn dce_and_copy_prop(
    function: &mut SelectedFunction,
    slot_sizes: &SlotMap<usize>,
    non_escaping_slots: &FlatSet<LocalStorageSlotId>,
    structural_edge_read_slots: &FlatMap<usize, FlatSet<LocalStorageSlotId>>,
    is_multi_def: impl Fn(VirtualRegisterId) -> bool,
    is_folded_ext_load: impl Fn(SelectedInstructionId) -> bool,
) -> bool {
    let mut scratch = DceScratch::default();
    dce_and_copy_prop_with_scratch(
        function,
        slot_sizes,
        non_escaping_slots,
        structural_edge_read_slots,
        is_multi_def,
        is_folded_ext_load,
        true,
        &mut scratch,
    )
}

pub(super) fn dce_and_copy_prop_with_policy(
    function: &mut SelectedFunction,
    slot_sizes: &SlotMap<usize>,
    non_escaping_slots: &FlatSet<LocalStorageSlotId>,
    structural_edge_read_slots: &FlatMap<usize, FlatSet<LocalStorageSlotId>>,
    is_multi_def: impl Fn(VirtualRegisterId) -> bool,
    is_folded_ext_load: impl Fn(SelectedInstructionId) -> bool,
    allow_store_forwarding: bool,
) -> bool {
    let mut scratch = DceScratch::default();
    dce_and_copy_prop_with_scratch(
        function,
        slot_sizes,
        non_escaping_slots,
        structural_edge_read_slots,
        is_multi_def,
        is_folded_ext_load,
        allow_store_forwarding,
        &mut scratch,
    )
}

#[allow(clippy::too_many_arguments)]
pub(super) fn dce_and_copy_prop_with_scratch(
    function: &mut SelectedFunction,
    slot_sizes: &SlotMap<usize>,
    non_escaping_slots: &FlatSet<LocalStorageSlotId>,
    structural_edge_read_slots: &FlatMap<usize, FlatSet<LocalStorageSlotId>>,
    is_multi_def: impl Fn(VirtualRegisterId) -> bool,
    is_folded_ext_load: impl Fn(SelectedInstructionId) -> bool,
    allow_store_forwarding: bool,
    scratch: &mut DceScratch,
) -> bool {
    let max_vreg = function
        .virtual_registers
        .iter()
        .map(|r| r.id.0 as usize)
        .max()
        .unwrap_or(0)
        + 1;
    let vreg_meta = &mut scratch.vreg_meta;
    vreg_meta.clear();
    vreg_meta.resize(max_vreg, None);
    let vreg_flags = &mut scratch.vreg_flags;
    vreg_flags.clear();
    vreg_flags.resize(max_vreg, 0);
    for r in &function.virtual_registers {
        let idx = r.id.0 as usize;
        let source_value = match r.origin {
            VirtualRegisterOrigin::EntryParameter { source_value, .. }
            | VirtualRegisterOrigin::BlockParameter { source_value, .. }
            | VirtualRegisterOrigin::InstructionResult { source_value, .. }
            | VirtualRegisterOrigin::ScalarAbiAddress { source_value, .. } => Some(source_value),
            VirtualRegisterOrigin::ActivationOwner
            | VirtualRegisterOrigin::InstructionScratch { .. }
            | VirtualRegisterOrigin::StructuralObservation { .. }
            | VirtualRegisterOrigin::SpillAddress { .. }
            | VirtualRegisterOrigin::StructuralParameter { .. }
            | VirtualRegisterOrigin::AbiTransport { .. } => None,
        };
        vreg_meta[idx] = Some(DceVregMeta {
            class: r.class,
            scalar_type: r.scalar_type,
            source_value,
        });
        if r.entry_fixed_view.is_some() {
            vreg_flags[idx] |= VREG_FLAG_FIXED_ENTRY;
        }
    }
    let reg_class_of = |v: VirtualRegisterId| {
        vreg_meta
            .get(v.0 as usize)
            .copied()
            .flatten()
            .map(|meta| meta.class)
    };
    let scalar_type_of = |v: VirtualRegisterId| {
        vreg_meta
            .get(v.0 as usize)
            .copied()
            .flatten()
            .map(|meta| meta.scalar_type)
    };
    let source_value_of = |v: VirtualRegisterId| {
        vreg_meta
            .get(v.0 as usize)
            .copied()
            .flatten()
            .and_then(|meta| meta.source_value)
    };
    let def_counts = &mut scratch.def_counts;
    def_counts.clear();
    def_counts.resize(max_vreg, 0);
    let mut has_any_frame_address = false;
    let mut has_any_copy = false;
    let mut has_any_store_or_zero = false;
    let mut has_foreign_call = false;
    for inst in function.blocks.iter().flat_map(block_instructions) {
        if matches!(
            inst.kind,
            SelectedInstructionKind::NormalizedForeignCall { .. }
        ) {
            has_foreign_call = true;
        }
        if matches!(
            inst.kind,
            SelectedInstructionKind::CopyI64
                | SelectedInstructionKind::PackedCopy128Reg
                | SelectedInstructionKind::PackedCopy256Reg
                | SelectedInstructionKind::PackedCopy512Reg
        ) {
            has_any_copy = true;
            if let Some(src_op) = inst.operands.first()
                && let Some(slot) = vreg_flags.get_mut(src_op.virtual_register.0 as usize)
            {
                *slot |= VREG_FLAG_COPY_SRC;
            }
        } else if matches!(inst.kind, SelectedInstructionKind::FrameAddress { .. }) {
            has_any_frame_address = true;
        } else if !has_any_store_or_zero
            && (matches!(
                inst.kind,
                SelectedInstructionKind::ZeroBytes
                    | SelectedInstructionKind::CopyBytes
                    | SelectedInstructionKind::Store64 { .. }
            ) || direct_frame_access(&inst.kind).is_some_and(|(_, writes, ..)| writes)
                || pointer_access(&inst.kind).is_some_and(|(writes, ..)| writes)
                || packed_op_spec(&inst.kind).is_some())
        {
            has_any_store_or_zero = true;
        }
        for op in &inst.operands {
            if (op.fixed_view.is_some() || op.tied_to.is_some())
                && let Some(slot) = vreg_flags.get_mut(op.virtual_register.0 as usize)
            {
                *slot |= VREG_FLAG_HARD_FIXED | VREG_FLAG_FIXED_ENTRY;
            }
            if matches!(
                op.access,
                RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
            ) && let Some(count) = def_counts.get_mut(op.virtual_register.0 as usize)
            {
                *count = count.saturating_add(1);
            }
        }
    }
    let is_multi_def = |v: VirtualRegisterId| -> bool {
        is_multi_def(v) || def_counts.get(v.0 as usize).copied().unwrap_or(0) > 1
    };
    // Stage 07 assigns every edge-transfer argument and its target block
    // parameter to one `SameHomeComponent` and refuses if any two members
    // interfere (`UnsupportedEdgeTransfer`). Keep edge-transfer registers out
    // of copy/CSE substitution whenever substitution could extend a member's
    // live range across another member's definition.
    for block in &function.blocks {
        for succ in terminator_successors(&block.terminator) {
            successor_registers(succ, |role, register| {
                if matches!(
                    role,
                    EdgeRegister::Argument
                        | EdgeRegister::Parameter
                        | EdgeRegister::Case
                        | EdgeRegister::CaseParameter
                ) && let Some(slot) = vreg_flags.get_mut(register.0 as usize)
                {
                    *slot |= VREG_FLAG_FIXED_ENTRY;
                }
            });
        }
    }
    let is_fixed_entry = |v: VirtualRegisterId| -> bool {
        vreg_flags
            .get(v.0 as usize)
            .is_some_and(|&flags| (flags & VREG_FLAG_FIXED_ENTRY) != 0)
    };
    let is_hard_fixed = |v: VirtualRegisterId| -> bool {
        vreg_flags
            .get(v.0 as usize)
            .is_some_and(|&flags| (flags & VREG_FLAG_HARD_FIXED) != 0)
    };

    let view_places = &mut scratch.view_places;
    licm::collect_borrowed_view_places_into(function, view_places, &mut scratch.borrowed_types);
    // Ordinary place reads can carry work. The dead-load path below transfers
    // that work to a surviving instruction or the block terminator. Exclude
    // any load with an additional kind of memory access (such as a seal).
    let plain_reads = &mut scratch.plain_reads;
    plain_reads.clear();
    let obligation_read_insts = &mut scratch.obligation_read_insts;
    obligation_read_insts.clear();
    let write_place_pairs = &mut scratch.write_place_pairs;
    write_place_pairs.clear();
    let track_write_places = !view_places.is_empty();
    for access in &function.memory_accesses {
        *plain_reads.get_or_insert_with(access.instruction.0, || true) &=
            matches!(access.role, SelectedMemoryAccessRole::ReadPlace);
        if licm::is_obligation_read_role(&access.role) {
            obligation_read_insts.insert(access.instruction.0);
        }
        if track_write_places && matches!(access.role, SelectedMemoryAccessRole::WritePlace) {
            write_place_pairs.push((access.instruction, access.place));
        }
    }
    if write_place_pairs.len() > 1 {
        if !write_place_pairs.is_sorted() {
            write_place_pairs.sort_unstable();
        }
        write_place_pairs.dedup();
    }
    let has_written_place = |inst_id: SelectedInstructionId,
                             place: semantic_vocabulary::PlaceId|
     -> bool {
        !write_place_pairs.is_empty() && write_place_pairs.binary_search(&(inst_id, place)).is_ok()
    };

    let vreg_single_block = &mut scratch.vreg_single_block;
    vreg_single_block.clear();
    let frame_slot_ptr = &mut scratch.frame_slot_ptr;
    frame_slot_ptr.clear();
    let cse_removable_loads = &mut scratch.cse_removable_loads;
    cse_removable_loads.clear();
    let copy_map = &mut scratch.copy_map;
    copy_map.clear();
    let float_to_bits_src = &mut scratch.float_to_bits_src;
    float_to_bits_src.clear();
    let ext_source = &mut scratch.ext_source;
    ext_source.clear();
    let known_frame_loads = &mut scratch.known_frame_loads;
    known_frame_loads.clear();
    let known_ptr_loads = &mut scratch.known_ptr_loads;
    known_ptr_loads.clear();
    let known_view_loads = &mut scratch.known_view_loads;
    known_view_loads.clear();
    let known_byte_view_addrs = &mut scratch.known_byte_view_addrs;
    known_byte_view_addrs.clear();
    let protected_origin_insts = &mut scratch.protected_origin_insts;
    protected_origin_insts.clear();
    let last_use_in_block = &mut scratch.last_use_in_block;
    last_use_in_block.clear();
    let defined_in_block = &mut scratch.defined_in_block;
    defined_in_block.clear();
    let used = &mut scratch.used;
    used.clear();
    let const_u64 = &mut scratch.const_u64;
    const_u64.clear();

    let max_block_id = function
        .blocks
        .iter()
        .map(|b| b.id.0 as usize)
        .max()
        .unwrap_or(0)
        + 1;
    let block_id_to_idx = &mut scratch.block_id_to_idx;
    block_id_to_idx.clear();
    block_id_to_idx.resize(max_block_id, usize::MAX);
    for (i, b) in function.blocks.iter().enumerate() {
        block_id_to_idx[b.id.0 as usize] = i;
    }
    // Only track protected liveness for `fixed_entry && !hard_fixed` vregs that
    // actually appear as the source of a copy instruction; no other register is
    // ever queried against `protected_live_out`.
    let protected_ids = &mut scratch.protected_ids;
    protected_ids.clear();
    let vreg_to_prot_slot = &mut scratch.vreg_to_prot_slot;
    vreg_to_prot_slot.clear();
    if has_any_copy {
        vreg_to_prot_slot.resize(max_vreg, usize::MAX);
        for (vid, &flags) in vreg_flags.iter().enumerate() {
            if (flags & (VREG_FLAG_FIXED_ENTRY | VREG_FLAG_HARD_FIXED | VREG_FLAG_COPY_SRC))
                == (VREG_FLAG_FIXED_ENTRY | VREG_FLAG_COPY_SRC)
            {
                vreg_to_prot_slot[vid] = protected_ids.len();
                protected_ids.push(VirtualRegisterId(vid as u32));
            }
        }
    }
    let prot_words = protected_ids.len().div_ceil(64);
    let num_blocks = function.blocks.len();
    let prot_succ_offsets = &mut scratch.prot_succ_offsets;
    prot_succ_offsets.clear();
    let prot_succ_targets = &mut scratch.prot_succ_targets;
    prot_succ_targets.clear();
    if prot_words > 0 {
        prot_succ_offsets.reserve(num_blocks + 1);
        for block in &function.blocks {
            prot_succ_offsets.push(prot_succ_targets.len());
            for succ in terminator_successors(&block.terminator) {
                let target_index = block_id_to_idx
                    .get(succ.block.0 as usize)
                    .copied()
                    .unwrap_or(usize::MAX);
                if target_index != usize::MAX {
                    prot_succ_targets.push(target_index);
                }
            }
        }
        prot_succ_offsets.push(prot_succ_targets.len());
    }
    let has_protected_liveness = prot_words > 0 && !prot_succ_targets.is_empty();
    let prot_pred_offsets = &mut scratch.prot_pred_offsets;
    let prot_pred_targets = &mut scratch.prot_pred_targets;
    if has_protected_liveness {
        build_predecessor_csr_into(
            num_blocks,
            prot_succ_offsets,
            prot_succ_targets,
            &mut scratch.prot_write_cursors,
            prot_pred_offsets,
            prot_pred_targets,
        );
    } else {
        prot_pred_offsets.clear();
        prot_pred_targets.clear();
    }
    let prot_worklist = &mut scratch.prot_worklist;
    prot_worklist.clear();
    if has_protected_liveness {
        prot_worklist.reserve(num_blocks);
    }
    let prot_in_worklist = &mut scratch.prot_in_worklist;
    prot_in_worklist.clear();
    if has_protected_liveness {
        prot_in_worklist.resize(num_blocks, false);
    }
    let prot_table_len = if has_protected_liveness {
        num_blocks * prot_words
    } else {
        0
    };
    let block_params = &mut scratch.block_params;
    block_params.clear();
    block_params.resize(prot_table_len, 0);
    let protected_use_before_def = &mut scratch.protected_use_before_def;
    protected_use_before_def.clear();
    protected_use_before_def.resize(prot_table_len, 0);
    let protected_def = &mut scratch.protected_def;
    protected_def.clear();
    protected_def.resize(prot_table_len, 0);
    let protected_live_in = &mut scratch.protected_live_in;
    protected_live_in.clear();
    protected_live_in.resize(prot_table_len, 0);
    let protected_live_out = &mut scratch.protected_live_out;
    protected_live_out.clear();
    protected_live_out.resize(prot_table_len, 0);

    // Protect every instruction belonging to a NormalizedForeignCall operation
    // (argument setup, stack restore, scalar/structural result normalization,
    // and each scalar argument's pinned `defining_operation`) so Stage 03
    // `foreign_call_plans` always sees the exact producer and transport.
    if has_foreign_call || !function.normalized_foreign_calls.is_empty() {
        collect_protected_foreign_ops_into(function, &mut scratch.protected_foreign_ops);
    } else {
        scratch.protected_foreign_ops.clear();
    }
    let protected_foreign_ops: &[semantic_vocabulary::OperationId] = &scratch.protected_foreign_ops;

    let has_settlements = !function.boundary_settlements.is_empty();
    let settled_blocks = &mut scratch.settled_blocks_buf;
    settled_blocks.clear();
    if has_settlements {
        for settlement in &function.boundary_settlements {
            settled_blocks.insert(settlement.block.0);
        }
    }

    let mut has_ptr_info = false;
    let mut need_ptr_rebuild = true;
    let mut need_single_block_rebuild = true;
    let mut need_dead_store_pass = true;
    let mut any_changed = false;
    let mut may_have_et_binding = true;
    loop {
        let mut changed = false;
        let mut operands_changed = false;
        let mut deleted_memory_inst = false;

        if need_ptr_rebuild && !view_places.is_empty() {
            licm::build_pointer_origins_into(
                function,
                is_multi_def,
                &mut scratch.ptr_origin_info,
                &mut scratch.ptr_origin_scratch,
            );
            has_ptr_info = true;
        }
        let ptr_info: Option<&licm::PtrOriginInfo> =
            has_ptr_info.then_some(&scratch.ptr_origin_info);
        let view_desc_load_key =
            |inst: &SelectedInstruction| -> Option<(semantic_vocabulary::PlaceId, u32)> {
                let info = ptr_info?;
                let SelectedInstructionKind::Load64 { byte_offset } = inst.kind else {
                    return None;
                };
                if inst.operands.len() != 2
                    || inst.operands[0].access != RegisterOperandAccess::Use
                    || inst.operands[1].access != RegisterOperandAccess::Def
                    || !inst.clobbers.is_empty()
                    || !inst.implicit_defs.is_empty()
                    || !inst.implicit_uses.is_empty()
                    || obligation_read_insts.contains(inst.id.0)
                {
                    return None;
                }
                let &(licm::LicmPtrRoot::StructuralParam { place, .. }, base_off) =
                    info.origins.get(&inst.operands[0].virtual_register)?
                else {
                    return None;
                };
                if view_places.binary_search(&place).is_err() {
                    return None;
                }
                let total_off = base_off.checked_add(byte_offset)?;
                matches!(total_off, 0 | 8).then_some((place, total_off))
            };

        // Track whether each vreg occurs exclusively in a single block (`Some(b_idx)`)
        // or in multiple blocks (`Some(usize::MAX)`), avoiding per-vreg HashSet allocations.
        if need_single_block_rebuild {
            vreg_single_block.clear();
        }
        if need_single_block_rebuild && num_blocks > 1 {
            let record_vreg_block =
                |map: &mut StampMap<usize>, v: VirtualRegisterId, b_idx: usize| {
                    let entry = map.get_or_insert_with(v.0, || b_idx);
                    if *entry != b_idx {
                        *entry = usize::MAX;
                    }
                };
            for (b_idx, block) in function.blocks.iter().enumerate() {
                for inst in block_instructions(block) {
                    for op in &inst.operands {
                        record_vreg_block(vreg_single_block, op.virtual_register, b_idx);
                    }
                }
                for succ in terminator_successors(&block.terminator) {
                    successor_registers(succ, |role, register| {
                        if matches!(
                            role,
                            EdgeRegister::Argument
                                | EdgeRegister::Parameter
                                | EdgeRegister::Structural
                                | EdgeRegister::Case
                                | EdgeRegister::CaseParameter
                        ) {
                            record_vreg_block(vreg_single_block, register, b_idx);
                        }
                    });
                }
            }
        }

        // Function-wide FrameAddress -> (FrameStorageSlotId, byte_offset) tracking,
        // plus read-only slot detection so immutable Parameter/Local slots can reuse
        // Load64 / PackedLoad128 across stores to unrelated pointers and delete dead loads.
        if need_ptr_rebuild {
            frame_slot_ptr.clear();
            if has_any_frame_address {
                let fptr_edges = &mut scratch.fptr_edges;
                fptr_edges.clear();
                for block in &function.blocks {
                    for inst in &block.instructions {
                        #[allow(clippy::wildcard_enum_match_arm)]
                        // Frame-pointer propagation tracks only FrameAddress, CopyI64, and AddressOffset.
                        match &inst.kind {
                            SelectedInstructionKind::FrameAddress { slot, byte_offset }
                                if inst.operands.len() == 1
                                    && inst.operands[0].access == RegisterOperandAccess::Def
                                    && inst.operands[0].fixed_view.is_none()
                                    && inst.operands[0].tied_to.is_none()
                                    && !inst.operands[0].early_clobber
                                    && inst.implicit_defs.is_empty() =>
                            {
                                let dst = inst.operands[0].virtual_register;
                                if !is_multi_def(dst) {
                                    frame_slot_ptr.insert(dst.0, (*slot, *byte_offset));
                                }
                            }
                            SelectedInstructionKind::CopyI64
                                if inst.operands.len() == 2
                                    && inst.operands[0].access == RegisterOperandAccess::Use
                                    && inst.operands[1].access == RegisterOperandAccess::Def
                                    && inst.operands[0].fixed_view.is_none()
                                    && inst.operands[1].fixed_view.is_none()
                                    && inst.operands[0].tied_to.is_none()
                                    && inst.operands[1].tied_to.is_none()
                                    && !inst.operands[0].early_clobber
                                    && !inst.operands[1].early_clobber
                                    && inst.clobbers.is_empty()
                                    && inst.implicit_defs.is_empty()
                                    && inst.implicit_uses.is_empty() =>
                            {
                                let dst = inst.operands[1].virtual_register;
                                if !is_multi_def(dst) {
                                    fptr_edges.push((inst.operands[0].virtual_register, dst, 0));
                                }
                            }
                            SelectedInstructionKind::AddressOffset { byte_offset }
                                if inst.operands.len() == 2
                                    && inst.operands[0].access == RegisterOperandAccess::Use
                                    && inst.operands[1].access == RegisterOperandAccess::Def
                                    && inst.operands[0].fixed_view.is_none()
                                    && inst.operands[1].fixed_view.is_none()
                                    && inst.operands[0].tied_to.is_none()
                                    && inst.operands[1].tied_to.is_none()
                                    && !inst.operands[0].early_clobber
                                    && !inst.operands[1].early_clobber
                                    && inst.clobbers.is_empty()
                                    && inst.implicit_defs.is_empty()
                                    && inst.implicit_uses.is_empty() =>
                            {
                                let dst = inst.operands[1].virtual_register;
                                if !is_multi_def(dst) {
                                    fptr_edges.push((
                                        inst.operands[0].virtual_register,
                                        dst,
                                        *byte_offset,
                                    ));
                                }
                            }
                            _ => {}
                        }
                    }
                }
                for _ in 0..4 {
                    let mut added = false;
                    for &(src, dst, add_off) in fptr_edges.iter() {
                        if let Some(&(slot, base_off)) = frame_slot_ptr.get(src.0)
                            && let Some(sum) = base_off.checked_add(add_off)
                            && !frame_slot_ptr.contains_key(dst.0)
                        {
                            frame_slot_ptr.insert(dst.0, (slot, sum));
                            added = true;
                        }
                    }
                    if !added {
                        break;
                    }
                }
            }
        }
        let escaped_slots_buf = &mut scratch.escaped_slots_buf;
        escaped_slots_buf.clear();
        for block in &function.blocks {
            if has_any_frame_address {
                for inst in &block.instructions {
                    if let SelectedInstructionKind::FrameAddress { slot, .. } = inst.kind
                        && (inst.operands.is_empty()
                            || !frame_slot_ptr.contains_key(inst.operands[0].virtual_register.0))
                    {
                        escaped_slots_buf.push(slot);
                    }
                    for (pos, op) in inst.operands.iter().enumerate() {
                        if matches!(op.access, RegisterOperandAccess::Def) {
                            continue;
                        }
                        let Some(&(slot, _)) = frame_slot_ptr.get(op.virtual_register.0) else {
                            continue;
                        };
                        let safe_propagated_ptr = pos == 0
                            && matches!(
                                inst.kind,
                                SelectedInstructionKind::CopyI64
                                    | SelectedInstructionKind::AddressOffset { .. }
                            )
                            && inst.operands.len() == 2
                            && frame_slot_ptr.contains_key(inst.operands[1].virtual_register.0);
                        let safe_use = safe_propagated_ptr
                            || (pos == 0
                                && (matches!(
                                    inst.kind,
                                    SelectedInstructionKind::CopyBytes
                                        | SelectedInstructionKind::ZeroBytes
                                ) || pointer_access(&inst.kind).is_some()))
                            || (pos == 1
                                && matches!(inst.kind, SelectedInstructionKind::CopyBytes))
                            || packed_op_spec(&inst.kind).is_some_and(|spec| pos <= spec.in_count);
                        if !safe_use {
                            escaped_slots_buf.push(slot);
                        }
                    }
                }
                let term = terminator_instruction(&block.terminator);
                for op in &term.operands {
                    if let Some(&(slot, _)) = frame_slot_ptr.get(op.virtual_register.0) {
                        escaped_slots_buf.push(slot);
                    }
                }
            }
            for succ in terminator_successors(&block.terminator) {
                if has_any_frame_address {
                    successor_registers(succ, |role, register| {
                        if !matches!(role, EdgeRegister::Parameter | EdgeRegister::CaseParameter)
                            && let Some(&(slot, _)) = frame_slot_ptr.get(register.0)
                        {
                            escaped_slots_buf.push(slot);
                        }
                    });
                }
                for sb in &succ.structural_bindings {
                    if let selected_instructions::SelectedStructuralTransport::Address {
                        base: selected_instructions::SelectedAddressBase::Local(s),
                        ..
                    }
                    | selected_instructions::SelectedStructuralTransport::ScalarReference {
                        base: selected_instructions::SelectedAddressBase::Local(s),
                        ..
                    } = sb.transport
                    {
                        escaped_slots_buf.push(FrameStorageSlotId::Local(s));
                    }
                }
            }
        }
        if escaped_slots_buf.len() > 1 {
            if !escaped_slots_buf.is_sorted() {
                escaped_slots_buf.sort_unstable();
            }
            escaped_slots_buf.dedup();
        }
        let escaped_slots_slice = escaped_slots_buf.as_slice();
        let is_escaped_slot = |slot: &FrameStorageSlotId| -> bool {
            !escaped_slots_slice.is_empty() && escaped_slots_slice.binary_search(slot).is_ok()
        };

        // Compute exact live-out sets for `fixed_entry_vregs` (excluding hard operand-fixed
        // vregs) so copy propagation can eliminate `Copy(param -> tmp)` when `param` is
        // already live at or past every use of `tmp` in the same block (zero live-range
        // extension, so no `SameHomeComponent` or clobber conflict can ever be introduced).
        if has_protected_liveness {
            block_params.fill(0);
            protected_use_before_def.fill(0);
            protected_def.fill(0);
            protected_live_in.fill(0);
            protected_live_out.fill(0);
            for (b_idx, block) in function.blocks.iter().enumerate() {
                let b_row = b_idx * prot_words;
                for succ in terminator_successors(&block.terminator) {
                    let t_idx = block_id_to_idx
                        .get(succ.block.0 as usize)
                        .copied()
                        .unwrap_or(usize::MAX);
                    if t_idx == usize::MAX {
                        continue;
                    }
                    let t_row = t_idx * prot_words;
                    successor_registers(succ, |role, register| {
                        let slot = vreg_to_prot_slot
                            .get(register.0 as usize)
                            .copied()
                            .unwrap_or(usize::MAX);
                        if slot == usize::MAX {
                            return;
                        }
                        match role {
                            EdgeRegister::Parameter | EdgeRegister::CaseParameter => {
                                block_params[t_row + (slot >> 6)] |= 1u64 << (slot & 63);
                            }
                            EdgeRegister::Argument
                            | EdgeRegister::Structural
                            | EdgeRegister::Case => {
                                protected_live_out[b_row + (slot >> 6)] |= 1u64 << (slot & 63);
                            }
                        }
                    });
                }
            }
            for (b_idx, block) in function.blocks.iter().enumerate() {
                let row = b_idx * prot_words;
                for inst in &block.instructions {
                    for op in &inst.operands {
                        if matches!(
                            op.access,
                            RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
                        ) {
                            let slot = vreg_to_prot_slot
                                .get(op.virtual_register.0 as usize)
                                .copied()
                                .unwrap_or(usize::MAX);
                            if slot != usize::MAX
                                && (protected_def[row + (slot >> 6)] & (1u64 << (slot & 63))) == 0
                            {
                                protected_use_before_def[row + (slot >> 6)] |= 1u64 << (slot & 63);
                            }
                        }
                    }
                    for op in &inst.operands {
                        if matches!(
                            op.access,
                            RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                        ) {
                            let slot = vreg_to_prot_slot
                                .get(op.virtual_register.0 as usize)
                                .copied()
                                .unwrap_or(usize::MAX);
                            if slot != usize::MAX {
                                protected_def[row + (slot >> 6)] |= 1u64 << (slot & 63);
                            }
                        }
                    }
                }
                let term = terminator_instruction(&block.terminator);
                for op in &term.operands {
                    if matches!(
                        op.access,
                        RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
                    ) {
                        let slot = vreg_to_prot_slot
                            .get(op.virtual_register.0 as usize)
                            .copied()
                            .unwrap_or(usize::MAX);
                        if slot != usize::MAX
                            && (protected_def[row + (slot >> 6)] & (1u64 << (slot & 63))) == 0
                        {
                            protected_use_before_def[row + (slot >> 6)] |= 1u64 << (slot & 63);
                        }
                    }
                }
            }
            solve_protected_liveness_worklist(
                num_blocks,
                prot_words,
                prot_succ_offsets,
                prot_succ_targets,
                prot_pred_offsets,
                prot_pred_targets,
                block_params,
                protected_use_before_def,
                protected_def,
                protected_live_in,
                protected_live_out,
                prot_worklist,
                prot_in_worklist,
            );
        }

        // Propagate CopyI64, CSE identical Load64/PackedLoad128/PackedLoad256, and forward
        // same-block PackedStore256 -> PackedLoad256 on FrameAddress slots.
        cse_removable_loads.clear();
        for (b_idx, block) in function.blocks.iter_mut().enumerate() {
            let block_has_copy_inst = has_any_copy
                && block.instructions.iter().any(|inst| {
                    matches!(
                        inst.kind,
                        SelectedInstructionKind::CopyI64
                            | SelectedInstructionKind::PackedCopy128Reg
                            | SelectedInstructionKind::PackedCopy256Reg
                            | SelectedInstructionKind::PackedCopy512Reg
                    )
                });
            if block_has_copy_inst {
                last_use_in_block.clear();
                defined_in_block.clear();
                for (inst_idx, inst) in block.instructions.iter().enumerate() {
                    for op in &inst.operands {
                        let vid = op.virtual_register.0;
                        if (vid as usize) < max_vreg {
                            if matches!(
                                op.access,
                                RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
                            ) {
                                last_use_in_block.insert(vid, inst_idx);
                            }
                            if matches!(
                                op.access,
                                RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                            ) {
                                defined_in_block.insert(vid);
                            }
                        }
                    }
                }
                let term = terminator_instruction(&block.terminator);
                for op in &term.operands {
                    if matches!(
                        op.access,
                        RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
                    ) && (op.virtual_register.0 as usize) < max_vreg
                    {
                        last_use_in_block.insert(op.virtual_register.0, usize::MAX);
                    }
                }
                if has_protected_liveness {
                    let b_row = b_idx * prot_words;
                    for word_index in 0..prot_words {
                        let mut live_bits = protected_live_out[b_row + word_index];
                        while live_bits != 0 {
                            let slot = (word_index << 6) + live_bits.trailing_zeros() as usize;
                            live_bits &= live_bits - 1;
                            last_use_in_block.insert(protected_ids[slot].0, usize::MAX);
                        }
                    }
                }
            }
            copy_map.clear();
            let mut has_copy = false;
            known_frame_loads.clear();
            known_ptr_loads.clear();
            known_view_loads.clear();
            known_byte_view_addrs.clear();
            float_to_bits_src.clear();
            ext_source.clear();
            let mut has_ext = false;
            for inst in &block.instructions {
                #[allow(clippy::wildcard_enum_match_arm)]
                // Targeted integer-extend peephole; other instructions are ignored.
                if let Some(ext_bytes) = match inst.kind {
                    SelectedInstructionKind::SignExtendI32
                    | SelectedInstructionKind::ZeroExtendU32 => Some(4u8),
                    SelectedInstructionKind::SignExtendI16
                    | SelectedInstructionKind::ZeroExtendU16 => Some(2u8),
                    SelectedInstructionKind::SignExtendI8
                    | SelectedInstructionKind::ZeroExtendU8 => Some(1u8),
                    _ => None,
                } && inst.operands.len() == 2
                    && inst.operands[0].fixed_view.is_none()
                    && inst.operands[1].fixed_view.is_none()
                    && inst.operands[1].tied_to.is_none()
                    && !inst.operands[0].early_clobber
                    && !inst.operands[1].early_clobber
                    && is_pure_scalar_provenance(&inst.provenance)
                {
                    let src = inst.operands[0].virtual_register;
                    let dst = inst.operands[1].virtual_register;
                    let root = copy_map.get(src.0).copied().unwrap_or(src);
                    if root != dst
                        && !is_multi_def(root)
                        && !is_multi_def(dst)
                        && !is_fixed_entry(root)
                        && !is_fixed_entry(dst)
                        && reg_class_of(root) == reg_class_of(dst)
                    {
                        ext_source.insert(dst.0, (root, ext_bytes));
                        has_ext = true;
                    }
                } else if matches!(
                    inst.kind,
                    SelectedInstructionKind::Float32ToBits | SelectedInstructionKind::Float64ToBits
                ) && inst.operands.len() == 2
                    && inst.operands[0].fixed_view.is_none()
                    && inst.operands[1].fixed_view.is_none()
                    && inst.operands[1].tied_to.is_none()
                    && !inst.operands[0].early_clobber
                    && !inst.operands[1].early_clobber
                {
                    let is_f64 = matches!(inst.kind, SelectedInstructionKind::Float64ToBits);
                    let expected_ty = if is_f64 {
                        ScalarType::IeeeFloat(selected_instructions::IeeeFloatFormat::Binary64)
                    } else {
                        ScalarType::IeeeFloat(selected_instructions::IeeeFloatFormat::Binary32)
                    };
                    let src = inst.operands[0].virtual_register;
                    let dst = inst.operands[1].virtual_register;
                    let root = copy_map.get(src.0).copied().unwrap_or(src);
                    if !is_multi_def(root)
                        && !is_multi_def(dst)
                        && !is_fixed_entry(root)
                        && scalar_type_of(root) == Some(expected_ty)
                    {
                        float_to_bits_src.insert(dst.0, (root, is_f64));
                    }
                } else if matches!(
                    inst.kind,
                    SelectedInstructionKind::BitsToFloat32 | SelectedInstructionKind::BitsToFloat64
                ) && inst.operands.len() == 2
                    && inst.operands[0].fixed_view.is_none()
                    && inst.operands[1].fixed_view.is_none()
                    && inst.operands[1].tied_to.is_none()
                    && !inst.operands[0].early_clobber
                    && !inst.operands[1].early_clobber
                    && is_pure_provenance(&inst.provenance)
                    && !has_protected_foreign_op(inst, protected_foreign_ops)
                {
                    let is_f64 = matches!(inst.kind, SelectedInstructionKind::BitsToFloat64);
                    let expected_ty = if is_f64 {
                        ScalarType::IeeeFloat(selected_instructions::IeeeFloatFormat::Binary64)
                    } else {
                        ScalarType::IeeeFloat(selected_instructions::IeeeFloatFormat::Binary32)
                    };
                    let src = inst.operands[0].virtual_register;
                    let dst = inst.operands[1].virtual_register;
                    let root_bits = copy_map.get(src.0).copied().unwrap_or(src);
                    if let Some(&(xmm_src, src_is_f64)) = float_to_bits_src.get(root_bits.0)
                        && src_is_f64 == is_f64
                        && xmm_src != dst
                        && !is_multi_def(dst)
                        && !is_fixed_entry(dst)
                        && scalar_type_of(dst) == Some(expected_ty)
                        && reg_class_of(xmm_src) == reg_class_of(dst)
                        && (num_blocks == 1 || vreg_single_block.get(dst.0) == Some(&b_idx))
                    {
                        copy_map.insert(dst.0, xmm_src);
                        has_copy = true;
                    }
                }
                if matches!(
                    inst.kind,
                    SelectedInstructionKind::CopyI64
                        | SelectedInstructionKind::PackedCopy128Reg
                        | SelectedInstructionKind::PackedCopy512Reg
                        | SelectedInstructionKind::PackedCopy256Reg
                ) && inst.operands.len() == 2
                    && inst.operands[0].fixed_view.is_none()
                    && inst.operands[1].fixed_view.is_none()
                    && inst.operands[1].tied_to.is_none()
                    && !inst.operands[0].early_clobber
                    && !inst.operands[1].early_clobber
                    && !inst.provenance.has_any_obligations()
                    && ((matches!(inst.kind, SelectedInstructionKind::CopyI64)
                        && !matches!(block.origin, SelectedBlockOrigin::EdgeTransfer { .. }))
                        || (matches!(
                            inst.kind,
                            SelectedInstructionKind::PackedCopy128Reg
                                | SelectedInstructionKind::PackedCopy512Reg
                                | SelectedInstructionKind::PackedCopy256Reg
                        ) && inst.provenance.edges.is_empty()))
                    && !has_protected_foreign_op(inst, protected_foreign_ops)
                {
                    let src = inst.operands[0].virtual_register;
                    let dst = inst.operands[1].virtual_register;
                    let root = copy_map.get(src.0).copied().unwrap_or(src);
                    let root_safe = !is_fixed_entry(root)
                        || (!is_hard_fixed(root)
                            && !defined_in_block.contains(root.0)
                            && last_use_in_block.get(dst.0).copied().is_some_and(|du| {
                                last_use_in_block
                                    .get(root.0)
                                    .copied()
                                    .is_some_and(|ru| du <= ru)
                            }));
                    if src != dst
                        && root != dst
                        && !is_multi_def(src)
                        && !is_multi_def(root)
                        && !is_multi_def(dst)
                        && root_safe
                        && !is_fixed_entry(dst)
                        && reg_class_of(root) == reg_class_of(dst)
                        && (num_blocks == 1 || vreg_single_block.get(dst.0) == Some(&b_idx))
                    {
                        copy_map.insert(dst.0, root);
                        has_copy = true;
                    }
                } else if matches!(inst.kind, SelectedInstructionKind::ByteViewAddress)
                    && inst.operands.len() == 3
                    && inst.operands[0].fixed_view.is_none()
                    && inst.operands[1].fixed_view.is_none()
                    && inst.operands[2].fixed_view.is_none()
                    && inst.operands[2].tied_to.is_none()
                    && !inst.operands[0].early_clobber
                    && !inst.operands[1].early_clobber
                    && !inst.operands[2].early_clobber
                    && is_pure_scalar_provenance(&inst.provenance)
                    && !has_protected_foreign_op(inst, protected_foreign_ops)
                {
                    let a = copy_map
                        .get(inst.operands[0].virtual_register.0)
                        .copied()
                        .unwrap_or(inst.operands[0].virtual_register);
                    let b = copy_map
                        .get(inst.operands[1].virtual_register.0)
                        .copied()
                        .unwrap_or(inst.operands[1].virtual_register);
                    let dst = inst.operands[2].virtual_register;
                    if !is_multi_def(a)
                        && !is_multi_def(b)
                        && !is_multi_def(dst)
                        && !is_fixed_entry(dst)
                    {
                        let key = (a, b);
                        if let Some(prev) = known_byte_view_addrs.lookup_or_insert(key, dst)
                            && prev != dst
                            && !is_fixed_entry(prev)
                            && reg_class_of(prev) == reg_class_of(dst)
                            && (num_blocks == 1 || vreg_single_block.get(dst.0) == Some(&b_idx))
                        {
                            copy_map.insert(dst.0, prev);
                            has_copy = true;
                        }
                    }
                } else if let SelectedInstructionKind::Load64Frame { slot, byte_offset } = inst.kind
                {
                    if !inst.operands.is_empty()
                        && inst.operands[0].access == RegisterOperandAccess::Def
                        && inst.operands[0].fixed_view.is_none()
                        && inst.operands[0].tied_to.is_none()
                        && !inst.operands[0].early_clobber
                        && inst.operands[1..].iter().all(|o| {
                            !matches!(
                                o.access,
                                RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
                            )
                        })
                        && (is_pure_provenance(&inst.provenance)
                            || (plain_reads.get(inst.id.0) == Some(&true)
                                && !inst.provenance.has_any_obligations()
                                && inst.provenance.edges.is_empty()
                                && inst.implicit_uses.is_empty()
                                && inst.implicit_defs.is_empty()
                                && inst.clobbers.is_empty()))
                        && !obligation_read_insts.contains(inst.id.0)
                        && !has_protected_foreign_op(inst, protected_foreign_ops)
                    {
                        let dst = inst.operands[0].virtual_register;
                        if !is_multi_def(dst) && !is_fixed_entry(dst) {
                            let key = (slot, byte_offset, 8u8);
                            if let Some(prev) = known_frame_loads.lookup_or_insert(key, dst) {
                                let root = copy_map.get(prev.0).copied().unwrap_or(prev);
                                if prev != dst
                                    && !is_fixed_entry(root)
                                    && reg_class_of(root) == reg_class_of(dst)
                                    && (num_blocks == 1
                                        || vreg_single_block.get(dst.0) == Some(&b_idx))
                                {
                                    copy_map.insert(dst.0, root);
                                    has_copy = true;
                                    cse_removable_loads.insert(inst.id.0);
                                }
                            }
                        }
                    }
                } else if let SelectedInstructionKind::Load64 { byte_offset }
                | SelectedInstructionKind::PackedLoad128 { byte_offset }
                | SelectedInstructionKind::PackedLoad512 { byte_offset }
                | SelectedInstructionKind::PackedLoad256 { byte_offset } = inst.kind
                {
                    let width = inst
                        .kind
                        .pointer_access()
                        .expect("branch matches Load64/PackedLoad128/PackedLoad256")
                        .2 as u8;
                    if inst.operands.len() == 2
                        && inst.operands[0].fixed_view.is_none()
                        && inst.operands[1].fixed_view.is_none()
                        && inst.operands[1].tied_to.is_none()
                        && !inst.operands[0].early_clobber
                        && !inst.operands[1].early_clobber
                        && (is_pure_provenance(&inst.provenance)
                            || (plain_reads.get(inst.id.0) == Some(&true)
                                && !inst.provenance.has_any_obligations()
                                && inst.provenance.edges.is_empty()
                                && inst.operands[0].access == RegisterOperandAccess::Use
                                && inst.operands[1].access == RegisterOperandAccess::Def
                                && inst.implicit_uses.is_empty()
                                && inst.implicit_defs.is_empty()
                                && inst.clobbers.is_empty()
                                && view_desc_load_key(inst).is_none()))
                        && !obligation_read_insts.contains(inst.id.0)
                        && !has_protected_foreign_op(inst, protected_foreign_ops)
                    {
                        let dst = inst.operands[1].virtual_register;
                        if let Some(&(slot, base_off)) =
                            frame_slot_ptr.get(inst.operands[0].virtual_register.0)
                            && let Some(total_off) = base_off.checked_add(byte_offset)
                        {
                            if !is_multi_def(dst) && !is_fixed_entry(dst) {
                                let key = (slot, total_off, width);
                                if let Some(prev) = known_frame_loads.lookup_or_insert(key, dst) {
                                    let root = copy_map.get(prev.0).copied().unwrap_or(prev);
                                    if prev != dst
                                        && !is_fixed_entry(root)
                                        && reg_class_of(root) == reg_class_of(dst)
                                        && (num_blocks == 1
                                            || vreg_single_block.get(dst.0) == Some(&b_idx))
                                    {
                                        copy_map.insert(dst.0, root);
                                        has_copy = true;
                                    }
                                }
                            }
                        } else if let Some(view_key) = view_desc_load_key(inst)
                            && !is_multi_def(dst)
                            && !is_fixed_entry(dst)
                        {
                            if let Some(prev) = known_view_loads.lookup_or_insert(view_key, dst) {
                                let root = copy_map.get(prev.0).copied().unwrap_or(prev);
                                if prev != dst
                                    && !is_fixed_entry(root)
                                    && reg_class_of(root) == reg_class_of(dst)
                                    && (num_blocks == 1
                                        || vreg_single_block.get(dst.0) == Some(&b_idx))
                                {
                                    copy_map.insert(dst.0, root);
                                    has_copy = true;
                                }
                            }
                        } else if !is_multi_def(dst) && !is_fixed_entry(dst) {
                            let raw_ptr = inst.operands[0].virtual_register;
                            let ptr = copy_map.get(raw_ptr.0).copied().unwrap_or(raw_ptr);
                            if !is_multi_def(ptr) {
                                let key = (ptr, byte_offset, width);
                                if let Some(prev) = known_ptr_loads.lookup_or_insert(key, dst) {
                                    let root = copy_map.get(prev.0).copied().unwrap_or(prev);
                                    if prev != dst
                                        && !is_fixed_entry(root)
                                        && reg_class_of(root) == reg_class_of(dst)
                                        && (num_blocks == 1
                                            || vreg_single_block.get(dst.0) == Some(&b_idx))
                                    {
                                        copy_map.insert(dst.0, root);
                                        has_copy = true;
                                        cse_removable_loads.insert(inst.id.0);
                                    }
                                }
                            }
                        }
                    }
                } else if let SelectedInstructionKind::PackedStore512 { byte_offset }
                | SelectedInstructionKind::PackedStore256 { byte_offset }
                | SelectedInstructionKind::PackedStore128 { byte_offset }
                | SelectedInstructionKind::Store {
                    byte_offset,
                    byte_size: 8,
                } = inst.kind
                {
                    let width = inst
                        .kind
                        .pointer_access()
                        .expect("branch matches PackedStore256/PackedStore128/Store(8)")
                        .2 as u8;
                    if let Some(&(slot, base_off)) = inst
                        .operands
                        .first()
                        .and_then(|o| frame_slot_ptr.get(o.virtual_register.0))
                    {
                        if is_escaped_slot(&slot) {
                            known_ptr_loads.clear();
                        }
                        if let Some(total_off) = base_off.checked_add(byte_offset) {
                            let write_width = u32::from(width);
                            known_frame_loads.retain(|&(s, o, lw), _| {
                                s != slot || disjoint_frame_range(o, lw, total_off, write_width)
                            });
                            if allow_store_forwarding
                                && inst.operands.len() == 2
                                && inst.operands[0].access == RegisterOperandAccess::Use
                                && inst.operands[1].access == RegisterOperandAccess::Use
                                && inst.operands[0].fixed_view.is_none()
                                && inst.operands[1].fixed_view.is_none()
                                && !inst.operands[0].early_clobber
                                && !inst.operands[1].early_clobber
                            {
                                let src = inst.operands[1].virtual_register;
                                let root = copy_map.get(src.0).copied().unwrap_or(src);
                                if !is_multi_def(root) && !is_fixed_entry(root) {
                                    known_frame_loads.insert((slot, total_off, width), root);
                                }
                            }
                        } else {
                            if !known_frame_loads.is_empty() {
                                known_frame_loads.retain(|&(s, _, _), _| s != slot);
                            }
                        }
                    } else {
                        if !known_frame_loads.is_empty() && !escaped_slots_slice.is_empty() {
                            known_frame_loads.retain(|&(s, _, _), _| !is_escaped_slot(&s));
                        }
                        if let Some(address) = inst.operands.first()
                            && address.access == RegisterOperandAccess::Use
                        {
                            let raw = address.virtual_register;
                            let base = copy_map.get(raw.0).copied().unwrap_or(raw);
                            known_ptr_loads.retain(|&load, _| {
                                !is_multi_def(base)
                                    && disjoint_pointer_access(load, (base, byte_offset, width))
                            });
                        } else {
                            known_ptr_loads.clear();
                        }
                    }
                    if let Some(info) = ptr_info
                        && let Some(&(licm::LicmPtrRoot::StructuralParam { place, .. }, _)) = inst
                            .operands
                            .first()
                            .and_then(|o| info.origins.get(&o.virtual_register))
                    {
                        known_view_loads.retain(|&(p, _), _| p != place);
                    }
                    if !write_place_pairs.is_empty() && !known_view_loads.is_empty() {
                        known_view_loads.retain(|&(p, _), _| !has_written_place(inst.id, p));
                    }
                } else if let SelectedInstructionKind::Store64 { slot, byte_offset } = inst.kind {
                    if !known_frame_loads.is_empty() {
                        known_frame_loads.retain(|&(s, o, lw), _| {
                            s != slot || disjoint_frame_range(o, lw, byte_offset, 8)
                        });
                    }
                    if is_escaped_slot(&slot) {
                        known_ptr_loads.clear();
                    }
                    if allow_store_forwarding
                        && !inst.operands.is_empty()
                        && inst.operands[0].access == RegisterOperandAccess::Use
                        && inst.operands[0].fixed_view.is_none()
                        && !inst.operands[0].early_clobber
                    {
                        let src = inst.operands[0].virtual_register;
                        let root = copy_map.get(src.0).copied().unwrap_or(src);
                        if !is_multi_def(root) && !is_fixed_entry(root) {
                            known_frame_loads.insert((slot, byte_offset, 8), root);
                        }
                    }
                    if !write_place_pairs.is_empty() && !known_view_loads.is_empty() {
                        known_view_loads.retain(|&(p, _), _| !has_written_place(inst.id, p));
                    }
                } else if let Some((slot, true, ..)) = direct_frame_access(&inst.kind) {
                    if !known_frame_loads.is_empty() {
                        known_frame_loads.retain(|&(s, _, _), _| s != slot);
                    }
                    if is_escaped_slot(&slot) {
                        known_ptr_loads.clear();
                    }
                    if !write_place_pairs.is_empty() && !known_view_loads.is_empty() {
                        known_view_loads.retain(|&(p, _), _| !has_written_place(inst.id, p));
                    }
                } else if pointer_access(&inst.kind).is_some_and(|(writes, ..)| writes)
                    || matches!(
                        inst.kind,
                        SelectedInstructionKind::CopyBytes | SelectedInstructionKind::ZeroBytes
                    )
                {
                    let dst_idx =
                        usize::from(matches!(inst.kind, SelectedInstructionKind::CopyBytes));
                    if let Some(&(slot, base_off)) = inst
                        .operands
                        .get(dst_idx)
                        .and_then(|o| frame_slot_ptr.get(o.virtual_register.0))
                    {
                        if let Some((true, byte_offset, width)) = pointer_access(&inst.kind)
                            && let Some(total_off) = base_off.checked_add(byte_offset)
                            && let Ok(w32) = u32::try_from(width)
                        {
                            known_frame_loads.retain(|&(s, o, lw), _| {
                                s != slot || disjoint_frame_range(o, lw, total_off, w32)
                            });
                        } else {
                            if !known_frame_loads.is_empty() {
                                known_frame_loads.retain(|&(s, _, _), _| s != slot);
                            }
                        }
                        if is_escaped_slot(&slot) {
                            known_ptr_loads.clear();
                        }
                    } else {
                        if !known_frame_loads.is_empty() && !escaped_slots_slice.is_empty() {
                            known_frame_loads.retain(|&(s, _, _), _| !is_escaped_slot(&s));
                        }
                        known_ptr_loads.clear();
                    }
                    if let Some(info) = ptr_info
                        && let Some(&(licm::LicmPtrRoot::StructuralParam { place, .. }, _)) = inst
                            .operands
                            .get(dst_idx)
                            .and_then(|o| info.origins.get(&o.virtual_register))
                    {
                        known_view_loads.retain(|&(p, _), _| p != place);
                    }
                    if !write_place_pairs.is_empty() && !known_view_loads.is_empty() {
                        known_view_loads.retain(|&(p, _), _| !has_written_place(inst.id, p));
                    }
                } else if let Some(spec) = packed_op_spec(&inst.kind) {
                    if let Some(&(slot, _)) = inst
                        .operands
                        .get(spec.in_count)
                        .and_then(|o| frame_slot_ptr.get(o.virtual_register.0))
                    {
                        if !known_frame_loads.is_empty() {
                            known_frame_loads.retain(|&(s, _, _), _| s != slot);
                        }
                        if is_escaped_slot(&slot) {
                            known_ptr_loads.clear();
                        }
                    } else {
                        if !known_frame_loads.is_empty() && !escaped_slots_slice.is_empty() {
                            known_frame_loads.retain(|&(s, _, _), _| !is_escaped_slot(&s));
                        }
                        known_ptr_loads.clear();
                    }
                    if let Some(info) = ptr_info
                        && let Some(&(licm::LicmPtrRoot::StructuralParam { place, .. }, _)) = inst
                            .operands
                            .get(spec.in_count)
                            .and_then(|o| info.origins.get(&o.virtual_register))
                    {
                        known_view_loads.retain(|&(p, _), _| p != place);
                    }
                    if !write_place_pairs.is_empty() && !known_view_loads.is_empty() {
                        known_view_loads.retain(|&(p, _), _| !has_written_place(inst.id, p));
                    }
                } else if !inst.kind.preserves_external_loads() {
                    known_frame_loads.clear();
                    known_ptr_loads.clear();
                    known_view_loads.clear();
                }
            }
            if has_copy || has_ext {
                for inst in &mut block.instructions {
                    if has_copy {
                        let mut tied_mask = 0u64;
                        let mut high_tied: Vec<usize> = Vec::new();
                        for o in &inst.operands {
                            if let Some(tied) = o.tied_to {
                                let pos = usize::from(tied);
                                if pos < 64 {
                                    tied_mask |= 1u64 << pos;
                                } else {
                                    high_tied.push(pos);
                                }
                            }
                        }
                        let is_exact_arithmetic = matches!(
                            inst.kind,
                            SelectedInstructionKind::ExactAddI64 { .. }
                                | SelectedInstructionKind::ExactSubtractI64 { .. }
                                | SelectedInstructionKind::ExactMultiplyI64 { .. }
                                | SelectedInstructionKind::ExactAddI64Immediate { .. }
                                | SelectedInstructionKind::ExactSubtractI64Immediate { .. }
                                | SelectedInstructionKind::ExactMultiplyI64Immediate { .. }
                                | SelectedInstructionKind::ExactDivideU64 { .. }
                                | SelectedInstructionKind::ExactDivideI64 { .. }
                                | SelectedInstructionKind::ExactRemainderU64 { .. }
                                | SelectedInstructionKind::ExactRemainderI64 { .. }
                                | SelectedInstructionKind::ExactShiftLeftI64 { .. }
                                | SelectedInstructionKind::ExactShiftRightI64 { .. }
                                | SelectedInstructionKind::ExactShiftRightU64 { .. }
                        );
                        for (op_pos, op) in inst.operands.iter_mut().enumerate() {
                            let is_tied_source = if op_pos < 64 {
                                (tied_mask & (1u64 << op_pos)) != 0
                            } else {
                                high_tied.contains(&op_pos)
                            };
                            if matches!(op.access, RegisterOperandAccess::Use)
                                && op.fixed_view.is_none()
                                && op.tied_to.is_none()
                                && !is_tied_source
                                && let Some(&rep) = copy_map.get(op.virtual_register.0)
                                && (!is_exact_arithmetic
                                    || source_value_of(op.virtual_register).is_none()
                                    || source_value_of(op.virtual_register) == source_value_of(rep))
                            {
                                op.virtual_register = rep;
                                changed = true;
                                operands_changed = true;
                            }
                        }
                    }
                    if has_ext {
                        #[allow(clippy::wildcard_enum_match_arm)]
                        // Targeted narrow-store extension bypass; unmatched instructions keep their original operands.
                        let narrow_store: Option<(usize, u8)> = match inst.kind {
                            SelectedInstructionKind::Store { byte_size, .. }
                                if byte_size < 8 && inst.operands.len() == 2 =>
                            {
                                Some((1, byte_size))
                            }
                            SelectedInstructionKind::StoreIndexed { byte_size, .. }
                                if byte_size < 8 && inst.operands.len() == 3 =>
                            {
                                Some((2, byte_size))
                            }
                            SelectedInstructionKind::Store8Frame { .. }
                                if !inst.operands.is_empty() =>
                            {
                                Some((0, 1))
                            }
                            SelectedInstructionKind::Store16Frame { .. }
                                if !inst.operands.is_empty() =>
                            {
                                Some((0, 2))
                            }
                            SelectedInstructionKind::Store32Frame { .. }
                                if !inst.operands.is_empty() =>
                            {
                                Some((0, 4))
                            }
                            _ => None,
                        };
                        if let Some((val_idx, store_bytes)) = narrow_store {
                            let op = &mut inst.operands[val_idx];
                            if matches!(op.access, RegisterOperandAccess::Use)
                                && op.fixed_view.is_none()
                                && op.tied_to.is_none()
                                && let Some(&(raw_src, ext_bytes)) =
                                    ext_source.get(op.virtual_register.0)
                                && store_bytes <= ext_bytes
                                && reg_class_of(raw_src) == reg_class_of(op.virtual_register)
                            {
                                op.virtual_register = raw_src;
                                changed = true;
                                operands_changed = true;
                            }
                        }
                    }
                }
            }
        }

        // Compute global Use set across all instructions, terminators, and successor transports.
        collect_used_vregs_into(function, used);
        // Protect origin instructions of still-used virtual registers so
        // `prune_dead_metadata` never drops a live register whose origin
        // instruction was removed. Once a register is unused, its defining
        // CopyI64/Load/Store is free to be eliminated.
        protected_origin_insts.clear();
        for r in &function.virtual_registers {
            if !used.contains(r.id.0) {
                continue;
            }
            match r.origin {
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

        for block in &mut function.blocks {
            if has_settlements && settled_blocks.contains(block.id.0) {
                continue;
            }
            let orig_len = block.instructions.len();
            let can_transfer_to_term = !matches!(
                block.terminator,
                SelectedTerminator::OperationInvokeNoNormal { .. }
                    | SelectedTerminator::OperationTrap { .. }
            ) && !terminator_successors(&block.terminator)
                .iter()
                .any(|s| matches!(s.role, SelectedSuccessorRole::OperationContinuation { .. }));
            let can_transfer_edges_to_term = can_transfer_to_term
                && matches!(block.origin, SelectedBlockOrigin::EdgeTransfer { .. })
                && matches!(block.terminator, SelectedTerminator::Jump { .. });
            // Lazily check whether a surviving instruction can absorb work/edge
            // provenance only when a dead instruction actually requires transfer.
            let mut has_transfer_host_checked: Option<bool> = None;
            let mut compute_has_transfer_host = |instructions: &[SelectedInstruction]| -> bool {
                *has_transfer_host_checked.get_or_insert_with(|| {
                    instructions.iter().any(|inst| {
                        if !is_provenance_transfer_host(inst) {
                            return false;
                        }
                        let protected = protected_origin_insts.contains(inst.id.0)
                            || obligation_read_insts.contains(inst.id.0)
                            || (!protected_foreign_ops.is_empty()
                                && inst
                                    .provenance
                                    .operations
                                    .iter()
                                    .any(|op| protected_foreign_ops.binary_search(op).is_ok()));
                        let mut has_any_def = false;
                        let mut has_live_def = false;
                        for op in &inst.operands {
                            if matches!(
                                op.access,
                                RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                            ) {
                                has_any_def = true;
                                if used.contains(op.virtual_register.0)
                                    || is_multi_def(op.virtual_register)
                                {
                                    has_live_def = true;
                                    break;
                                }
                            }
                        }
                        if protected || !has_any_def || has_live_def {
                            return true;
                        }
                        let removable_load = (pointer_access(&inst.kind)
                            .is_some_and(|(writes, ..)| !writes)
                            && ((!inst.operands.is_empty()
                                && frame_slot_ptr
                                    .contains_key(inst.operands[0].virtual_register.0))
                                || is_folded_ext_load(inst.id)
                                || cse_removable_loads.contains(inst.id.0)
                                || view_desc_load_key(inst).is_some()))
                            || (matches!(
                                inst.kind,
                                SelectedInstructionKind::Load32Indexed
                                    | SelectedInstructionKind::Load64Indexed
                            ) && is_folded_ext_load(inst.id))
                            || (matches!(inst.kind, SelectedInstructionKind::Load64Frame { .. })
                                && cse_removable_loads.contains(inst.id.0));
                        register_op_purity(&inst.kind).is_none() && !removable_load
                    })
                })
            };
            let mut transferred_provs: Vec<SelectedInstructionProvenance> = Vec::new();
            let mut drop_indices: Vec<usize> = Vec::new();
            for inst_idx in 0..orig_len {
                let (dead_candidate, purity, needs_work_transfer, needs_edge_transfer) = {
                    let inst = &block.instructions[inst_idx];
                    let protected = protected_origin_insts.contains(inst.id.0)
                        || obligation_read_insts.contains(inst.id.0)
                        || (!protected_foreign_ops.is_empty()
                            && inst
                                .provenance
                                .operations
                                .iter()
                                .any(|op| protected_foreign_ops.binary_search(op).is_ok()));
                    if protected {
                        continue;
                    }
                    let mut has_any_def = false;
                    let mut has_live_def = false;
                    for op in &inst.operands {
                        if matches!(
                            op.access,
                            RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                        ) {
                            has_any_def = true;
                            if used.contains(op.virtual_register.0)
                                || is_multi_def(op.virtual_register)
                            {
                                has_live_def = true;
                                break;
                            }
                        }
                    }
                    // Instructions with no explicit Def/UseDef operands exist solely
                    // for their implicit or memory effects and must never be dropped by DCE.
                    if !has_any_def || has_live_def {
                        continue;
                    }
                    let purity = register_op_purity(&inst.kind);
                    let removable = purity.is_some()
                        || (pointer_access(&inst.kind).is_some_and(|(writes, ..)| !writes)
                            && ((!inst.operands.is_empty()
                                && frame_slot_ptr
                                    .contains_key(inst.operands[0].virtual_register.0))
                                || is_folded_ext_load(inst.id)
                                || cse_removable_loads.contains(inst.id.0)
                                || view_desc_load_key(inst).is_some()))
                        || (matches!(
                            inst.kind,
                            SelectedInstructionKind::Load32Indexed
                                | SelectedInstructionKind::Load64Indexed
                        ) && is_folded_ext_load(inst.id))
                        || (matches!(inst.kind, SelectedInstructionKind::Load64Frame { .. })
                            && cse_removable_loads.contains(inst.id.0));
                    if !removable {
                        continue;
                    }
                    let pure_prov = is_pure_provenance(&inst.provenance);
                    (
                        true,
                        purity,
                        !pure_prov,
                        !pure_prov && !inst.provenance.edges.is_empty(),
                    )
                };
                if !dead_candidate {
                    continue;
                }
                let transfer_provenance = if !needs_work_transfer {
                    false
                } else {
                    let can_work =
                        can_transfer_to_term || compute_has_transfer_host(&block.instructions);
                    let can_edges = !needs_edge_transfer
                        || can_transfer_edges_to_term
                        || compute_has_transfer_host(&block.instructions);
                    if can_work && can_edges {
                        true
                    } else if purity == Some(true)
                        && is_pure_scalar_provenance(&block.instructions[inst_idx].provenance)
                    {
                        false
                    } else {
                        continue;
                    }
                };
                if purity.is_none() {
                    deleted_memory_inst = true;
                }
                if transfer_provenance {
                    transferred_provs
                        .push(std::mem::take(&mut block.instructions[inst_idx].provenance));
                }
                drop_indices.push(inst_idx);
            }
            if !drop_indices.is_empty() {
                let mut drop_pos = 0usize;
                let mut write = 0usize;
                for read in 0..orig_len {
                    if drop_pos < drop_indices.len() && drop_indices[drop_pos] == read {
                        drop_pos += 1;
                    } else {
                        if write != read {
                            block.instructions.swap(write, read);
                        }
                        write += 1;
                    }
                }
                block.instructions.truncate(write);
            }
            if !transferred_provs.is_empty() {
                let mut to_term = Vec::new();
                let mut to_host = Vec::new();
                for p in transferred_provs {
                    let term_ok = if p.edges.is_empty() {
                        can_transfer_to_term
                    } else {
                        can_transfer_edges_to_term
                    };
                    if term_ok {
                        to_term.push(p);
                    } else {
                        to_host.push(p);
                    }
                }
                if !to_term.is_empty() {
                    let tp = term_prov_mut(&mut block.terminator);
                    merge_transfers(tp, to_term);
                }
                if !to_host.is_empty() {
                    let is_removable_local_store = |inst: &SelectedInstruction| -> bool {
                        let frame_slot = match inst.kind.writes_frame_slot() {
                            Some(FrameStorageSlotId::Local(local)) => Some(local),
                            Some(
                                FrameStorageSlotId::Incoming { .. }
                                | FrameStorageSlotId::Outgoing(_)
                                | FrameStorageSlotId::ActivationBase,
                            )
                            | None => pointer_access(&inst.kind)
                                .filter(|&(writes, ..)| writes)
                                .and_then(|_| inst.operands.first())
                                .and_then(|op| frame_slot_ptr.get(op.virtual_register.0))
                                .and_then(|&(slot, _)| match slot {
                                    FrameStorageSlotId::Local(local) => Some(local),
                                    FrameStorageSlotId::Incoming { .. }
                                    | FrameStorageSlotId::Outgoing(_)
                                    | FrameStorageSlotId::ActivationBase => None,
                                }),
                        };
                        frame_slot.is_some_and(|slot| non_escaping_slots.contains(&slot))
                    };
                    let host_idx = block
                        .instructions
                        .iter()
                        .rposition(|inst| {
                            is_provenance_transfer_host(inst) && !is_removable_local_store(inst)
                        })
                        .or_else(|| {
                            block
                                .instructions
                                .iter()
                                .rposition(is_provenance_transfer_host)
                        });
                    if let Some(idx) = host_idx {
                        let host = &mut block.instructions[idx];
                        merge_transfers(&mut host.provenance, to_host);
                    }
                }
            }
            if block.instructions.len() != orig_len {
                changed = true;
            }
        }
        if operands_changed || deleted_memory_inst {
            need_dead_store_pass = true;
        }
        if need_dead_store_pass {
            need_dead_store_pass = false;
            if !slot_sizes.is_empty() && has_any_store_or_zero {
                collect_const_u64_into(function, is_multi_def, const_u64);
                if !non_escaping_slots.is_empty()
                    && eliminate_dead_local_stores_cfg_with_scratch(
                        function,
                        slot_sizes,
                        non_escaping_slots,
                        frame_slot_ptr,
                        structural_edge_read_slots,
                        const_u64,
                        protected_origin_insts,
                        &mut scratch.dse_scratch,
                    )
                {
                    changed = true;
                }
                if eliminate_entry_block_dead_zero_init(
                    function,
                    slot_sizes,
                    frame_slot_ptr,
                    is_multi_def,
                    const_u64,
                    protected_origin_insts,
                ) {
                    changed = true;
                }
            }
        }
        if may_have_et_binding {
            let (et_changed, has_active) =
                slot_analysis::clear_dead_edge_transfer_structural_bindings_with_scratch(
                    function,
                    non_escaping_slots,
                    frame_slot_ptr,
                    &mut scratch.et_accessed_slots,
                );
            may_have_et_binding = has_active;
            if et_changed {
                changed = true;
                need_dead_store_pass = true;
            }
        }

        if changed {
            any_changed = true;
        }
        need_ptr_rebuild = operands_changed;
        need_single_block_rebuild = operands_changed;
        if !changed {
            break;
        }
    }
    any_changed
}

pub(super) fn collect_used_vregs_into(function: &SelectedFunction, used: &mut StampSet) {
    used.clear();
    used.prepare_len(function.virtual_registers.len());
    for reg in &function.virtual_registers {
        if let VirtualRegisterOrigin::SpillAddress { register, .. } = reg.origin {
            used.insert(register.0);
        }
    }
    for slot in &function.local_storage_slots {
        if let LocalStorageSlotId::Spill { register } = slot.id {
            used.insert(register.0);
        }
    }
    for access in &function.memory_accesses {
        if let Some(register) = spill_register_of_memory_access(access.role) {
            used.insert(register.0);
        }
    }
    for block in &function.blocks {
        for inst in &block.instructions {
            for op in &inst.operands {
                if matches!(
                    op.access,
                    RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
                ) {
                    used.insert(op.virtual_register.0);
                }
            }
        }
        let term = terminator_instruction(&block.terminator);
        for op in &term.operands {
            used.insert(op.virtual_register.0);
        }
        for succ in terminator_successors(&block.terminator) {
            successor_registers(succ, |role, register| {
                if !matches!(role, EdgeRegister::Parameter | EdgeRegister::CaseParameter) {
                    used.insert(register.0);
                }
            });
        }
    }
}

pub(super) fn collect_used_vregs(function: &SelectedFunction) -> StampSet {
    let mut used = StampSet::new();
    collect_used_vregs_into(function, &mut used);
    used
}

pub(super) fn reconcile_memory_accesses_with<'a>(
    function: &mut SelectedFunction,
    get_remap: impl Fn(SelectedInstructionId) -> Option<&'a [(bool, SelectedInstructionId)]>,
    is_deleted: impl Fn(SelectedInstructionId) -> bool,
) {
    let mut expanded = Vec::with_capacity(function.memory_accesses.len());
    for access in function.memory_accesses.drain(..) {
        if is_deleted(access.instruction) {
            continue;
        }
        if let Some(targets) = get_remap(access.instruction) {
            let is_write = matches!(
                access.role,
                SelectedMemoryAccessRole::WritePlace
                    | SelectedMemoryAccessRole::WriteBacking
                    | SelectedMemoryAccessRole::WriteBackingSpan
                    | SelectedMemoryAccessRole::WriteLocal { .. }
                    | SelectedMemoryAccessRole::WriteOutgoing { .. }
                    | SelectedMemoryAccessRole::WriteIndexedPrimitive { .. }
                    | SelectedMemoryAccessRole::WriteIndexedStructural { .. }
                    | SelectedMemoryAccessRole::WriteByteSpan { .. }
                    | SelectedMemoryAccessRole::WriteByteSequence { .. }
                    | SelectedMemoryAccessRole::WriteElementView { .. }
            );
            let mut assigned = false;
            for &(target_is_read, new_id) in targets {
                if target_is_read != is_write {
                    let mut cloned = access.clone();
                    cloned.instruction = new_id;
                    expanded.push(cloned);
                    assigned = true;
                    break;
                }
            }
            let _ = assigned;
        } else {
            expanded.push(access);
        }
    }

    let mut surviving_insts = StampSet::new();
    for block in &function.blocks {
        for inst in &block.instructions {
            surviving_insts.insert(inst.id.0);
        }
        surviving_insts.insert(terminator_instruction(&block.terminator).id.0);
    }
    expanded.retain(|access| surviving_insts.contains(access.instruction.0));
    function.memory_accesses = expanded;
}

pub(super) fn make_operands(
    row: &RegisterInstructionConstraint,
    vregs: &[VirtualRegisterId],
) -> Vec<SelectedOperand> {
    assert_eq!(row.operands.len(), vregs.len());
    row.operands
        .iter()
        .zip(vregs.iter().copied())
        .map(|(c, vreg)| SelectedOperand {
            operand: c.operand,
            virtual_register: vreg,
            access: c.access,
            class: c.class,
            fixed_view: c.fixed_view,
            tied_to: c.tied_to,
            early_clobber: c.early_clobber,
        })
        .collect()
}

pub(super) fn is_pure_provenance(p: &SelectedInstructionProvenance) -> bool {
    p.work.is_empty() && !p.has_any_obligations() && p.edges.is_empty()
}

pub(super) fn is_pure_scalar_provenance(p: &SelectedInstructionProvenance) -> bool {
    p.work.is_empty() && p.edges.is_empty()
}

fn is_provenance_transfer_host(inst: &SelectedInstruction) -> bool {
    !is_call_like_inst(&inst.kind)
        && !matches!(
            inst.kind,
            SelectedInstructionKind::NormalizedForeignCall { .. }
        )
}

pub(super) fn integer_value_to_u64(v: IntegerValue) -> Option<u64> {
    match v {
        IntegerValue::Signed(x) => i64::try_from(x).ok().map(|n| n as u64),
        IntegerValue::Unsigned(x) => u64::try_from(x).ok(),
    }
}

fn build_predecessor_csr(
    block_count: usize,
    succ_offsets: &[usize],
    succ_targets: &[usize],
) -> (Vec<usize>, Vec<usize>) {
    let mut write_cursors = Vec::new();
    let mut pred_offsets = Vec::new();
    let mut pred_targets = Vec::new();
    build_predecessor_csr_into(
        block_count,
        succ_offsets,
        succ_targets,
        &mut write_cursors,
        &mut pred_offsets,
        &mut pred_targets,
    );
    (pred_offsets, pred_targets)
}

fn build_predecessor_csr_into(
    block_count: usize,
    succ_offsets: &[usize],
    succ_targets: &[usize],
    write_cursors: &mut Vec<usize>,
    pred_offsets: &mut Vec<usize>,
    pred_targets: &mut Vec<usize>,
) {
    write_cursors.clear();
    write_cursors.resize(block_count, 0usize);
    for &target_block in succ_targets {
        write_cursors[target_block] += 1;
    }
    pred_offsets.clear();
    pred_offsets.reserve(block_count + 1);
    let mut running_offset = 0usize;
    for slot in write_cursors.iter_mut() {
        let count = *slot;
        *slot = running_offset;
        pred_offsets.push(running_offset);
        running_offset += count;
    }
    pred_offsets.push(running_offset);
    pred_targets.clear();
    pred_targets.resize(running_offset, 0usize);
    for block_index in 0..block_count {
        for &target_block in &succ_targets[succ_offsets[block_index]..succ_offsets[block_index + 1]]
        {
            let cursor = write_cursors[target_block];
            pred_targets[cursor] = block_index;
            write_cursors[target_block] = cursor + 1;
        }
    }
}

#[inline]
fn update_dead_store_liveness_block(
    block_index: usize,
    words_per_block: usize,
    succ_offsets: &[usize],
    succ_targets: &[usize],
    block_edge_reads: &[u64],
    block_gen: &[u64],
    block_not_kill: &[u64],
    live_in: &mut [u64],
    live_out: &mut [u64],
    cur_out_row: &mut [u64],
) -> bool {
    let block_range = block_index * words_per_block..(block_index + 1) * words_per_block;
    cur_out_row.copy_from_slice(&block_edge_reads[block_range.clone()]);
    let succ_start = succ_offsets[block_index];
    let succ_end = succ_offsets[block_index + 1];
    for &succ_block in &succ_targets[succ_start..succ_end] {
        let succ_in = &live_in[succ_block * words_per_block..(succ_block + 1) * words_per_block];
        for (dst, &src) in cur_out_row.iter_mut().zip(succ_in.iter()) {
            *dst |= src;
        }
    }
    live_out[block_range.clone()].copy_from_slice(cur_out_row);
    let gen_row = &block_gen[block_range.clone()];
    let not_kill_row = &block_not_kill[block_range.clone()];
    let block_in = &mut live_in[block_range];
    let mut live_in_changed = false;
    for word_index in 0..words_per_block {
        let next_word = (cur_out_row[word_index] & not_kill_row[word_index]) | gen_row[word_index];
        if next_word != block_in[word_index] {
            block_in[word_index] = next_word;
            live_in_changed = true;
        }
    }
    live_in_changed
}

fn solve_dead_store_liveness_worklist(
    block_count: usize,
    words_per_block: usize,
    succ_offsets: &[usize],
    succ_targets: &[usize],
    block_edge_reads: &[u64],
    block_gen: &[u64],
    block_not_kill: &[u64],
    live_in: &mut [u64],
    live_out: &mut [u64],
    cur_out_row: &mut [u64],
) {
    if block_count == 0 || words_per_block == 0 {
        return;
    }
    // Zero-allocation stack bitmask worklist for <= 64-block CFGs
    // (backported from `dead_local_stores.omg::solve_dead_local_store_liveness_worklist`).
    if block_count <= 64 {
        let mut pred_masks = [0u64; 64];
        for block_index in 0..block_count {
            let pred_bit = 1u64 << block_index;
            for &target_block in
                &succ_targets[succ_offsets[block_index]..succ_offsets[block_index + 1]]
            {
                pred_masks[target_block] |= pred_bit;
            }
        }
        let mut worklist = [0usize; 64];
        for (slot, block_index) in worklist[..block_count].iter_mut().enumerate() {
            *block_index = slot;
        }
        let mut worklist_len = block_count;
        let mut in_worklist_mask: u64 = if block_count == 64 {
            !0u64
        } else {
            (1u64 << block_count) - 1
        };
        while worklist_len > 0 {
            worklist_len -= 1;
            let block_index = worklist[worklist_len];
            in_worklist_mask &= !(1u64 << block_index);
            if update_dead_store_liveness_block(
                block_index,
                words_per_block,
                succ_offsets,
                succ_targets,
                block_edge_reads,
                block_gen,
                block_not_kill,
                live_in,
                live_out,
                cur_out_row,
            ) {
                let mut to_enqueue = pred_masks[block_index] & !in_worklist_mask;
                while to_enqueue != 0 {
                    let pred_block = to_enqueue.trailing_zeros() as usize;
                    let pred_bit = 1u64 << pred_block;
                    to_enqueue &= !pred_bit;
                    in_worklist_mask |= pred_bit;
                    worklist[worklist_len] = pred_block;
                    worklist_len += 1;
                }
            }
        }
        return;
    }

    let (pred_offsets, pred_targets) =
        build_predecessor_csr(block_count, succ_offsets, succ_targets);
    // Seed 0..block_count so LIFO pops visit blocks in reverse order first (1 pass on DAGs).
    let mut worklist: Vec<usize> = (0..block_count).collect();
    let mut in_worklist = vec![true; block_count];
    while let Some(block_index) = worklist.pop() {
        in_worklist[block_index] = false;
        if update_dead_store_liveness_block(
            block_index,
            words_per_block,
            succ_offsets,
            succ_targets,
            block_edge_reads,
            block_gen,
            block_not_kill,
            live_in,
            live_out,
            cur_out_row,
        ) {
            for &pred_block in
                &pred_targets[pred_offsets[block_index]..pred_offsets[block_index + 1]]
            {
                if !in_worklist[pred_block] {
                    in_worklist[pred_block] = true;
                    worklist.push(pred_block);
                }
            }
        }
    }
}

fn solve_protected_liveness_worklist(
    block_count: usize,
    words_per_block: usize,
    succ_offsets: &[usize],
    succ_targets: &[usize],
    pred_offsets: &[usize],
    pred_targets: &[usize],
    block_params: &[u64],
    protected_use_before_def: &[u64],
    protected_def: &[u64],
    protected_live_in: &mut [u64],
    protected_live_out: &mut [u64],
    worklist: &mut Vec<usize>,
    in_worklist: &mut [bool],
) {
    if block_count == 0 || words_per_block == 0 {
        return;
    }
    worklist.clear();
    worklist.extend(0..block_count);
    in_worklist.fill(true);
    while let Some(block_index) = worklist.pop() {
        in_worklist[block_index] = false;
        let block_row = block_index * words_per_block;
        let edge_start = succ_offsets[block_index];
        let edge_end = succ_offsets[block_index + 1];
        for &target_block in &succ_targets[edge_start..edge_end] {
            let target_row = target_block * words_per_block;
            for word_index in 0..words_per_block {
                let incoming = protected_live_in[target_row + word_index]
                    & !block_params[target_row + word_index];
                protected_live_out[block_row + word_index] |= incoming;
            }
        }
        let mut live_in_changed = false;
        for word_index in 0..words_per_block {
            let next_in = protected_use_before_def[block_row + word_index]
                | (protected_live_out[block_row + word_index]
                    & !protected_def[block_row + word_index]);
            let prev = protected_live_in[block_row + word_index];
            if (prev | next_in) != prev {
                protected_live_in[block_row + word_index] = prev | next_in;
                live_in_changed = true;
            }
        }
        if live_in_changed {
            for &pred_block in
                &pred_targets[pred_offsets[block_index]..pred_offsets[block_index + 1]]
            {
                if !in_worklist[pred_block] {
                    in_worklist[pred_block] = true;
                    worklist.push(pred_block);
                }
            }
        }
    }
}

#[cfg(test)]
mod pointer_load_tests {
    use super::*;

    #[test]
    fn only_disjoint_windows_on_the_same_pointer_survive_a_store() {
        let base = VirtualRegisterId(1);
        let other = VirtualRegisterId(2);
        let load = (base, 8, 8);
        assert!(disjoint_pointer_access(load, (base, 0, 8)));
        assert!(disjoint_pointer_access(load, (base, 16, 32)));
        assert!(!disjoint_pointer_access(load, (other, 0, 8)));
        assert!(!disjoint_pointer_access(load, (base, 8, 8)));
        assert!(!disjoint_pointer_access(load, (base, 1, 8)));
        assert!(!disjoint_pointer_access(load, (base, 15, 16)));
        assert!(!disjoint_pointer_access(load, (base, 0, 64)));
        assert!(!disjoint_pointer_access(
            (base, u32::MAX - 1, 8),
            (base, u32::MAX, 8),
        ));
    }

    #[test]
    fn disjoint_frame_range_avoids_u32_saturation_false_positives() {
        assert!(disjoint_frame_range(8, 8, 0, 8));
        assert!(disjoint_frame_range(8, 8, 16, 8));
        assert!(!disjoint_frame_range(8, 8, 12, 8));
        assert!(!disjoint_frame_range(u32::MAX - 1, 8, u32::MAX, 8));
        assert!(!disjoint_frame_range(u32::MAX, 8, u32::MAX - 1, 8));
        assert!(!disjoint_frame_range(8, 0, 16, 8));
        assert!(!disjoint_frame_range(8, 8, 16, 0));
    }
}

#[cfg(test)]
mod liveness_worklist_tests {
    use super::*;

    #[test]
    fn dead_store_liveness_worklist_handles_loop_backedge_and_kills() {
        // CFG: 0 -> 1, 1 -> {2, 3}, 2 -> 1 (backedge), 3 -> {}
        // Block 0: no gen, no kill
        // Block 1: kills bit 1 (not_kill = !0b10), gen = 0
        // Block 2: gen = bit 0 | bit 1 (0b11), edge read = bit 2 (0b100), kills nothing
        // Block 3: gen = bit 3 (0b1000), edge read = 0
        let succ_offsets = [0usize, 1, 3, 4, 4];
        let succ_targets = [1usize, 2, 3, 1];
        let block_edge_reads = [0u64, 0, 0b100, 0];
        let block_gen = [0u64, 0, 0b11, 0b1000];
        let block_not_kill = [!0u64, !0b10u64, !0u64, !0u64];
        let mut live_in = vec![0u64; 4];
        let mut live_out = vec![0u64; 4];
        let mut cur = vec![0u64; 1];
        solve_dead_store_liveness_worklist(
            4,
            1,
            &succ_offsets,
            &succ_targets,
            &block_edge_reads,
            &block_gen,
            &block_not_kill,
            &mut live_in,
            &mut live_out,
            &mut cur,
        );
        // Block 3: out=0, in=0b1000
        // Block 2: out=0b100 | in[1] = 0b1101, in = 0b1111
        // Block 1: out=in[2]|in[3] = 0b1111, in = (0b1111 & !0b10) = 0b1101
        // Block 0: out=in[1]=0b1101, in=0b1101
        assert_eq!(live_out, vec![0b1101, 0b1111, 0b1101, 0]);
        assert_eq!(live_in, vec![0b1101, 0b1101, 0b1111, 0b1000]);
    }

    #[test]
    fn dead_store_liveness_worklist_handles_large_csr_fallback() {
        // 66-block chain with a loop backedge 64 -> 1 and exit 64 -> 65 (exercises > 64 CSR path).
        let block_count = 66usize;
        let mut succ_offsets = Vec::with_capacity(block_count + 1);
        let mut succ_targets = Vec::new();
        for b in 0..block_count {
            succ_offsets.push(succ_targets.len());
            if b < 64 {
                succ_targets.push(b + 1);
            } else if b == 64 {
                succ_targets.push(1);
                succ_targets.push(65);
            }
        }
        succ_offsets.push(succ_targets.len());
        let block_edge_reads = vec![0u64; block_count];
        let mut block_gen = vec![0u64; block_count];
        let mut block_not_kill = vec![!0u64; block_count];
        block_not_kill[1] = !0b10u64;
        block_gen[64] = 0b11u64;
        block_gen[65] = 0b100u64;
        let mut live_in = vec![0u64; block_count];
        let mut live_out = vec![0u64; block_count];
        let mut cur = vec![0u64; 1];
        solve_dead_store_liveness_worklist(
            block_count,
            1,
            &succ_offsets,
            &succ_targets,
            &block_edge_reads,
            &block_gen,
            &block_not_kill,
            &mut live_in,
            &mut live_out,
            &mut cur,
        );
        assert_eq!(live_in[65], 0b100);
        assert_eq!(live_out[64], 0b101);
        assert_eq!(live_in[64], 0b111);
        assert_eq!(live_out[1], 0b111);
        assert_eq!(live_in[1], 0b101);
        assert_eq!(live_in[0], 0b101);
    }

    #[test]
    fn protected_liveness_worklist_respects_block_params_and_backedges() {
        // CFG: 0 -> 1, 1 -> {2, 3}, 2 -> 1, 3 -> {}
        // Block 1 has block_param = bit 0 (blocks propagation of bit 0 across edges into 1).
        // Block 2 uses bit 0 and bit 1, pre-seeded live_out bit 2 (edge argument).
        // Block 1 defines bit 2.
        let succ_offsets = [0usize, 1, 3, 4, 4];
        let succ_targets = [1usize, 2, 3, 1];
        let (pred_offsets, pred_targets) = build_predecessor_csr(4, &succ_offsets, &succ_targets);
        let block_params = [0u64, 0b001, 0, 0];
        let use_before_def = [0u64, 0, 0b011, 0b1000];
        let defs = [0u64, 0b100, 0, 0];
        let mut live_in = vec![0u64; 4];
        let mut live_out = vec![0u64, 0, 0b100, 0];
        let mut worklist = Vec::new();
        let mut in_worklist = vec![false; 4];
        solve_protected_liveness_worklist(
            4,
            1,
            &succ_offsets,
            &succ_targets,
            &pred_offsets,
            &pred_targets,
            &block_params,
            &use_before_def,
            &defs,
            &mut live_in,
            &mut live_out,
            &mut worklist,
            &mut in_worklist,
        );
        // Block 3: live_in = 0b1000
        // Block 1: receives bit 0,1,2 from 2 and bit 3 from 3 -> live_out[1] = 0b1111;
        //          defs bit 2 -> live_in[1] = 0b1011.
        // Incoming across edges into 1 masks out block_params[1] = 0b001 -> 0b1010.
        // Block 2: pre-seeded 0b100 | 0b1010 = 0b1110 -> live_in[2] = 0b1111.
        // Block 0: live_out[0] = 0b1010 -> live_in[0] = 0b1010.
        assert_eq!(live_out, vec![0b1010, 0b1111, 0b1110, 0]);
        assert_eq!(live_in, vec![0b1010, 0b1011, 0b1111, 0b1000]);
    }

    #[test]
    fn forward_split_store32_refuses_slot_escaping_on_successor_binding_or_borrowed_case() {
        let env = register_environment::baseline_target_register_environment(
            target::NativeTarget::linux_x64(),
        )
        .unwrap();
        let keys = env.selected_keys();
        let packed_keys = PackedRegKeys::from_keys(&keys, &env).unwrap();
        let gpr_class = env.constraint(keys.copy_i64).unwrap().operands[0].class;
        let vec_class = env.constraint(packed_keys.shuffle_reg).unwrap().operands[0].class;
        let slot = LocalStorageSlotId::Structural {
            place: semantic_vocabulary::PlaceId::new(1).unwrap(),
            operation: semantic_vocabulary::OperationId::new(1).unwrap(),
        };
        let target_b = semantic_vocabulary::BlockId::new(2).unwrap();
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let ptr_v = VirtualRegisterId(0);
        let lo_v = VirtualRegisterId(1);
        let hi_v = VirtualRegisterId(2);
        let load_v = VirtualRegisterId(3);
        let param_v = VirtualRegisterId(4);
        let mk_op = |ordinal, vreg, access| SelectedOperand {
            operand: ordinal,
            virtual_register: vreg,
            class: gpr_class,
            access,
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        };
        let mk_inst = |id, kind, constraint, operands| SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint,
            operands,
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        };
        let build_func = |escape_kind: u8| -> SelectedFunction {
            let mut bindings = Vec::new();
            let mut structural_case = None;
            if escape_kind == 1 {
                bindings.push(selected_instructions::SelectedValueBinding {
                    semantic: operation_operands::values::ValueBinding {
                        argument: semantic_vocabulary::ValueId::new(1).unwrap(),
                        parameter: semantic_vocabulary::ValueId::new(2).unwrap(),
                        scalar_type: u64_ty,
                    },
                    transport: selected_instructions::SelectedValueTransport::Registers {
                        argument: ptr_v,
                        parameter: param_v,
                    },
                });
            } else if escape_kind == 2 {
                structural_case = Some(selected_instructions::SelectedStructuralCaseEdge {
                    source: selected_instructions::SelectedCaseDispatchSource::Borrowed {
                        place: semantic_vocabulary::PlaceId::new(1).unwrap(),
                        pointer: ptr_v,
                        byte_size: 8,
                    },
                    case: semantic_vocabulary::StructuralCaseId::new(1).unwrap(),
                    case_tag: 0,
                    payloads: vec![],
                    cleanup_actions: vec![],
                });
            }
            SelectedFunction {
                contracts: std::sync::Arc::new(selected_instructions::SelectedFunctionContracts {
                    machine: semantic_vocabulary::MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: target_vocabulary::TerminalPsiProvenance::default(),
                    structural: None,
                    local_storage_slots: vec![selected_instructions::SelectedLocalStorageSlot {
                        id: slot,
                        byte_size: 8,
                        alignment: 8,
                        reason: selected_instructions::StackSlotReason::for_test_slot(slot),
                    }],
                    outgoing_arguments: vec![],
                    calls: vec![],
                    normalized_foreign_calls: vec![],
                    memory_accesses: vec![],
                    boundary_settlements: vec![],
                    structural_block_parameters: vec![],
                    virtual_registers: vec![ptr_v, lo_v, hi_v, load_v, param_v]
                        .into_iter()
                        .map(|id| VirtualRegister {
                            id,
                            scalar_type: u64_ty,
                            class: gpr_class,
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(0),
                                operand: 0,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        })
                        .collect(),
                }),
                entry_block: SelectedBlockId(0),
                blocks: vec![
                    selected_instructions::SelectedBlock {
                        id: SelectedBlockId(0),
                        origin: selected_instructions::SelectedBlockOrigin::Source(
                            semantic_vocabulary::BlockId::new(1).unwrap(),
                        ),
                        instructions: vec![
                            mk_inst(
                                0,
                                SelectedInstructionKind::FrameAddress {
                                    slot: FrameStorageSlotId::Local(slot),
                                    byte_offset: 0,
                                },
                                keys.copy_i64,
                                vec![mk_op(0, ptr_v, RegisterOperandAccess::Def)].into(),
                            ),
                            mk_inst(
                                1,
                                SelectedInstructionKind::Store {
                                    byte_size: 4,
                                    byte_offset: 0,
                                },
                                keys.copy_i64,
                                vec![
                                    mk_op(0, ptr_v, RegisterOperandAccess::Use),
                                    mk_op(1, lo_v, RegisterOperandAccess::Use),
                                ]
                                .into(),
                            ),
                            mk_inst(
                                2,
                                SelectedInstructionKind::Store {
                                    byte_size: 4,
                                    byte_offset: 4,
                                },
                                keys.copy_i64,
                                vec![
                                    mk_op(0, ptr_v, RegisterOperandAccess::Use),
                                    mk_op(1, hi_v, RegisterOperandAccess::Use),
                                ]
                                .into(),
                            ),
                            mk_inst(
                                3,
                                SelectedInstructionKind::Load64 { byte_offset: 0 },
                                keys.copy_i64,
                                vec![
                                    mk_op(0, ptr_v, RegisterOperandAccess::Use),
                                    mk_op(1, load_v, RegisterOperandAccess::Def),
                                ]
                                .into(),
                            ),
                        ],
                        terminator: SelectedTerminator::Jump {
                            instruction: mk_inst(
                                4,
                                SelectedInstructionKind::Jump,
                                keys.jump,
                                vec![].into(),
                            ),
                            successor: selected_instructions::SelectedSuccessor {
                                block: SelectedBlockId(1),
                                psi_edge: Some(semantic_vocabulary::EdgeId::new(1).unwrap()),
                                source_target: target_b,
                                role: SelectedSuccessorRole::Semantic,
                                bindings,
                                structural_bindings: vec![],
                                structural_case,
                                work: vec![],
                            },
                        },
                    },
                    selected_instructions::SelectedBlock {
                        id: SelectedBlockId(1),
                        origin: selected_instructions::SelectedBlockOrigin::Source(target_b),
                        instructions: vec![],
                        terminator: SelectedTerminator::Return {
                            instruction: mk_inst(
                                5,
                                SelectedInstructionKind::ReturnUnit,
                                keys.return_unit,
                                vec![].into(),
                            ),
                            psi_return_edge: semantic_vocabulary::EdgeId::new(2).unwrap(),
                        },
                    },
                ]
                .into(),
            }
        };

        // Positive control: non-escaping slot forwards the adjacent 32-bit stores into Load64.
        let mut non_escaping = build_func(0);
        let (mut next_i, mut next_v) = (100u32, 100u32);
        let forwarded = forward_split_store32_to_load64(
            &mut non_escaping,
            &env,
            &keys,
            &packed_keys,
            vec_class,
            gpr_class,
            |_| false,
            &mut next_i,
            &mut next_v,
            |_| {},
        );
        assert_eq!(forwarded, vec![slot]);

        // Negative twins: escaping via successor register binding or borrowed structural_case
        // dispatch pointer must not forward or report the slot as non-escaping.
        for escape_kind in [1u8, 2u8] {
            let mut escaping = build_func(escape_kind);
            let (mut ni, mut nv) = (100u32, 100u32);
            let fwd = forward_split_store32_to_load64(
                &mut escaping,
                &env,
                &keys,
                &packed_keys,
                vec_class,
                gpr_class,
                |_| false,
                &mut ni,
                &mut nv,
                |_| {},
            );
            assert!(
                fwd.is_empty(),
                "escape_kind {escape_kind} must block forwarding and non-escaping classification"
            );
        }
    }

    #[test]
    fn dead_local_store_cfg_fails_closed_when_slot_pointer_is_stored_as_value() {
        let env = register_environment::baseline_target_register_environment(
            target::NativeTarget::linux_x64(),
        )
        .unwrap();
        let keys = env.selected_keys();
        let gpr_class = env.constraint(keys.copy_i64).unwrap().operands[0].class;
        let slot = LocalStorageSlotId::Structural {
            place: semantic_vocabulary::PlaceId::new(1).unwrap(),
            operation: semantic_vocabulary::OperationId::new(1).unwrap(),
        };
        let ptr_v = VirtualRegisterId(0);
        let dst_v = VirtualRegisterId(1);
        let val_v = VirtualRegisterId(2);
        let mk_op = |ordinal, vreg, access| SelectedOperand {
            operand: ordinal,
            virtual_register: vreg,
            class: gpr_class,
            access,
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        };
        let mk_inst = |id, kind, operands| SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: keys.copy_i64,
            operands,
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        };
        let mut func = SelectedFunction {
            contracts: std::sync::Arc::new(selected_instructions::SelectedFunctionContracts {
                machine: semantic_vocabulary::MachineId::new(1).unwrap(),
                attachment: None,
                provenance: target_vocabulary::TerminalPsiProvenance::default(),
                structural: None,
                local_storage_slots: vec![selected_instructions::SelectedLocalStorageSlot {
                    id: slot,
                    byte_size: 8,
                    alignment: 8,
                    reason: selected_instructions::StackSlotReason::for_test_slot(slot),
                }],
                outgoing_arguments: vec![],
                calls: vec![],
                normalized_foreign_calls: vec![],
                memory_accesses: vec![],
                boundary_settlements: vec![],
                structural_block_parameters: vec![],
                virtual_registers: vec![],
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![selected_instructions::SelectedBlock {
                id: SelectedBlockId(0),
                origin: selected_instructions::SelectedBlockOrigin::Source(
                    semantic_vocabulary::BlockId::new(1).unwrap(),
                ),
                instructions: vec![
                    mk_inst(
                        0,
                        SelectedInstructionKind::Store {
                            byte_size: 8,
                            byte_offset: 0,
                        },
                        vec![
                            mk_op(0, ptr_v, RegisterOperandAccess::Use),
                            mk_op(1, val_v, RegisterOperandAccess::Use),
                        ]
                        .into(),
                    ),
                    // Store `ptr_v` itself as the value into an unrelated pointer `dst_v`.
                    mk_inst(
                        1,
                        SelectedInstructionKind::Store {
                            byte_size: 8,
                            byte_offset: 0,
                        },
                        vec![
                            mk_op(0, dst_v, RegisterOperandAccess::Use),
                            mk_op(1, ptr_v, RegisterOperandAccess::Use),
                        ]
                        .into(),
                    ),
                ],
                terminator: SelectedTerminator::Return {
                    instruction: mk_inst(
                        2,
                        SelectedInstructionKind::ReturnUnit,
                        Default::default(),
                    ),
                    psi_return_edge: semantic_vocabulary::EdgeId::new(1).unwrap(),
                },
            }]
            .into(),
        };

        let mut slot_sizes = SlotMap::new();
        slot_sizes.insert(slot, 8usize);
        let mut local_slots = FlatSet::new();
        local_slots.insert(slot);
        let mut frame_slot_ptr = StampMap::new();
        frame_slot_ptr.insert(ptr_v.0, (FrameStorageSlotId::Local(slot), 0));
        let edge_reads = FlatMap::new();
        let const_u64 = StampMap::new();
        let protected = StampSet::new();

        let removed = eliminate_dead_local_stores_cfg(
            &mut func,
            &slot_sizes,
            &local_slots,
            &frame_slot_ptr,
            &edge_reads,
            &const_u64,
            &protected,
        );
        assert!(
            !removed,
            "storing a local slot pointer as a value must keep prior stores to that slot live"
        );
    }

    #[test]
    fn collect_vreg_use_counts_includes_spill_references() {
        use selected_instructions::{
            SelectedFunctionContracts, SelectedLocalStorageSlot, SelectedMemoryAccess,
            SelectedMemoryAccessOrigin,
        };
        use semantic_vocabulary::{BlockId, MachineId, PlaceId};

        let ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let mk_vreg = |id: u32, origin: VirtualRegisterOrigin| VirtualRegister {
            id: VirtualRegisterId(id),
            class: RegisterClassId(0),
            scalar_type: ty,
            origin,
            definition_site: None,
            entry_fixed_view: None,
        };
        let func = SelectedFunction {
            contracts: std::sync::Arc::new(SelectedFunctionContracts {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: target_vocabulary::TerminalPsiProvenance::default(),
                structural: None,
                local_storage_slots: vec![SelectedLocalStorageSlot {
                    id: LocalStorageSlotId::Spill {
                        register: VirtualRegisterId(1),
                    },
                    byte_size: 8,
                    alignment: 8,
                    reason: selected_instructions::StackSlotReason::for_test_slot(
                        LocalStorageSlotId::Spill {
                            register: VirtualRegisterId(1),
                        },
                    ),
                }],
                outgoing_arguments: vec![],
                calls: vec![],
                normalized_foreign_calls: vec![],
                memory_accesses: vec![SelectedMemoryAccess {
                    instruction: SelectedInstructionId(5),
                    origin: SelectedMemoryAccessOrigin::Block(BlockId::new(1).unwrap()),
                    place: PlaceId::new(1).unwrap(),
                    byte_offset: 0,
                    byte_count: 8,
                    role: SelectedMemoryAccessRole::WriteLocal {
                        slot: LocalStorageSlotId::Spill {
                            register: VirtualRegisterId(2),
                        },
                    },
                }],
                boundary_settlements: vec![],
                structural_block_parameters: vec![],
                virtual_registers: vec![
                    mk_vreg(
                        0,
                        VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(1),
                            operand: 0,
                        },
                    ),
                    mk_vreg(
                        1,
                        VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(2),
                            operand: 0,
                        },
                    ),
                    mk_vreg(
                        2,
                        VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(3),
                            operand: 0,
                        },
                    ),
                    mk_vreg(
                        3,
                        VirtualRegisterOrigin::SpillAddress {
                            instruction: SelectedInstructionId(4),
                            register: VirtualRegisterId(0),
                        },
                    ),
                ],
            }),
            entry_block: SelectedBlockId(0),
            blocks: Vec::new().into(),
        };

        let counts = collect_vreg_use_counts(&func);
        assert_eq!(counts.get(0).copied(), Some(1));
        assert_eq!(counts.get(1).copied(), Some(1));
        assert_eq!(counts.get(2).copied(), Some(1));
        assert_eq!(counts.get(3).copied(), None);

        let used = collect_used_vregs(&func);
        assert!(used.contains(0));
        assert!(used.contains(1));
        assert!(used.contains(2));
        assert!(!used.contains(3));
    }

    #[test]
    fn fold_boolean_branches_respects_cross_block_and_non_flag_clobbers() {
        use register_environment::baseline_target_register_environment;
        use register_model::RegisterUnitId;
        use selected_instructions::{SelectedFunctionContracts, SelectedSuccessor};
        use semantic_vocabulary::{BlockId, EdgeId, MachineId, ValueId};
        use target::NativeTarget;

        let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
        let keys = env.selected_keys();
        let flag_units = env
            .constraint(keys.compare_i64)
            .unwrap()
            .implicit_defs
            .clone();
        let non_flag_unit = RegisterUnitId(flag_units[0].0.wrapping_add(100));
        let gpr = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
        let ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

        let make_func = |succ_reads_flags: bool, insert_non_flag_clobber: bool| {
            let mut b0_insts = vec![SelectedInstruction {
                id: SelectedInstructionId(1),
                kind: SelectedInstructionKind::CompareI64Zero,
                constraint: keys.compare_i64_zero,
                operands: (vec![SelectedOperand {
                    operand: 0,
                    virtual_register: VirtualRegisterId(0),
                    access: RegisterOperandAccess::Use,
                    class: gpr,
                    fixed_view: None,
                    tied_to: None,
                    early_clobber: false,
                }])
                .into(),
                implicit_uses: Default::default(),
                implicit_defs: (flag_units.clone()).into(),
                clobbers: Default::default(),
                provenance: SelectedInstructionProvenance::default(),
            }];
            if insert_non_flag_clobber {
                b0_insts.push(SelectedInstruction {
                    id: SelectedInstructionId(2),
                    kind: SelectedInstructionKind::CopyI64,
                    constraint: keys.copy_i64,
                    operands: (vec![
                        SelectedOperand {
                            operand: 0,
                            virtual_register: VirtualRegisterId(0),
                            access: RegisterOperandAccess::Use,
                            class: gpr,
                            fixed_view: None,
                            tied_to: None,
                            early_clobber: false,
                        },
                        SelectedOperand {
                            operand: 1,
                            virtual_register: VirtualRegisterId(1),
                            access: RegisterOperandAccess::Def,
                            class: gpr,
                            fixed_view: None,
                            tied_to: None,
                            early_clobber: false,
                        },
                    ])
                    .into(),
                    implicit_uses: Default::default(),
                    implicit_defs: ([non_flag_unit]).into(),
                    clobbers: Default::default(),
                    provenance: SelectedInstructionProvenance::default(),
                });
            }
            let b0 = SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: b0_insts,
                terminator: SelectedTerminator::Jump {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(3),
                        kind: SelectedInstructionKind::Jump,
                        constraint: keys.jump,
                        operands: Default::default(),
                        implicit_uses: Default::default(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    successor: SelectedSuccessor {
                        role: SelectedSuccessorRole::Semantic,
                        psi_edge: Some(EdgeId::new(1).unwrap()),
                        block: SelectedBlockId(1),
                        source_target: BlockId::new(2).unwrap(),
                        bindings: vec![],
                        structural_bindings: vec![],
                        structural_case: None,
                        work: vec![],
                    },
                },
            };
            let b1 = SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                instructions: vec![if succ_reads_flags {
                    SelectedInstruction {
                        id: SelectedInstructionId(4),
                        kind: SelectedInstructionKind::MaterializeBooleanEqual,
                        constraint: keys.materialize_boolean,
                        operands: (vec![SelectedOperand {
                            operand: 0,
                            virtual_register: VirtualRegisterId(2),
                            access: RegisterOperandAccess::Def,
                            class: gpr,
                            fixed_view: None,
                            tied_to: None,
                            early_clobber: false,
                        }])
                        .into(),
                        implicit_uses: (flag_units.clone()).into(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: SelectedInstructionProvenance::default(),
                    }
                } else {
                    SelectedInstruction {
                        id: SelectedInstructionId(4),
                        kind: SelectedInstructionKind::CompareI64Zero,
                        constraint: keys.compare_i64_zero,
                        operands: (vec![SelectedOperand {
                            operand: 0,
                            virtual_register: VirtualRegisterId(0),
                            access: RegisterOperandAccess::Use,
                            class: gpr,
                            fixed_view: None,
                            tied_to: None,
                            early_clobber: false,
                        }])
                        .into(),
                        implicit_uses: Default::default(),
                        implicit_defs: (flag_units.clone()).into(),
                        clobbers: Default::default(),
                        provenance: SelectedInstructionProvenance::default(),
                    }
                }],
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(5),
                        kind: SelectedInstructionKind::ReturnUnit,
                        constraint: keys.return_unit,
                        operands: (vec![SelectedOperand {
                            operand: 0,
                            virtual_register: VirtualRegisterId(2),
                            access: RegisterOperandAccess::Use,
                            class: gpr,
                            fixed_view: None,
                            tied_to: None,
                            early_clobber: false,
                        }])
                        .into(),
                        implicit_uses: Default::default(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: EdgeId::new(2).unwrap(),
                },
            };
            SelectedFunction {
                contracts: std::sync::Arc::new(SelectedFunctionContracts {
                    machine: MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: target_vocabulary::TerminalPsiProvenance::default(),
                    structural: None,
                    local_storage_slots: vec![],
                    outgoing_arguments: vec![],
                    calls: vec![],
                    normalized_foreign_calls: vec![],
                    memory_accesses: vec![],
                    boundary_settlements: vec![],
                    structural_block_parameters: vec![],
                    virtual_registers: vec![
                        VirtualRegister {
                            id: VirtualRegisterId(0),
                            class: gpr,
                            scalar_type: ty,
                            origin: VirtualRegisterOrigin::EntryParameter {
                                source_value: ValueId::new(1).unwrap(),
                                parameter_index: 0,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: VirtualRegisterId(1),
                            class: gpr,
                            scalar_type: ty,
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(2),
                                operand: 1,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: VirtualRegisterId(2),
                            class: gpr,
                            scalar_type: ty,
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(4),
                                operand: 0,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                    ],
                }),
                entry_block: SelectedBlockId(0),
                blocks: vec![b0, b1].into(),
            }
        };

        let mut func_live = make_func(true, true);
        assert!(
            !fold_boolean_branches(&mut func_live, &env, |_| false),
            "must keep CompareI64Zero when successor reads flags even across a non-flag implicit def"
        );
        assert!(
            func_live.blocks[0]
                .instructions
                .iter()
                .any(|i| i.kind == SelectedInstructionKind::CompareI64Zero)
        );

        let mut func_dead = make_func(false, false);
        assert!(
            fold_boolean_branches(&mut func_dead, &env, |_| false),
            "should delete CompareI64Zero when every successor overwrites flags first"
        );
        assert!(
            !func_dead.blocks[0]
                .instructions
                .iter()
                .any(|i| i.kind == SelectedInstructionKind::CompareI64Zero)
        );
    }

    #[test]
    fn copy_prop_preserves_field_source_value_on_exact_arithmetic() {
        use optimization_core::AcceptedObligationFactIdentity;
        use register_environment::baseline_target_register_environment;
        use selected_instructions::SelectedFunctionContracts;
        use semantic_vocabulary::{
            BlockId, EdgeId, IntegerSign, IntegerType, MachineId, ObligationId, PlaceId, ValueId,
        };
        let env = baseline_target_register_environment(target::NativeTarget::linux_x64())
            .expect("x86_64 register environment");
        let keys = env.selected_keys();
        let gpr = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let place = PlaceId::new(1).unwrap();
        let field_value = ValueId::new(1).unwrap();
        let param_value = ValueId::new(2).unwrap();
        let param_copy_value = ValueId::new(3).unwrap();
        let exact_sum_value = ValueId::new(4).unwrap();
        let wrap_sum_value = ValueId::new(5).unwrap();

        let use_op = |operand, virtual_register| SelectedOperand {
            operand,
            virtual_register,
            access: RegisterOperandAccess::Use,
            class: gpr,
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        };
        let def_op = |operand, virtual_register| SelectedOperand {
            operand,
            virtual_register,
            access: RegisterOperandAccess::Def,
            class: gpr,
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        };

        let v_abi_frag = VirtualRegisterId(0);
        let v_field_copy = VirtualRegisterId(1);
        let v_entry_param = VirtualRegisterId(2);
        let v_param_copy = VirtualRegisterId(3);
        let v_exact_sum = VirtualRegisterId(4);
        let v_wrap_sum = VirtualRegisterId(5);

        let block = SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: vec![
                // CopyI64 from AbiTransport (no source_value) -> InstructionResult (field_value)
                SelectedInstruction {
                    id: SelectedInstructionId(1),
                    kind: SelectedInstructionKind::CopyI64,
                    constraint: keys.copy_i64,
                    operands: (vec![use_op(0, v_abi_frag), def_op(1, v_field_copy)]).into(),
                    implicit_uses: Default::default(),
                    implicit_defs: Default::default(),
                    clobbers: Default::default(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                // CopyI64 from EntryParameter (param_value) -> InstructionResult (param_copy_value)
                SelectedInstruction {
                    id: SelectedInstructionId(2),
                    kind: SelectedInstructionKind::CopyI64,
                    constraint: keys.copy_i64,
                    operands: (vec![use_op(0, v_entry_param), def_op(1, v_param_copy)]).into(),
                    implicit_uses: Default::default(),
                    implicit_defs: Default::default(),
                    clobbers: Default::default(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                // ExactAddI64(v_field_copy, v_param_copy -> v_exact_sum):
                // - v_field_copy must NOT be replaced by v_abi_frag (no source_value)
                // - v_param_copy SHOULD be replaced by v_entry_param (has source_value)
                SelectedInstruction {
                    id: SelectedInstructionId(3),
                    kind: SelectedInstructionKind::ExactAddI64 {
                        obligation: ObligationId::new(1).unwrap(),
                        accepted_fact: AcceptedObligationFactIdentity::from_bytes([7u8; 32]),
                    },
                    constraint: keys.add_i64,
                    operands: (vec![
                        use_op(0, v_field_copy),
                        use_op(1, v_param_copy),
                        def_op(2, v_exact_sum),
                    ])
                    .into(),
                    implicit_uses: Default::default(),
                    implicit_defs: Default::default(),
                    clobbers: Default::default(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                // Non-exact BitwiseXorI64(v_field_copy, v_exact_sum -> v_wrap_sum):
                // - v_field_copy SHOULD still be replaced by v_abi_frag
                SelectedInstruction {
                    id: SelectedInstructionId(4),
                    kind: SelectedInstructionKind::BitwiseXorI64,
                    constraint: keys.add_i64,
                    operands: (vec![
                        use_op(0, v_field_copy),
                        use_op(1, v_exact_sum),
                        def_op(2, v_wrap_sum),
                    ])
                    .into(),
                    implicit_uses: Default::default(),
                    implicit_defs: Default::default(),
                    clobbers: Default::default(),
                    provenance: SelectedInstructionProvenance::default(),
                },
            ],
            terminator: SelectedTerminator::Return {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(5),
                    kind: SelectedInstructionKind::ReturnUnit,
                    constraint: keys.return_unit,
                    operands: (vec![use_op(0, v_wrap_sum)]).into(),
                    implicit_uses: Default::default(),
                    implicit_defs: Default::default(),
                    clobbers: Default::default(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                psi_return_edge: EdgeId::new(1).unwrap(),
            },
        };

        let mut function = SelectedFunction {
            contracts: std::sync::Arc::new(SelectedFunctionContracts {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: target_vocabulary::TerminalPsiProvenance::default(),
                structural: None,
                local_storage_slots: vec![],
                outgoing_arguments: vec![],
                calls: vec![],
                normalized_foreign_calls: vec![],
                memory_accesses: vec![],
                boundary_settlements: vec![],
                structural_block_parameters: vec![],
                virtual_registers: vec![
                    VirtualRegister {
                        id: v_abi_frag,
                        class: gpr,
                        scalar_type: u64_ty,
                        origin: VirtualRegisterOrigin::AbiTransport {
                            instruction: SelectedInstructionId(0),
                            place,
                            byte_offset: 0,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: v_field_copy,
                        class: gpr,
                        scalar_type: u64_ty,
                        origin: VirtualRegisterOrigin::InstructionResult {
                            instruction: SelectedInstructionId(1),
                            source_value: field_value,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: v_entry_param,
                        class: gpr,
                        scalar_type: u64_ty,
                        origin: VirtualRegisterOrigin::EntryParameter {
                            source_value: param_value,
                            parameter_index: 0,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: v_param_copy,
                        class: gpr,
                        scalar_type: u64_ty,
                        origin: VirtualRegisterOrigin::InstructionResult {
                            instruction: SelectedInstructionId(2),
                            source_value: param_copy_value,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: v_exact_sum,
                        class: gpr,
                        scalar_type: u64_ty,
                        origin: VirtualRegisterOrigin::InstructionResult {
                            instruction: SelectedInstructionId(3),
                            source_value: exact_sum_value,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: v_wrap_sum,
                        class: gpr,
                        scalar_type: u64_ty,
                        origin: VirtualRegisterOrigin::InstructionResult {
                            instruction: SelectedInstructionId(4),
                            source_value: wrap_sum_value,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                ],
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![block].into(),
        };

        dce_and_copy_prop(
            &mut function,
            &SlotMap::new(),
            &FlatSet::new(),
            &FlatMap::new(),
            |_| false,
            |_| false,
        );

        let exact_add = function.blocks[0]
            .instructions
            .iter()
            .find(|inst| matches!(inst.kind, SelectedInstructionKind::ExactAddI64 { .. }))
            .expect("ExactAddI64 must survive");
        assert_eq!(
            exact_add.operands[0].virtual_register, v_field_copy,
            "copy propagation must not strip field source_value from ExactAddI64"
        );
        assert_eq!(
            exact_add.operands[1].virtual_register, v_param_copy,
            "copy propagation must not substitute a distinct source_value into ExactAddI64"
        );
        let wrap_add = function.blocks[0]
            .instructions
            .iter()
            .find(|inst| inst.kind == SelectedInstructionKind::BitwiseXorI64)
            .expect("BitwiseXorI64 must survive");
        assert_eq!(
            wrap_add.operands[0].virtual_register, v_abi_frag,
            "copy propagation should still forward AbiTransport copies into non-exact BitwiseXorI64"
        );

        // When the copy carries the same Stage-04 source_value, forwarding into ExactAddI64 succeeds.
        std::sync::Arc::make_mut(&mut function.contracts).virtual_registers
            [v_param_copy.0 as usize]
            .origin = VirtualRegisterOrigin::InstructionResult {
            instruction: SelectedInstructionId(2),
            source_value: param_value,
        };
        dce_and_copy_prop(
            &mut function,
            &SlotMap::new(),
            &FlatSet::new(),
            &FlatMap::new(),
            |_| false,
            |_| false,
        );
        let exact_add = function.blocks[0]
            .instructions
            .iter()
            .find(|inst| matches!(inst.kind, SelectedInstructionKind::ExactAddI64 { .. }))
            .expect("ExactAddI64 must survive");
        assert_eq!(
            exact_add.operands[1].virtual_register, v_entry_param,
            "copy propagation should forward same-source_value copies into ExactAddI64"
        );
    }

    #[test]
    fn fold_boolean_branches_does_not_move_work_across_barrier_or_trap() {
        use operation_evidence::provenance::{PsiProvenance, WorkSettlement};
        use register_environment::baseline_target_register_environment;
        use selected_instructions::{
            SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedFunctionContracts,
            SelectedInstructionId, SelectedInstructionKind, SelectedInstructionProvenance,
            SelectedOperand, SelectedTerminator, VirtualRegister, VirtualRegisterOrigin,
        };
        use semantic_vocabulary::{
            BlockId, EdgeId, IntegerSign, IntegerType, MachineId, OperationId, ScalarType, ValueId,
        };
        use target::NativeTarget;

        let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
        let keys = env.selected_keys();
        let cmp0_row = env.constraint(keys.compare_i64_zero).unwrap();
        let gpr = cmp0_row.operands[0].class;
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

        let build = |with_fence: bool| {
            let op_id = OperationId::new(1).unwrap();
            let mut cmp_prov = SelectedInstructionProvenance::default();
            cmp_prov.operations.push(op_id);
            cmp_prov.work.push(WorkSettlement {
                site: PsiProvenance::Operation(op_id),
                units: 1,
            });
            let mut insts = vec![SelectedInstruction {
                id: SelectedInstructionId(1),
                kind: SelectedInstructionKind::CompareI64Zero,
                constraint: keys.compare_i64_zero,
                operands: (vec![SelectedOperand {
                    operand: 0,
                    virtual_register: VirtualRegisterId(0),
                    access: RegisterOperandAccess::Use,
                    class: gpr,
                    fixed_view: None,
                    tied_to: None,
                    early_clobber: false,
                }])
                .into(),
                implicit_uses: (cmp0_row.implicit_uses.as_slice()).into(),
                implicit_defs: (cmp0_row.implicit_defs.as_slice()).into(),
                clobbers: (cmp0_row.clobbers.as_slice()).into(),
                provenance: cmp_prov,
            }];
            if with_fence {
                insts.push(SelectedInstruction {
                    id: SelectedInstructionId(2),
                    kind: SelectedInstructionKind::AtomicFence,
                    constraint: keys.jump,
                    operands: Default::default(),
                    implicit_uses: Default::default(),
                    implicit_defs: Default::default(),
                    clobbers: Default::default(),
                    provenance: SelectedInstructionProvenance::default(),
                });
            }
            SelectedFunction {
                contracts: std::sync::Arc::new(SelectedFunctionContracts {
                    machine: MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: target_vocabulary::TerminalPsiProvenance::default(),
                    structural: None,
                    local_storage_slots: Vec::new(),
                    outgoing_arguments: Vec::new(),
                    calls: Vec::new(),
                    normalized_foreign_calls: Vec::new(),
                    memory_accesses: Vec::new(),
                    boundary_settlements: Vec::new(),
                    structural_block_parameters: Vec::new(),
                    virtual_registers: vec![VirtualRegister {
                        id: VirtualRegisterId(0),
                        class: gpr,
                        scalar_type: u64_ty,
                        origin: VirtualRegisterOrigin::EntryParameter {
                            source_value: ValueId::new(1).unwrap(),
                            parameter_index: 0,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    }],
                }),
                entry_block: SelectedBlockId(0),
                blocks: vec![SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions: insts,
                    terminator: SelectedTerminator::Return {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(3),
                            kind: SelectedInstructionKind::ReturnUnit,
                            constraint: keys.return_unit,
                            operands: Default::default(),
                            implicit_uses: Default::default(),
                            implicit_defs: Default::default(),
                            clobbers: Default::default(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        psi_return_edge: EdgeId::new(1).unwrap(),
                    },
                }]
                .into(),
            }
        };

        let mut clean = build(false);
        assert!(
            fold_boolean_branches(&mut clean, &env, |_| false),
            "dead work-bearing CompareI64Zero without barrier should fold onto Return"
        );
        assert!(clean.blocks[0].instructions.is_empty());

        let mut fenced = build(true);
        assert!(
            !fold_boolean_branches(&mut fenced, &env, |_| false),
            "dead work-bearing CompareI64Zero must not move work across AtomicFence"
        );
        assert_eq!(fenced.blocks[0].instructions.len(), 2);
    }

    #[test]
    fn fold_boolean_branches_preserves_case_dispatch_continuation_and_early_clobber() {
        use register_environment::baseline_target_register_environment;
        use selected_instructions::{
            SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedFunctionContracts,
            SelectedInstructionId, SelectedInstructionKind, SelectedInstructionProvenance,
            SelectedOperand, SelectedSuccessor, SelectedSuccessorRole, SelectedTerminator,
            VirtualRegister, VirtualRegisterOrigin,
        };
        use semantic_vocabulary::{
            BlockId, EdgeId, IntegerSign, IntegerType, MachineId, ScalarType, ValueId,
        };
        use target::NativeTarget;

        let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
        let keys = env.selected_keys();
        let cmp_row = env.constraint(keys.compare_i64).unwrap();
        let cmp0_row = env.constraint(keys.compare_i64_zero).unwrap();
        let mat_row = env.constraint(keys.materialize_boolean).unwrap();
        let cb_row = env.constraint(keys.conditional_branch).unwrap();
        let ret_row = env.constraint(keys.return_unit).unwrap();
        let gpr = cmp_row.operands[0].class;
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

        let build = |mat_kind: SelectedInstructionKind,
                     when_zero_role: SelectedSuccessorRole,
                     cmp_early_clobber: bool| {
            let v_a = VirtualRegisterId(0);
            let v_b = VirtualRegisterId(1);
            let v_flag = VirtualRegisterId(2);
            SelectedFunction {
                contracts: std::sync::Arc::new(SelectedFunctionContracts {
                    machine: MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: target_vocabulary::TerminalPsiProvenance::default(),
                    structural: None,
                    local_storage_slots: Vec::new(),
                    outgoing_arguments: Vec::new(),
                    calls: Vec::new(),
                    normalized_foreign_calls: Vec::new(),
                    memory_accesses: Vec::new(),
                    boundary_settlements: Vec::new(),
                    structural_block_parameters: Vec::new(),
                    virtual_registers: vec![
                        VirtualRegister {
                            id: v_a,
                            class: gpr,
                            scalar_type: u64_ty,
                            origin: VirtualRegisterOrigin::EntryParameter {
                                source_value: ValueId::new(1).unwrap(),
                                parameter_index: 0,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: v_b,
                            class: gpr,
                            scalar_type: u64_ty,
                            origin: VirtualRegisterOrigin::EntryParameter {
                                source_value: ValueId::new(2).unwrap(),
                                parameter_index: 1,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: v_flag,
                            class: gpr,
                            scalar_type: u64_ty,
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(2),
                                operand: 0,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                    ],
                }),
                entry_block: SelectedBlockId(0),
                blocks: vec![
                    SelectedBlock {
                        id: SelectedBlockId(0),
                        origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                        instructions: vec![
                            SelectedInstruction {
                                id: SelectedInstructionId(1),
                                kind: SelectedInstructionKind::CompareI64,
                                constraint: keys.compare_i64,
                                operands: (vec![
                                    SelectedOperand {
                                        operand: 0,
                                        virtual_register: v_a,
                                        access: RegisterOperandAccess::Use,
                                        class: gpr,
                                        fixed_view: None,
                                        tied_to: None,
                                        early_clobber: cmp_early_clobber,
                                    },
                                    SelectedOperand {
                                        operand: 1,
                                        virtual_register: v_b,
                                        access: RegisterOperandAccess::Use,
                                        class: gpr,
                                        fixed_view: None,
                                        tied_to: None,
                                        early_clobber: false,
                                    },
                                ])
                                .into(),
                                implicit_uses: (cmp_row.implicit_uses.as_slice()).into(),
                                implicit_defs: (cmp_row.implicit_defs.as_slice()).into(),
                                clobbers: (cmp_row.clobbers.as_slice()).into(),
                                provenance: SelectedInstructionProvenance::default(),
                            },
                            SelectedInstruction {
                                id: SelectedInstructionId(2),
                                kind: mat_kind,
                                constraint: keys.materialize_boolean,
                                operands: (vec![SelectedOperand {
                                    operand: 0,
                                    virtual_register: v_flag,
                                    access: RegisterOperandAccess::Def,
                                    class: gpr,
                                    fixed_view: None,
                                    tied_to: None,
                                    early_clobber: false,
                                }])
                                .into(),
                                implicit_uses: (mat_row.implicit_uses.as_slice()).into(),
                                implicit_defs: (mat_row.implicit_defs.as_slice()).into(),
                                clobbers: (mat_row.clobbers.as_slice()).into(),
                                provenance: SelectedInstructionProvenance::default(),
                            },
                            SelectedInstruction {
                                id: SelectedInstructionId(3),
                                kind: SelectedInstructionKind::CompareI64Zero,
                                constraint: keys.compare_i64_zero,
                                operands: (vec![SelectedOperand {
                                    operand: 0,
                                    virtual_register: v_flag,
                                    access: RegisterOperandAccess::Use,
                                    class: gpr,
                                    fixed_view: None,
                                    tied_to: None,
                                    early_clobber: false,
                                }])
                                .into(),
                                implicit_uses: (cmp0_row.implicit_uses.as_slice()).into(),
                                implicit_defs: (cmp0_row.implicit_defs.as_slice()).into(),
                                clobbers: (cmp0_row.clobbers.as_slice()).into(),
                                provenance: SelectedInstructionProvenance::default(),
                            },
                        ],
                        terminator: SelectedTerminator::ConditionalBranch {
                            instruction: SelectedInstruction {
                                id: SelectedInstructionId(4),
                                kind: SelectedInstructionKind::ConditionalBranchNonZero,
                                constraint: keys.conditional_branch,
                                operands: Default::default(),
                                implicit_uses: (cb_row.implicit_uses.as_slice()).into(),
                                implicit_defs: (cb_row.implicit_defs.as_slice()).into(),
                                clobbers: (cb_row.clobbers.as_slice()).into(),
                                provenance: SelectedInstructionProvenance::default(),
                            },
                            when_nonzero: SelectedSuccessor {
                                role: SelectedSuccessorRole::Semantic,
                                psi_edge: Some(EdgeId::new(1).unwrap()),
                                block: SelectedBlockId(1),
                                source_target: BlockId::new(2).unwrap(),
                                bindings: Vec::new(),
                                structural_bindings: Vec::new(),
                                structural_case: None,
                                work: Vec::new(),
                            },
                            when_zero: SelectedSuccessor {
                                role: when_zero_role,
                                psi_edge: None,
                                block: SelectedBlockId(2),
                                source_target: BlockId::new(3).unwrap(),
                                bindings: Vec::new(),
                                structural_bindings: Vec::new(),
                                structural_case: None,
                                work: Vec::new(),
                            },
                        },
                    },
                    SelectedBlock {
                        id: SelectedBlockId(1),
                        origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                        instructions: Vec::new(),
                        terminator: SelectedTerminator::Return {
                            instruction: SelectedInstruction {
                                id: SelectedInstructionId(5),
                                kind: SelectedInstructionKind::ReturnUnit,
                                constraint: keys.return_unit,
                                operands: Default::default(),
                                implicit_uses: (ret_row.implicit_uses.as_slice()).into(),
                                implicit_defs: (ret_row.implicit_defs.as_slice()).into(),
                                clobbers: (ret_row.clobbers.as_slice()).into(),
                                provenance: SelectedInstructionProvenance::default(),
                            },
                            psi_return_edge: EdgeId::new(2).unwrap(),
                        },
                    },
                    SelectedBlock {
                        id: SelectedBlockId(2),
                        origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                        instructions: Vec::new(),
                        terminator: SelectedTerminator::Return {
                            instruction: SelectedInstruction {
                                id: SelectedInstructionId(6),
                                kind: SelectedInstructionKind::ReturnUnit,
                                constraint: keys.return_unit,
                                operands: Default::default(),
                                implicit_uses: (ret_row.implicit_uses.as_slice()).into(),
                                implicit_defs: (ret_row.implicit_defs.as_slice()).into(),
                                clobbers: (ret_row.clobbers.as_slice()).into(),
                                provenance: SelectedInstructionProvenance::default(),
                            },
                            psi_return_edge: EdgeId::new(3).unwrap(),
                        },
                    },
                ]
                .into(),
            }
        };

        // Positive: Semantic successor folds to ConditionalBranchU64LessThan.
        let mut semantic = build(
            SelectedInstructionKind::MaterializeBooleanU64LessThan,
            SelectedSuccessorRole::Semantic,
            false,
        );
        assert!(fold_boolean_branches(&mut semantic, &env, |_| false));
        assert!(matches!(
            semantic.blocks[0].terminator,
            SelectedTerminator::ConditionalBranchU64LessThan { .. }
        ));

        // Negative: CaseDispatchContinuation successor must not rewrite to ConditionalBranchU64LessThan.
        let mut case_dispatch = build(
            SelectedInstructionKind::MaterializeBooleanU64LessThan,
            SelectedSuccessorRole::CaseDispatchContinuation,
            false,
        );
        assert!(
            !fold_boolean_branches(&mut case_dispatch, &env, |_| false),
            "CaseDispatchContinuation successor must stay on ConditionalBranch"
        );
        assert!(matches!(
            case_dispatch.blocks[0].terminator,
            SelectedTerminator::ConditionalBranch { .. }
        ));

        // Negative: early_clobber on CompareI64 must block LessOrEqual operand swap.
        let mut early_clobber = build(
            SelectedInstructionKind::MaterializeBooleanU64LessOrEqual,
            SelectedSuccessorRole::Semantic,
            true,
        );
        assert!(
            !fold_boolean_branches(&mut early_clobber, &env, |_| false),
            "early_clobber on CompareI64 must block LessOrEqual operand-swap branch fold"
        );
    }

    #[test]
    fn entry_pre_escape_and_call_arg_escape_preserve_live_stores_and_reloads() {
        use register_model::{RegisterClassId, RegisterConstraintKey, RegisterViewId};
        use semantic_vocabulary::{
            BlockId, EdgeId, IntegerSign, IntegerType, MachineId, OperationId, PlaceId, ScalarType,
            ValueId,
        };

        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let gpr = RegisterClassId(0);
        let mk_op = |operand: u16, reg: u32, access: RegisterOperandAccess| SelectedOperand {
            operand,
            virtual_register: VirtualRegisterId(reg),
            access,
            class: gpr,
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        };
        let mk_inst = |id: u32, kind: SelectedInstructionKind, operands: Vec<SelectedOperand>| {
            SelectedInstruction {
                id: SelectedInstructionId(id),
                kind,
                constraint: RegisterConstraintKey::instruction(1),
                operands: operands.into(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: SelectedInstructionProvenance::default(),
            }
        };
        let mk_vreg = |id: u32, inst_id: u32| VirtualRegister {
            id: VirtualRegisterId(id),
            class: gpr,
            scalar_type: u64_ty,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(inst_id),
                source_value: ValueId::new(u64::from(id) + 1).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        };

        // 1. Untracked fixed-view CopyI64 in entry block must clamp first_escape so
        //    a live first store read through the copied pointer is NOT deleted.
        let slot = LocalStorageSlotId::Structural {
            operation: OperationId::new(1).unwrap(),
            place: PlaceId::new(1).unwrap(),
        };
        let mut pinned_dst = mk_op(1, 3, RegisterOperandAccess::Def);
        pinned_dst.fixed_view = Some(RegisterViewId(0));
        let mut entry_func = SelectedFunction {
            contracts: std::sync::Arc::new(selected_instructions::SelectedFunctionContracts {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                structural: None,
                local_storage_slots: vec![selected_instructions::SelectedLocalStorageSlot {
                    id: slot,
                    byte_size: 8,
                    alignment: 8,
                    reason: selected_instructions::StackSlotReason::for_test_slot(slot),
                }],
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                structural_block_parameters: Vec::new(),
                virtual_registers: vec![
                    mk_vreg(0, 0),
                    mk_vreg(1, 1),
                    mk_vreg(2, 2),
                    mk_vreg(3, 4),
                    mk_vreg(4, 5),
                    mk_vreg(5, 7),
                ],
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![
                    mk_inst(
                        0,
                        SelectedInstructionKind::FrameAddress {
                            slot: FrameStorageSlotId::Local(slot),
                            byte_offset: 0,
                        },
                        vec![mk_op(0, 0, RegisterOperandAccess::Def)],
                    ),
                    mk_inst(
                        1,
                        SelectedInstructionKind::MaterializeI64 {
                            value: IntegerValue::Unsigned(11),
                        },
                        vec![mk_op(0, 1, RegisterOperandAccess::Def)],
                    ),
                    mk_inst(
                        2,
                        SelectedInstructionKind::MaterializeI64 {
                            value: IntegerValue::Unsigned(22),
                        },
                        vec![mk_op(0, 2, RegisterOperandAccess::Def)],
                    ),
                    mk_inst(
                        3,
                        SelectedInstructionKind::Store {
                            byte_offset: 0,
                            byte_size: 8,
                        },
                        vec![
                            mk_op(0, 0, RegisterOperandAccess::Use),
                            mk_op(1, 1, RegisterOperandAccess::Use),
                        ],
                    ),
                    mk_inst(
                        4,
                        SelectedInstructionKind::CopyI64,
                        vec![mk_op(0, 0, RegisterOperandAccess::Use), pinned_dst],
                    ),
                    mk_inst(
                        5,
                        SelectedInstructionKind::Load64 { byte_offset: 0 },
                        vec![
                            mk_op(0, 3, RegisterOperandAccess::Use),
                            mk_op(1, 4, RegisterOperandAccess::Def),
                        ],
                    ),
                    mk_inst(
                        6,
                        SelectedInstructionKind::Store {
                            byte_offset: 0,
                            byte_size: 8,
                        },
                        vec![
                            mk_op(0, 0, RegisterOperandAccess::Use),
                            mk_op(1, 2, RegisterOperandAccess::Use),
                        ],
                    ),
                    mk_inst(
                        7,
                        SelectedInstructionKind::WrappingAddI64,
                        vec![
                            mk_op(0, 4, RegisterOperandAccess::Use),
                            mk_op(1, 2, RegisterOperandAccess::Use),
                            mk_op(2, 5, RegisterOperandAccess::Def),
                        ],
                    ),
                ],
                terminator: SelectedTerminator::Return {
                    instruction: mk_inst(
                        8,
                        SelectedInstructionKind::ReturnScalar,
                        vec![mk_op(0, 5, RegisterOperandAccess::Use)],
                    ),
                    psi_return_edge: EdgeId::new(1).unwrap(),
                },
            }]
            .into(),
        };
        let mut slot_sizes = SlotMap::new();
        slot_sizes.insert(slot, 8);
        let mut frame_slot_ptr = StampMap::new();
        frame_slot_ptr.insert(0, (FrameStorageSlotId::Local(slot), 0));
        let const_u64 = StampMap::new();
        let protected = StampSet::new();
        assert!(
            !eliminate_entry_block_dead_zero_init(
                &mut entry_func,
                &slot_sizes,
                &frame_slot_ptr,
                |_| false,
                &const_u64,
                &protected,
            ),
            "untracked fixed-view CopyI64 must prevent pre-escape entry DSE from deleting live store"
        );
        assert_eq!(
            entry_func.blocks[0]
                .instructions
                .iter()
                .filter(|i| matches!(i.kind, SelectedInstructionKind::Store { .. }))
                .count(),
            2
        );

        // 2. Passing a local slot address to a call must mark the slot escaped so
        //    a later store through an unknown returned pointer invalidates cached
        //    frame loads of that slot.
        let mut call_escape_func = SelectedFunction {
            contracts: std::sync::Arc::new(selected_instructions::SelectedFunctionContracts {
                machine: MachineId::new(2).unwrap(),
                attachment: None,
                provenance: Default::default(),
                structural: None,
                local_storage_slots: vec![selected_instructions::SelectedLocalStorageSlot {
                    id: slot,
                    byte_size: 8,
                    alignment: 8,
                    reason: selected_instructions::StackSlotReason::for_test_slot(slot),
                }],
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                structural_block_parameters: Vec::new(),
                virtual_registers: vec![
                    mk_vreg(0, 0),
                    mk_vreg(1, 1),
                    mk_vreg(2, 2),
                    mk_vreg(3, 3),
                    mk_vreg(4, 5),
                    mk_vreg(5, 6),
                ],
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![
                    mk_inst(
                        0,
                        SelectedInstructionKind::FrameAddress {
                            slot: FrameStorageSlotId::Local(slot),
                            byte_offset: 0,
                        },
                        vec![mk_op(0, 0, RegisterOperandAccess::Def)],
                    ),
                    mk_inst(
                        1,
                        SelectedInstructionKind::CallScalar {
                            target: selected_instructions::SelectedCallTarget::Machine(
                                MachineId::new(3).unwrap(),
                            ),
                        },
                        vec![
                            mk_op(0, 0, RegisterOperandAccess::Use),
                            mk_op(1, 1, RegisterOperandAccess::Def),
                        ],
                    ),
                    mk_inst(
                        2,
                        SelectedInstructionKind::Load64 { byte_offset: 0 },
                        vec![
                            mk_op(0, 0, RegisterOperandAccess::Use),
                            mk_op(1, 2, RegisterOperandAccess::Def),
                        ],
                    ),
                    mk_inst(
                        3,
                        SelectedInstructionKind::MaterializeI64 {
                            value: IntegerValue::Unsigned(99),
                        },
                        vec![mk_op(0, 3, RegisterOperandAccess::Def)],
                    ),
                    // Store through `v1` (returned by the call that received `&slot`).
                    mk_inst(
                        4,
                        SelectedInstructionKind::Store {
                            byte_offset: 0,
                            byte_size: 8,
                        },
                        vec![
                            mk_op(0, 1, RegisterOperandAccess::Use),
                            mk_op(1, 3, RegisterOperandAccess::Use),
                        ],
                    ),
                    // Reload from `v0` must NOT reuse `v2`!
                    mk_inst(
                        5,
                        SelectedInstructionKind::Load64 { byte_offset: 0 },
                        vec![
                            mk_op(0, 0, RegisterOperandAccess::Use),
                            mk_op(1, 4, RegisterOperandAccess::Def),
                        ],
                    ),
                    mk_inst(
                        6,
                        SelectedInstructionKind::WrappingAddI64,
                        vec![
                            mk_op(0, 2, RegisterOperandAccess::Use),
                            mk_op(1, 4, RegisterOperandAccess::Use),
                            mk_op(2, 5, RegisterOperandAccess::Def),
                        ],
                    ),
                ],
                terminator: SelectedTerminator::Return {
                    instruction: mk_inst(
                        7,
                        SelectedInstructionKind::ReturnScalar,
                        vec![mk_op(0, 5, RegisterOperandAccess::Use)],
                    ),
                    psi_return_edge: EdgeId::new(1).unwrap(),
                },
            }]
            .into(),
        };
        dce_and_copy_prop(
            &mut call_escape_func,
            &slot_sizes,
            &FlatSet::new(),
            &FlatMap::new(),
            |_| false,
            |_| false,
        );
        let load_count = call_escape_func.blocks[0]
            .instructions
            .iter()
            .filter(|i| matches!(i.kind, SelectedInstructionKind::Load64 { .. }))
            .count();
        assert_eq!(
            load_count, 2,
            "slot passed to a call must be marked escaped so a later pointer store invalidates cached frame loads"
        );
    }
}
