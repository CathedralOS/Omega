// Flag reuse and duplicate-compare elimination for `control_flow`: folds
// redundant boolean re-compares onto live or re-sunk NZCV flags and removes
// duplicate or off-by-one compares left dead after folding.

use super::if_convert::merge_provenance_data;
use super::strength_reduce::{flags_dead_into_successors, spill_register_of_memory_access};
use super::*;
use selected_instructions::SelectI64Condition;

#[derive(Clone, Copy, PartialEq, Eq)]
enum LiveCompare {
    Pair(VirtualRegisterId, VirtualRegisterId),
    Immediate(VirtualRegisterId, IntegerValue),
    Zero(VirtualRegisterId),
}

impl LiveCompare {
    const fn uses_vreg(self, virtual_register: VirtualRegisterId) -> bool {
        match self {
            Self::Pair(lhs, rhs) => lhs.0 == virtual_register.0 || rhs.0 == virtual_register.0,
            Self::Immediate(lhs, _) | Self::Zero(lhs) => lhs.0 == virtual_register.0,
        }
    }
}

fn extract_live_compare(instruction: &SelectedInstruction) -> Option<LiveCompare> {
    if instruction.provenance.has_any_obligations()
        || !instruction.implicit_uses.is_empty()
        || instruction.operands.iter().any(|op| {
            op.access != RegisterOperandAccess::Use
                || op.fixed_view.is_some()
                || op.tied_to.is_some()
                || op.early_clobber
        })
    {
        return None;
    }
    #[allow(clippy::wildcard_enum_match_arm)]
    // Only recognizes compare instructions for flag reuse; all other kinds return None.
    match instruction.kind {
        SelectedInstructionKind::CompareI64 if instruction.operands.len() == 2 => {
            Some(LiveCompare::Pair(
                instruction.operands[0].virtual_register,
                instruction.operands[1].virtual_register,
            ))
        }
        SelectedInstructionKind::CompareI64Immediate { immediate }
            if instruction.operands.len() == 1 =>
        {
            Some(LiveCompare::Immediate(
                instruction.operands[0].virtual_register,
                immediate,
            ))
        }
        SelectedInstructionKind::CompareI64Zero if instruction.operands.len() == 1 => {
            Some(LiveCompare::Zero(instruction.operands[0].virtual_register))
        }
        _ => None,
    }
}

fn extract_bool_compare_operand(
    instruction: &SelectedInstruction,
) -> Option<(VirtualRegisterId, bool)> {
    match extract_live_compare(instruction)? {
        LiveCompare::Zero(v) => Some((v, true)),
        LiveCompare::Immediate(v, IntegerValue::Unsigned(0) | IntegerValue::Signed(0)) => {
            Some((v, true))
        }
        LiveCompare::Immediate(v, IntegerValue::Unsigned(1) | IntegerValue::Signed(1)) => {
            Some((v, false))
        }
        LiveCompare::Pair(..) | LiveCompare::Immediate(..) => None,
    }
}

fn inst_writes_nzcv(
    instruction: &SelectedInstruction,
    nzcv_units: &[register_model::RegisterUnitId],
) -> bool {
    instruction
        .implicit_defs
        .iter()
        .any(|u| nzcv_units.contains(u))
        || instruction.clobbers.iter().any(|u| nzcv_units.contains(u))
}

fn inst_reads_nzcv(
    instruction: &SelectedInstruction,
    nzcv_units: &[register_model::RegisterUnitId],
) -> bool {
    instruction
        .implicit_uses
        .iter()
        .any(|u| nzcv_units.contains(u))
}

fn is_work_motion_barrier(instruction: &SelectedInstruction) -> bool {
    instruction.provenance.has_any_obligations()
        || instruction.kind.is_call_or_barrier()
        || instruction.kind.effect().may_trap
}

fn merged_provenance_valid(
    target: &SelectedInstructionProvenance,
    source: &SelectedInstructionProvenance,
) -> bool {
    if source.work.is_empty() {
        return true;
    }
    let mut merged = target.clone();
    merge_provenance_data(&mut merged, source.clone());
    merged.work_settles_only_claimed_sites()
}

fn terminator_allows_work_transfer(terminator: &SelectedTerminator) -> bool {
    !matches!(
        terminator,
        SelectedTerminator::OperationInvokeNoNormal { .. }
            | SelectedTerminator::OperationTrap { .. }
    ) && !terminator_successors(terminator).iter().any(|s| {
        matches!(
            s.role,
            selected_instructions::SelectedSuccessorRole::OperationContinuation { .. }
        )
    }) && !is_work_motion_barrier(terminator_instruction(terminator))
}

use selected_instructions::compaction::OriginInstructionIndex;
use selected_instructions::scratch::{StampMap, StampSet};

#[derive(Clone, Copy, Default)]
struct VregCountEntry {
    uses: usize,
    defs: u8,
}

#[derive(Default)]
struct VregAccounting {
    counts: StampMap<VregCountEntry>,
    uses_len: usize,
    defs_len: usize,
}

impl VregAccounting {
    fn reset_with_cap(&mut self, cap: usize) {
        self.counts.clear();
        self.counts.prepare_len(cap);
        self.uses_len = cap;
        self.defs_len = cap;
    }

    fn bump_use(&mut self, virtual_register: VirtualRegisterId) {
        let register_index = virtual_register.0 as usize;
        if register_index >= self.uses_len {
            self.uses_len = register_index + 1;
        }
        self.counts
            .get_or_insert_with(virtual_register.0, VregCountEntry::default)
            .uses += 1;
    }

    fn dec_use(&mut self, virtual_register: VirtualRegisterId) {
        if let Some(entry) = self.counts.get_mut(virtual_register.0) {
            entry.uses = entry.uses.saturating_sub(1);
        }
    }

    fn bump_def(&mut self, virtual_register: VirtualRegisterId) {
        let register_index = virtual_register.0 as usize;
        if register_index >= self.defs_len {
            self.defs_len = register_index + 1;
        }
        let entry = self
            .counts
            .get_or_insert_with(virtual_register.0, VregCountEntry::default);
        entry.defs = entry.defs.saturating_add(1);
    }

    // Fail closed on out-of-range vreg IDs so unindexed registers are never treated
    // as single-def or dead.
    #[inline]
    fn use_count(&self, virtual_register: VirtualRegisterId) -> usize {
        if (virtual_register.0 as usize) >= self.uses_len {
            usize::MAX
        } else {
            self.counts
                .get(virtual_register.0)
                .map_or(0, |entry| entry.uses)
        }
    }

    #[inline]
    fn is_multi_def(&self, virtual_register: VirtualRegisterId) -> bool {
        (virtual_register.0 as usize) >= self.defs_len
            || self
                .counts
                .get(virtual_register.0)
                .is_some_and(|entry| entry.defs > 1)
    }
}

fn count_function_vreg_uses_and_multi_def_into(
    function: &SelectedFunction,
    accounting: &mut VregAccounting,
    block_entry_param_seen: &mut StampSet,
) {
    let cap = function
        .virtual_registers
        .iter()
        .map(|r| r.id.0 as usize + 1)
        .max()
        .unwrap_or(0);
    accounting.reset_with_cap(cap);
    block_entry_param_seen.clear();
    for reg in &function.virtual_registers {
        if reg.origin.is_entry_defined()
            || reg.entry_fixed_view.is_some()
            || (matches!(reg.origin, VirtualRegisterOrigin::BlockParameter { .. })
                && block_entry_param_seen.insert(reg.id.0))
        {
            accounting.bump_def(reg.id);
        }
        if let VirtualRegisterOrigin::SpillAddress { register, .. } = reg.origin {
            accounting.bump_use(register);
        }
    }
    for slot in &function.local_storage_slots {
        if let LocalStorageSlotId::Spill { register } = slot.id {
            accounting.bump_use(register);
        }
    }
    for access in &function.memory_accesses {
        if let Some(register) = spill_register_of_memory_access(access.role) {
            accounting.bump_use(register);
        }
    }
    for block in function.blocks.iter() {
        for inst in &block.instructions {
            for op in &inst.operands {
                if !matches!(op.access, RegisterOperandAccess::Def) {
                    accounting.bump_use(op.virtual_register);
                }
                if matches!(
                    op.access,
                    RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                ) {
                    accounting.bump_def(op.virtual_register);
                }
            }
        }
        for op in &terminator_instruction(&block.terminator).operands {
            if !matches!(op.access, RegisterOperandAccess::Def) {
                accounting.bump_use(op.virtual_register);
            }
            if matches!(
                op.access,
                RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
            ) {
                accounting.bump_def(op.virtual_register);
            }
        }
        for succ in terminator_successors(&block.terminator) {
            successor_registers(succ, |role, register| match role {
                EdgeRegister::Argument | EdgeRegister::Structural | EdgeRegister::Case => {
                    accounting.bump_use(register);
                }
                EdgeRegister::Parameter | EdgeRegister::CaseParameter => {
                    if block_entry_param_seen.insert(register.0) {
                        accounting.bump_def(register);
                    }
                }
            });
        }
    }
}

#[derive(Clone, Copy)]
struct SavedBoolCompare {
    cmp_idx: usize, // block index of the original compare instruction to re-sink if flags were clobbered
    cmp: LiveCompare, // operand snapshot used to verify those operands were not redefined
    cond: SelectI64Condition, // condition that was materialized into the tracked boolean vreg
}

fn materialize_boolean_for_cond(cond: SelectI64Condition) -> Option<SelectedInstructionKind> {
    match cond {
        SelectI64Condition::Equal => Some(SelectedInstructionKind::MaterializeBooleanEqual),
        SelectI64Condition::NotEqual => Some(SelectedInstructionKind::MaterializeBooleanNotEqual),
        SelectI64Condition::U64LessThan => {
            Some(SelectedInstructionKind::MaterializeBooleanU64LessThan)
        }
        SelectI64Condition::I64LessThan => {
            Some(SelectedInstructionKind::MaterializeBooleanI64LessThan)
        }
        SelectI64Condition::U64LessOrEqual => {
            Some(SelectedInstructionKind::MaterializeBooleanU64LessOrEqual)
        }
        SelectI64Condition::I64LessOrEqual => {
            Some(SelectedInstructionKind::MaterializeBooleanI64LessOrEqual)
        }
        SelectI64Condition::U64GreaterOrEqual
        | SelectI64Condition::I64GreaterOrEqual
        | SelectI64Condition::U64GreaterThan
        | SelectI64Condition::I64GreaterThan => None,
    }
}

fn swap_compare_pair_operands(instruction: &mut SelectedInstruction) {
    debug_assert_eq!(instruction.kind, SelectedInstructionKind::CompareI64);
    debug_assert_eq!(instruction.operands.len(), 2);
    let left_register = instruction.operands[0].virtual_register;
    let right_register = instruction.operands[1].virtual_register;
    instruction.operands[0].virtual_register = right_register;
    instruction.operands[1].virtual_register = left_register;
}

fn can_swap_live_compare_for_branch(
    instructions: &[SelectedInstruction],
    comparison_index: usize,
    fold_index: usize,
    cond_vreg: VirtualRegisterId,
    vreg_accounting: &VregAccounting,
    nzcv_units: &[register_model::RegisterUnitId],
) -> bool {
    if vreg_accounting.use_count(cond_vreg) != 1 || vreg_accounting.is_multi_def(cond_vreg) {
        return false;
    }
    (comparison_index + 1..fold_index).all(|k| {
        let mid = &instructions[k];
        if !inst_reads_nzcv(mid, nzcv_units) {
            return true;
        }
        SelectI64Condition::from_materialize_boolean(mid.kind).is_some()
            && mid.operands.len() == 1
            && mid.operands[0].access == RegisterOperandAccess::Def
            && mid.operands[0].virtual_register == cond_vreg
    })
}

/// Folds `MaterializeBoolean*` / boolean `SelectI64` + `CompareI64Zero` /
/// `CompareI64Immediate(0|1)` + `SelectI64` / `ConditionalBranch*` sharing live
/// NZCV flags (or re-sinking the producing compare when flags were clobbered
/// across intervening ALU ops), and elides duplicate consecutive compares with
/// identical live operands.
///
/// For example, two selects on `off_s >= rng1` collapse from
/// `cmp; cset b, hs; sub; cmp b, #0; csel; cmp b, #0; csel`
/// into `cmp; sub; csel hs; csel hs`.
#[derive(Default)]
pub(in crate::selected_rewrites::vector_promotion) struct FlagReuseScratch {
    flags: crate::selected_rewrites::vector_promotion::strength_reduce::FlagLivenessScratch,
    mem_access_insts: StampSet,
    settled_blocks: StampSet,
    vreg_accounting: VregAccounting,
    block_entry_param_seen: StampSet,
    global_const_01: StampMap<u8>,
    const_01: StampMap<u8>,
    bool_producers: StampMap<SelectI64Condition>,
    saved_bool_compares: StampMap<SavedBoolCompare>,
    saved_bool_keys: Vec<VirtualRegisterId>,
    consumer_rewrites: Vec<(usize, SelectedInstructionKind)>,
    rehomed_origins: Vec<(VirtualRegisterId, SelectedInstructionId, u16)>,
    delete: StampSet,
}

pub(super) fn fold_select_flag_reuse(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
) -> bool {
    let mut scratch = FlagReuseScratch::default();
    fold_select_flag_reuse_with_scratch(function, environment, keys, &mut scratch)
}

pub(super) fn fold_select_flag_reuse_with_scratch(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    scratch: &mut FlagReuseScratch,
) -> bool {
    let Some(select_key) = keys.select_i64 else {
        return false;
    };
    let Some(select_row) = environment.constraint(select_key) else {
        return false;
    };
    let nzcv_units = &select_row.implicit_uses;
    if nzcv_units.is_empty() {
        return false;
    }

    // Zero-allocation fast path: skip all setup when no block contains a
    // `SelectI64`, `MaterializeBoolean*`, or at least two scalar compares.
    let has_candidate_block = function.blocks.iter().any(|block| {
        let mut compare_count = 0u32;
        for inst in &block.instructions {
            if matches!(inst.kind, SelectedInstructionKind::SelectI64 { .. })
                || SelectI64Condition::from_materialize_boolean(inst.kind).is_some()
            {
                return true;
            }
            if matches!(
                inst.kind,
                SelectedInstructionKind::CompareI64
                    | SelectedInstructionKind::CompareI64Zero
                    | SelectedInstructionKind::CompareI64Immediate { .. }
            ) {
                compare_count += 1;
                if compare_count >= 2 {
                    return true;
                }
            }
        }
        false
    });
    if !has_candidate_block {
        return false;
    }

    let protected_foreign_ops = if function.normalized_foreign_calls.is_empty() {
        Vec::new()
    } else {
        super::cleanup::collect_protected_foreign_ops(function)
    };
    let protected_foreign_return_insts = if function.normalized_foreign_calls.is_empty() {
        Vec::new()
    } else {
        super::cleanup::collect_protected_foreign_return_transport_inst_ids(function)
    };

    let mat_bool_row = environment
        .constraint(keys.materialize_boolean)
        .filter(|row| {
            row.operands.len() == 1
                && row.operands[0].access == RegisterOperandAccess::Def
                && row.operands[0].fixed_view.is_none()
                && row.operands[0].tied_to.is_none()
                && !row.operands[0].early_clobber
                && row.implicit_uses == select_row.implicit_uses
                && row.implicit_defs.is_empty()
                && row.clobbers.is_empty()
        });
    let copy_row = environment.constraint(keys.copy_i64).filter(|row| {
        row.operands.len() == 2
            && row
                .operands
                .iter()
                .all(|op| op.fixed_view.is_none() && op.tied_to.is_none() && !op.early_clobber)
            && row.implicit_uses.is_empty()
            && row.implicit_defs.is_empty()
            && row.clobbers.is_empty()
    });

    let mem_access_insts = &mut scratch.mem_access_insts;
    mem_access_insts.clear();
    for access in &function.memory_accesses {
        mem_access_insts.insert(access.instruction.0);
    }
    let has_mem_accesses = !function.memory_accesses.is_empty();
    let origin_index = OriginInstructionIndex::from_function(function);
    let has_settlements = !function.boundary_settlements.is_empty();
    let settled_blocks = &mut scratch.settled_blocks;
    settled_blocks.clear();
    if has_settlements {
        for settlement in &function.boundary_settlements {
            settled_blocks.insert(settlement.block.0);
        }
    }
    count_function_vreg_uses_and_multi_def_into(
        function,
        &mut scratch.vreg_accounting,
        &mut scratch.block_entry_param_seen,
    );
    let vreg_accounting = &mut scratch.vreg_accounting;
    let flags_live_on_entry = scratch.flags.compute(&function.blocks, nzcv_units);
    let global_const_01 = &mut scratch.global_const_01;
    global_const_01.clear();
    for block in &function.blocks {
        for inst in &block.instructions {
            if let SelectedInstructionKind::MaterializeI64 { value } = inst.kind
                && inst.operands.len() == 1
                && inst.operands[0].access == RegisterOperandAccess::Def
                && !vreg_accounting.is_multi_def(inst.operands[0].virtual_register)
            {
                match value {
                    IntegerValue::Unsigned(0) | IntegerValue::Signed(0) => {
                        global_const_01.insert(inst.operands[0].virtual_register.0, 0);
                    }
                    IntegerValue::Unsigned(1) | IntegerValue::Signed(1) => {
                        global_const_01.insert(inst.operands[0].virtual_register.0, 1);
                    }
                    IntegerValue::Unsigned(_) | IntegerValue::Signed(_) => {}
                }
            }
        }
    }
    let rehomed_origins = &mut scratch.rehomed_origins;
    rehomed_origins.clear();
    let mut changed = false;

    // Reusable per-block O(1) scratch maps/buffers hoisted out of the block loop.
    let const_01 = &mut scratch.const_01;
    let bool_producers = &mut scratch.bool_producers;
    let saved_bool_compares = &mut scratch.saved_bool_compares;
    let saved_bool_keys = &mut scratch.saved_bool_keys;
    let delete = &mut scratch.delete;
    let consumer_rewrites = &mut scratch.consumer_rewrites;

    for block in function.blocks.iter_mut() {
        let len = block.instructions.len();
        if len == 0 || (has_settlements && settled_blocks.contains(block.id.0)) {
            continue;
        }
        let term_inst = terminator_instruction(&block.terminator);
        let term_reads_nzcv = inst_reads_nzcv(term_inst, nzcv_units);
        let term_writes_nzcv = inst_writes_nzcv(term_inst, nzcv_units);
        let succ_reads_nzcv = !term_writes_nzcv
            && !flags_dead_into_successors(&block.terminator, flags_live_on_entry);
        const_01.clear();
        bool_producers.clear();
        saved_bool_compares.clear();
        saved_bool_keys.clear();
        let mut live_cmp: Option<(usize, LiveCompare)> = None;
        let mut live_negated_bool: Option<SavedBoolCompare> = None;
        delete.clear();
        let mut block_changed = false;

        for i in 0..len {
            if delete.contains(i as u32) {
                continue;
            }
            // 1. Fold `CompareI64Zero(b)` / `CompareI64Immediate(0|1)(b)` when `b`
            //    was materialized from either the currently live NZCV flags or an
            //    earlier compare whose operands are still live and unchanged.
            if (!has_mem_accesses || !mem_access_insts.contains(block.instructions[i].id.0))
                && let Some((cond_vreg, nonzero_is_true)) =
                    extract_bool_compare_operand(&block.instructions[i])
                && let Some((orig_cond, resink_cmp)) = bool_producers
                    .get(cond_vreg.0)
                    .copied()
                    .map(|c| (c, None))
                    .or_else(|| {
                        let saved = *saved_bool_compares.get(cond_vreg.0)?;
                        let source_comparison = &block.instructions[saved.cmp_idx];
                        let current_instruction = &block.instructions[i];
                        let cmp_ok = !delete.contains(saved.cmp_idx as u32)
                            && extract_live_compare(source_comparison) == Some(saved.cmp)
                            && source_comparison.implicit_uses == current_instruction.implicit_uses
                            && source_comparison.implicit_defs == current_instruction.implicit_defs
                            && source_comparison
                                .clobbers
                                .iter()
                                .all(|u| current_instruction.clobbers.contains(u));
                        let uses = vreg_accounting.use_count(cond_vreg);
                        let worth_resinking =
                            uses <= 2 || !matches!(saved.cmp, LiveCompare::Pair(..));
                        (cmp_ok && worth_resinking).then_some((saved.cond, Some(saved)))
                    })
            {
                consumer_rewrites.clear();
                let mut can_fold = true;
                let mut hit_flag_write = false;
                for (j, cand) in block.instructions.iter().enumerate().skip(i + 1) {
                    if inst_reads_nzcv(cand, nzcv_units) {
                        #[allow(clippy::wildcard_enum_match_arm)]
                        // Any flag consumer other than SelectI64(Equal|NotEqual) or
                        // MaterializeBoolean(Equal|NotEqual) blocks flag-reuse folding.
                        match cand.kind {
                            SelectedInstructionKind::SelectI64 {
                                condition: SelectI64Condition::NotEqual,
                            } => consumer_rewrites.push((
                                j,
                                SelectedInstructionKind::SelectI64 {
                                    condition: if nonzero_is_true {
                                        orig_cond
                                    } else {
                                        orig_cond.invert()
                                    },
                                },
                            )),
                            SelectedInstructionKind::SelectI64 {
                                condition: SelectI64Condition::Equal,
                            } => consumer_rewrites.push((
                                j,
                                SelectedInstructionKind::SelectI64 {
                                    condition: if nonzero_is_true {
                                        orig_cond.invert()
                                    } else {
                                        orig_cond
                                    },
                                },
                            )),
                            SelectedInstructionKind::MaterializeBooleanEqual => {
                                let new_cond = if nonzero_is_true {
                                    orig_cond.invert()
                                } else {
                                    orig_cond
                                };
                                if let Some(mat_kind) = materialize_boolean_for_cond(new_cond) {
                                    consumer_rewrites.push((j, mat_kind));
                                } else {
                                    can_fold = false;
                                    break;
                                }
                            }
                            SelectedInstructionKind::MaterializeBooleanNotEqual => {
                                let new_cond = if nonzero_is_true {
                                    orig_cond
                                } else {
                                    orig_cond.invert()
                                };
                                if let Some(mat_kind) = materialize_boolean_for_cond(new_cond) {
                                    consumer_rewrites.push((j, mat_kind));
                                } else {
                                    can_fold = false;
                                    break;
                                }
                            }
                            _ => {
                                can_fold = false;
                                break;
                            }
                        }
                    }
                    if inst_writes_nzcv(cand, nzcv_units) {
                        hit_flag_write = true;
                        break;
                    }
                }
                if !hit_flag_write && succ_reads_nzcv {
                    can_fold = false;
                }
                let mut term_new_cond: Option<SelectI64Condition> = None;
                let mut swap_cmp_for_term: Option<usize> = None;
                if can_fold && !hit_flag_write && term_reads_nzcv {
                    let (candidate_cond, edges_pair) = match &block.terminator {
                        SelectedTerminator::ConditionalBranch {
                            instruction,
                            when_nonzero,
                            when_zero,
                        } if instruction.kind
                            == SelectedInstructionKind::ConditionalBranchNonZero
                            && instruction.operands.is_empty() =>
                        {
                            (
                                Some(if nonzero_is_true {
                                    orig_cond
                                } else {
                                    orig_cond.invert()
                                }),
                                Some((when_nonzero, when_zero)),
                            )
                        }
                        SelectedTerminator::ConditionalBranchZero {
                            instruction,
                            when_zero,
                            when_nonzero,
                        } if instruction.kind == SelectedInstructionKind::ConditionalBranchZero
                            && instruction.operands.is_empty() =>
                        {
                            (
                                Some(if nonzero_is_true {
                                    orig_cond.invert()
                                } else {
                                    orig_cond
                                }),
                                Some((when_zero, when_nonzero)),
                            )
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
                        | SelectedTerminator::TailCall { .. } => (None, None),
                    };
                    let (has_op_cont, has_case_dispatch_cont) = match edges_pair {
                        Some((a, b)) => (
                            matches!(
                                a.role,
                                selected_instructions::SelectedSuccessorRole::OperationContinuation { .. }
                            ) || matches!(
                                b.role,
                                selected_instructions::SelectedSuccessorRole::OperationContinuation { .. }
                            ),
                            a.role
                                == selected_instructions::SelectedSuccessorRole::CaseDispatchContinuation
                                || b.role
                                    == selected_instructions::SelectedSuccessorRole::CaseDispatchContinuation,
                        ),
                        None => (false, false),
                    };
                    let live_cmp_host = live_cmp
                        .map(|(cmp_idx, _)| cmp_idx)
                        .filter(|&cmp_idx| !delete.contains(cmp_idx as u32));
                    let op_cont_ok = !has_op_cont
                        || resink_cmp.is_some()
                        || !consumer_rewrites.is_empty()
                        || live_cmp_host.is_some()
                        || (block.instructions[i].provenance.work.is_empty()
                            && block.instructions[i].provenance.edges.is_empty());
                    match candidate_cond {
                        Some(c @ (SelectI64Condition::NotEqual | SelectI64Condition::Equal))
                            if op_cont_ok =>
                        {
                            term_new_cond = Some(c);
                        }
                        Some(
                            c @ (SelectI64Condition::U64LessThan
                            | SelectI64Condition::I64LessThan
                            | SelectI64Condition::U64GreaterOrEqual
                            | SelectI64Condition::I64GreaterOrEqual
                            | SelectI64Condition::U64LessOrEqual
                            | SelectI64Condition::U64GreaterThan),
                        ) if op_cont_ok && !has_case_dispatch_cont => {
                            term_new_cond = Some(c);
                        }
                        Some(
                            c @ (SelectI64Condition::I64LessOrEqual
                            | SelectI64Condition::I64GreaterThan),
                        ) if op_cont_ok
                            && !has_case_dispatch_cont
                            && consumer_rewrites.is_empty() =>
                        {
                            let swapped_cond = if c == SelectI64Condition::I64LessOrEqual {
                                SelectI64Condition::I64GreaterOrEqual
                            } else {
                                SelectI64Condition::I64LessThan
                            };
                            if let Some(saved) = resink_cmp {
                                if matches!(saved.cmp, LiveCompare::Pair(..)) {
                                    term_new_cond = Some(swapped_cond);
                                    swap_cmp_for_term = Some(i);
                                } else {
                                    can_fold = false;
                                }
                            } else if let Some((cmp_idx, LiveCompare::Pair(..))) = live_cmp
                                && can_swap_live_compare_for_branch(
                                    &block.instructions,
                                    cmp_idx,
                                    i,
                                    cond_vreg,
                                    vreg_accounting,
                                    nzcv_units,
                                )
                            {
                                term_new_cond = Some(swapped_cond);
                                swap_cmp_for_term = Some(cmp_idx);
                            } else {
                                can_fold = false;
                            }
                        }
                        _ => {
                            can_fold = false;
                        }
                    }
                }
                let deletes_current_compare = resink_cmp.is_none();
                let delete_provenance_ok = if deletes_current_compare {
                    let cur_prov = &block.instructions[i].provenance;
                    if !cur_prov.edges.is_empty() {
                        false
                    } else if cur_prov.work.is_empty() {
                        true
                    } else if term_new_cond.is_some() && consumer_rewrites.is_empty() {
                        if let Some((cmp_idx, _)) = live_cmp
                            && !delete.contains(cmp_idx as u32)
                        {
                            ((cmp_idx + 1)..i).all(|k| {
                                delete.contains(k as u32)
                                    || !is_work_motion_barrier(&block.instructions[k])
                            }) && merged_provenance_valid(
                                &block.instructions[cmp_idx].provenance,
                                cur_prov,
                            )
                        } else {
                            terminator_allows_work_transfer(&block.terminator)
                                && ((i + 1)..len).all(|k| {
                                    delete.contains(k as u32)
                                        || !is_work_motion_barrier(&block.instructions[k])
                                })
                                && merged_provenance_valid(
                                    &terminator_instruction(&block.terminator).provenance,
                                    cur_prov,
                                )
                        }
                    } else if let Some(&(consumer_idx, _)) = consumer_rewrites.first() {
                        ((i + 1)..=consumer_idx).all(|k| {
                            delete.contains(k as u32)
                                || !is_work_motion_barrier(&block.instructions[k])
                        }) && merged_provenance_valid(
                            &block.instructions[consumer_idx].provenance,
                            cur_prov,
                        )
                    } else {
                        false
                    }
                } else {
                    true
                };
                if can_fold
                    && (!consumer_rewrites.is_empty() || term_new_cond.is_some())
                    && (!deletes_current_compare || !origin_index.has_any(block.instructions[i].id))
                    && delete_provenance_ok
                {
                    for &(j, new_kind) in consumer_rewrites.iter() {
                        block.instructions[j].kind = new_kind;
                    }
                    if let Some(saved) = resink_cmp {
                        // Replace `CompareI64Zero(b)` in place with the earlier compare.
                        let source_comparison = block.instructions[saved.cmp_idx].clone();
                        let destination_instruction = &mut block.instructions[i];
                        destination_instruction.kind = source_comparison.kind;
                        destination_instruction.constraint = source_comparison.constraint;
                        destination_instruction.operands = source_comparison.operands;
                        destination_instruction.implicit_uses = source_comparison.implicit_uses;
                        destination_instruction.implicit_defs = source_comparison.implicit_defs;
                        destination_instruction.clobbers = source_comparison.clobbers;
                        if swap_cmp_for_term == Some(i) {
                            swap_compare_pair_operands(destination_instruction);
                        }
                        vreg_accounting.dec_use(cond_vreg);
                        for op in &destination_instruction.operands {
                            vreg_accounting.bump_use(op.virtual_register);
                        }
                        bool_producers.clear();
                        live_negated_bool = None;
                        live_cmp = extract_live_compare(destination_instruction).map(|c| (i, c));
                    } else {
                        if let Some(cmp_idx) = swap_cmp_for_term {
                            swap_compare_pair_operands(&mut block.instructions[cmp_idx]);
                            bool_producers.clear();
                            live_negated_bool = None;
                            live_cmp = extract_live_compare(&block.instructions[cmp_idx])
                                .map(|c| (cmp_idx, c));
                        }
                        let folded_prov = std::mem::take(&mut block.instructions[i].provenance);
                        if term_new_cond.is_some() && consumer_rewrites.is_empty() {
                            if let Some((cmp_idx, _)) = live_cmp
                                && !delete.contains(cmp_idx as u32)
                            {
                                merge_provenance_data(
                                    &mut block.instructions[cmp_idx].provenance,
                                    folded_prov,
                                );
                            } else {
                                merge_provenance_data(
                                    &mut selected_instructions::terminator_instruction_mut(
                                        &mut block.terminator,
                                    )
                                    .provenance,
                                    folded_prov,
                                );
                            }
                        } else {
                            merge_provenance_data(
                                &mut block.instructions[consumer_rewrites[0].0].provenance,
                                folded_prov,
                            );
                        }
                        delete.insert(i as u32);
                        vreg_accounting.dec_use(cond_vreg);
                    }
                    if let Some(new_cond) = term_new_cond {
                        let (mut term_inst, taken, fallthrough) = match block.terminator.clone() {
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
                            | SelectedTerminator::TailCall { .. } => {
                                unreachable!("checked above")
                            }
                        };
                        block.terminator = match new_cond {
                            SelectI64Condition::NotEqual => {
                                term_inst.kind = SelectedInstructionKind::ConditionalBranchNonZero;
                                SelectedTerminator::ConditionalBranch {
                                    instruction: term_inst,
                                    when_nonzero: taken,
                                    when_zero: fallthrough,
                                }
                            }
                            SelectI64Condition::Equal => {
                                term_inst.kind = SelectedInstructionKind::ConditionalBranchZero;
                                SelectedTerminator::ConditionalBranchZero {
                                    instruction: term_inst,
                                    when_zero: taken,
                                    when_nonzero: fallthrough,
                                }
                            }
                            SelectI64Condition::U64LessThan => {
                                term_inst.kind =
                                    SelectedInstructionKind::ConditionalBranchU64LessThan;
                                SelectedTerminator::ConditionalBranchU64LessThan {
                                    instruction: term_inst,
                                    when_less: taken,
                                    when_not_less: fallthrough,
                                }
                            }
                            SelectI64Condition::I64LessThan => {
                                term_inst.kind =
                                    SelectedInstructionKind::ConditionalBranchI64LessThan;
                                SelectedTerminator::ConditionalBranchI64LessThan {
                                    instruction: term_inst,
                                    when_less: taken,
                                    when_not_less: fallthrough,
                                }
                            }
                            SelectI64Condition::U64GreaterOrEqual => {
                                term_inst.kind =
                                    SelectedInstructionKind::ConditionalBranchU64GreaterOrEqual;
                                SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
                                    instruction: term_inst,
                                    when_not_less: taken,
                                    when_less: fallthrough,
                                }
                            }
                            SelectI64Condition::I64GreaterOrEqual => {
                                term_inst.kind =
                                    SelectedInstructionKind::ConditionalBranchI64GreaterOrEqual;
                                SelectedTerminator::ConditionalBranchI64GreaterOrEqual {
                                    instruction: term_inst,
                                    when_not_less: taken,
                                    when_less: fallthrough,
                                }
                            }
                            SelectI64Condition::U64LessOrEqual => {
                                term_inst.kind =
                                    SelectedInstructionKind::ConditionalBranchU64LessOrEqual;
                                SelectedTerminator::ConditionalBranchU64LessOrEqual {
                                    instruction: term_inst,
                                    when_less_or_equal: taken,
                                    when_greater: fallthrough,
                                }
                            }
                            SelectI64Condition::U64GreaterThan => {
                                term_inst.kind =
                                    SelectedInstructionKind::ConditionalBranchU64GreaterThan;
                                SelectedTerminator::ConditionalBranchU64GreaterThan {
                                    instruction: term_inst,
                                    when_greater: taken,
                                    when_less_or_equal: fallthrough,
                                }
                            }
                            SelectI64Condition::I64LessOrEqual
                            | SelectI64Condition::I64GreaterThan => {
                                unreachable!("filtered above")
                            }
                        };
                    }
                    block_changed = true;
                    continue;
                }
            }

            // 2. Elide duplicate consecutive compare with identical live operands.
            if (!has_mem_accesses || !mem_access_insts.contains(block.instructions[i].id.0))
                && !origin_index.has_any(block.instructions[i].id)
                && block.instructions[i].provenance.edges.is_empty()
                && block.instructions[i]
                    .implicit_defs
                    .iter()
                    .all(|u| nzcv_units.contains(u))
                && block.instructions[i]
                    .clobbers
                    .iter()
                    .all(|u| nzcv_units.contains(u))
                && let Some(cur_cmp) = extract_live_compare(&block.instructions[i])
                && let Some((previous_instruction_index, prev_cmp)) = live_cmp
                && !delete.contains(previous_instruction_index as u32)
                && block.instructions[i].implicit_defs
                    == block.instructions[previous_instruction_index].implicit_defs
            {
                let can_merge_into_prev = block.instructions[i].provenance.work.is_empty()
                    || (((previous_instruction_index + 1)..i).all(|k| {
                        delete.contains(k as u32) || !is_work_motion_barrier(&block.instructions[k])
                    }) && merged_provenance_valid(
                        &block.instructions[previous_instruction_index].provenance,
                        &block.instructions[i].provenance,
                    ));
                if prev_cmp == cur_cmp && can_merge_into_prev {
                    let dup_prov = std::mem::take(&mut block.instructions[i].provenance);
                    merge_provenance_data(
                        &mut block.instructions[previous_instruction_index].provenance,
                        dup_prov,
                    );
                    delete.insert(i as u32);
                    for op in &block.instructions[i].operands {
                        vreg_accounting.dec_use(op.virtual_register);
                    }
                    block_changed = true;
                    continue;
                }

                // 2b. Elide off-by-one immediate compare (`cmp v, #1` or `cmp v, #-1`)
                // when `cmp v, #0` is already live in NZCV and every downstream reader
                // of `cur_cmp`'s flags is a `SelectI64` whose condition has an exact
                // zero-compare equivalent (e.g. signed `>= 1` <-> `> 0`, `< 1` <-> `<= 0`).
                let prev_zero_vreg = match prev_cmp {
                    LiveCompare::Zero(vreg)
                    | LiveCompare::Immediate(
                        vreg,
                        IntegerValue::Signed(0) | IntegerValue::Unsigned(0),
                    ) => Some(vreg),
                    LiveCompare::Pair(..) | LiveCompare::Immediate(..) => None,
                };
                let cur_imm_delta = match cur_cmp {
                    LiveCompare::Immediate(
                        vreg,
                        IntegerValue::Signed(1) | IntegerValue::Unsigned(1),
                    ) => Some((vreg, 1i8)),
                    LiveCompare::Immediate(vreg, IntegerValue::Signed(-1)) => Some((vreg, -1i8)),
                    LiveCompare::Pair(..) | LiveCompare::Immediate(..) | LiveCompare::Zero(..) => {
                        None
                    }
                };
                if let (Some(zero_vreg), Some((cur_vreg, delta))) = (prev_zero_vreg, cur_imm_delta)
                    && zero_vreg == cur_vreg
                {
                    let map_condition =
                        |condition: SelectI64Condition| -> Option<SelectI64Condition> {
                            match (delta, condition) {
                                (1, SelectI64Condition::I64GreaterOrEqual) => {
                                    Some(SelectI64Condition::I64GreaterThan)
                                }
                                (1, SelectI64Condition::I64LessThan) => {
                                    Some(SelectI64Condition::I64LessOrEqual)
                                }
                                (1, SelectI64Condition::U64GreaterOrEqual) => {
                                    Some(SelectI64Condition::NotEqual)
                                }
                                (1, SelectI64Condition::U64LessThan) => {
                                    Some(SelectI64Condition::Equal)
                                }
                                (-1, SelectI64Condition::I64LessOrEqual) => {
                                    Some(SelectI64Condition::I64LessThan)
                                }
                                (-1, SelectI64Condition::I64GreaterThan) => {
                                    Some(SelectI64Condition::I64GreaterOrEqual)
                                }
                                _ => None,
                            }
                        };
                    let mut consumers: Vec<(usize, SelectI64Condition)> = Vec::new();
                    let mut flags_redefined = false;
                    let mut all_consumers_mappable = true;
                    for (scan_index, scan_instruction) in
                        block.instructions.iter().enumerate().skip(i + 1)
                    {
                        if delete.contains(scan_index as u32) {
                            continue;
                        }
                        if inst_reads_nzcv(scan_instruction, nzcv_units) {
                            if let SelectedInstructionKind::SelectI64 { condition } =
                                scan_instruction.kind
                                && scan_instruction.operands.iter().all(|operand| {
                                    operand.fixed_view.is_none()
                                        && operand.tied_to.is_none()
                                        && !operand.early_clobber
                                })
                                && let Some(mapped) = map_condition(condition)
                            {
                                consumers.push((scan_index, mapped));
                            } else {
                                all_consumers_mappable = false;
                                break;
                            }
                        }
                        if inst_writes_nzcv(scan_instruction, nzcv_units) {
                            flags_redefined = true;
                            break;
                        }
                    }
                    if all_consumers_mappable
                        && !consumers.is_empty()
                        && can_merge_into_prev
                        && (flags_redefined || (!term_reads_nzcv && !succ_reads_nzcv))
                    {
                        for (consumer_idx, mapped_condition) in consumers {
                            block.instructions[consumer_idx].kind =
                                SelectedInstructionKind::SelectI64 {
                                    condition: mapped_condition,
                                };
                        }
                        let dup_prov = std::mem::take(&mut block.instructions[i].provenance);
                        merge_provenance_data(
                            &mut block.instructions[previous_instruction_index].provenance,
                            dup_prov,
                        );
                        delete.insert(i as u32);
                        for op in &block.instructions[i].operands {
                            vreg_accounting.dec_use(op.virtual_register);
                        }
                        block_changed = true;
                        continue;
                    }
                }
            }

            // 3. Advance flag / boolean / constant state across `block.instructions[i]`.
            let inst = &block.instructions[i];
            if inst_writes_nzcv(inst, nzcv_units) {
                bool_producers.clear();
                live_negated_bool =
                    extract_bool_compare_operand(inst).and_then(|(b_vreg, nonzero_is_true)| {
                        let saved = *saved_bool_compares.get(b_vreg.0)?;
                        Some(SavedBoolCompare {
                            cmp_idx: saved.cmp_idx,
                            cmp: saved.cmp,
                            cond: if nonzero_is_true {
                                saved.cond.invert()
                            } else {
                                saved.cond
                            },
                        })
                    });
                live_cmp = extract_live_compare(inst).map(|c| (i, c));
            }
            for op in &inst.operands {
                if !matches!(op.access, RegisterOperandAccess::Use) {
                    let def_vreg = op.virtual_register;
                    const_01.remove(def_vreg.0);
                    bool_producers.remove(def_vreg.0);
                    saved_bool_compares.remove(def_vreg.0);
                    if !saved_bool_keys.is_empty() {
                        saved_bool_keys.retain(|&key| {
                            if key == def_vreg {
                                return false;
                            }
                            if let Some(saved) = saved_bool_compares.get(key.0)
                                && saved.cmp.uses_vreg(def_vreg)
                            {
                                saved_bool_compares.remove(key.0);
                                return false;
                            }
                            saved_bool_compares.contains_key(key.0)
                        });
                    }
                    if live_negated_bool.is_some_and(|s| s.cmp.uses_vreg(def_vreg)) {
                        live_negated_bool = None;
                    }
                    if live_cmp.is_some_and(|(_, c)| c.uses_vreg(def_vreg)) {
                        live_cmp = None;
                    }
                }
            }
            let no_fixed = inst
                .operands
                .iter()
                .all(|op| op.fixed_view.is_none() && op.tied_to.is_none() && !op.early_clobber);
            if no_fixed && (!has_mem_accesses || !mem_access_insts.contains(inst.id.0)) {
                let record_saved =
                    |dst: VirtualRegisterId,
                     saved: SavedBoolCompare,
                     map: &mut StampMap<SavedBoolCompare>,
                     keys_vec: &mut Vec<VirtualRegisterId>| {
                        if !map.contains_key(dst.0) {
                            keys_vec.push(dst);
                        }
                        map.insert(dst.0, saved);
                    };
                // Only tracks boolean/constant producers; unrelated instructions are already invalidated above.
                if let SelectedInstructionKind::MaterializeI64 { value } = inst.kind
                    && inst.operands.len() == 1
                    && inst.operands[0].access == RegisterOperandAccess::Def
                {
                    match value {
                        IntegerValue::Unsigned(0) | IntegerValue::Signed(0) => {
                            const_01.insert(inst.operands[0].virtual_register.0, 0);
                        }
                        IntegerValue::Unsigned(1) | IntegerValue::Signed(1) => {
                            const_01.insert(inst.operands[0].virtual_register.0, 1);
                        }
                        IntegerValue::Unsigned(_) | IntegerValue::Signed(_) => {}
                    }
                } else if inst.operands.len() == 1
                    && inst.operands[0].access == RegisterOperandAccess::Def
                    && inst_reads_nzcv(inst, nzcv_units)
                {
                    let kind = inst.kind;
                    if let Some(cond) = SelectI64Condition::from_materialize_boolean(kind) {
                        let dst = inst.operands[0].virtual_register;
                        bool_producers.insert(dst.0, cond);
                        if kind == SelectedInstructionKind::MaterializeBooleanEqual
                            && let Some(neg_saved) = live_negated_bool
                        {
                            record_saved(
                                dst,
                                neg_saved,
                                saved_bool_compares,
                                &mut *saved_bool_keys,
                            );
                        } else if let Some((cmp_idx, cmp)) = live_cmp {
                            record_saved(
                                dst,
                                SavedBoolCompare { cmp_idx, cmp, cond },
                                saved_bool_compares,
                                &mut *saved_bool_keys,
                            );
                        }
                    }
                } else if let SelectedInstructionKind::SelectI64 { condition } = inst.kind
                    && inst.operands.len() == 3
                    && inst.operands[0].access == RegisterOperandAccess::Use
                    && inst.operands[1].access == RegisterOperandAccess::Use
                    && inst.operands[2].access == RegisterOperandAccess::Def
                    && inst_reads_nzcv(inst, nzcv_units)
                {
                    let true_vreg = inst.operands[0].virtual_register;
                    let false_vreg = inst.operands[1].virtual_register;
                    let dst = inst.operands[2].virtual_register;
                    let instruction_id = inst.id;
                    let t_class = inst.operands[0].class;
                    let destination_class = inst.operands[2].class;
                    let pure_flags = inst.implicit_defs.is_empty() && inst.clobbers.is_empty();
                    if pure_flags
                        && true_vreg == false_vreg
                        && let Some(crow) = copy_row
                        && t_class == crow.operands[0].class
                        && destination_class == crow.operands[1].class
                    {
                        let instruction_mut = &mut block.instructions[i];
                        instruction_mut.kind = SelectedInstructionKind::CopyI64;
                        instruction_mut.constraint = keys.copy_i64;
                        instruction_mut.operands =
                            super::cleanup::make_operands(crow, &[true_vreg, dst]).into();
                        instruction_mut.implicit_uses = (crow.implicit_uses.as_slice()).into();
                        instruction_mut.implicit_defs = (crow.implicit_defs.as_slice()).into();
                        instruction_mut.clobbers = (crow.clobbers.as_slice()).into();
                        vreg_accounting.dec_use(true_vreg);
                        rehomed_origins.push((dst, instruction_id, 1));
                        block_changed = true;
                    } else {
                        let t = const_01
                            .get(true_vreg.0)
                            .or_else(|| global_const_01.get(true_vreg.0))
                            .copied();
                        let f = const_01
                            .get(false_vreg.0)
                            .or_else(|| global_const_01.get(false_vreg.0))
                            .copied();
                        let eff_cond = match (t, f) {
                            (Some(1), Some(0)) => Some(condition),
                            (Some(0), Some(1)) => Some(condition.invert()),
                            _ => None,
                        };
                        if let Some(mut eff_cond) = eff_cond {
                            if pure_flags
                                && let Some(mrow) = mat_bool_row
                                && destination_class == mrow.operands[0].class
                                && block.instructions[i].implicit_uses == mrow.implicit_uses
                            {
                                let lowered_kind = if let Some(mat_kind) =
                                    materialize_boolean_for_cond(eff_cond)
                                {
                                    Some(mat_kind)
                                } else if let Some((cmp_idx, LiveCompare::Pair(..))) = live_cmp
                                    && !delete.contains(cmp_idx as u32)
                                    && let Some(swapped_kind) =
                                        materialize_boolean_for_cond(eff_cond.swap_operands())
                                {
                                    // Safe to swap `CompareI64(a, b)` -> `CompareI64(b, a)` iff
                                    // this `SelectI64` is the sole flag reader of `cmp_idx`.
                                    let mut other_reader = false;
                                    let mut flags_overwritten = false;
                                    for (k, scan) in
                                        block.instructions.iter().enumerate().skip(cmp_idx + 1)
                                    {
                                        if delete.contains(k as u32) || k == i {
                                            continue;
                                        }
                                        if inst_reads_nzcv(scan, nzcv_units) {
                                            other_reader = true;
                                            break;
                                        }
                                        if inst_writes_nzcv(scan, nzcv_units) {
                                            flags_overwritten = true;
                                            break;
                                        }
                                    }
                                    if !other_reader
                                        && (flags_overwritten
                                            || (!term_reads_nzcv && !succ_reads_nzcv))
                                    {
                                        swap_compare_pair_operands(
                                            &mut block.instructions[cmp_idx],
                                        );
                                        bool_producers.clear();
                                        live_negated_bool = None;
                                        live_cmp =
                                            extract_live_compare(&block.instructions[cmp_idx])
                                                .map(|c| (cmp_idx, c));
                                        eff_cond = eff_cond.swap_operands();
                                        Some(swapped_kind)
                                    } else {
                                        None
                                    }
                                } else {
                                    None
                                };
                                if let Some(mat_kind) = lowered_kind {
                                    let instruction_mut = &mut block.instructions[i];
                                    instruction_mut.kind = mat_kind;
                                    instruction_mut.constraint = keys.materialize_boolean;
                                    instruction_mut.operands =
                                        super::cleanup::make_operands(mrow, &[dst]).into();
                                    instruction_mut.implicit_uses =
                                        (mrow.implicit_uses.as_slice()).into();
                                    instruction_mut.implicit_defs =
                                        (mrow.implicit_defs.as_slice()).into();
                                    instruction_mut.clobbers = (mrow.clobbers.as_slice()).into();
                                    vreg_accounting.dec_use(true_vreg);
                                    vreg_accounting.dec_use(false_vreg);
                                    rehomed_origins.push((dst, instruction_id, 0));
                                    block_changed = true;
                                }
                            }
                            bool_producers.insert(dst.0, eff_cond);
                            if let Some((cmp_idx, cmp)) = live_cmp {
                                record_saved(
                                    dst,
                                    SavedBoolCompare {
                                        cmp_idx,
                                        cmp,
                                        cond: eff_cond,
                                    },
                                    saved_bool_compares,
                                    &mut *saved_bool_keys,
                                );
                            }
                        }
                    }
                } else if let SelectedInstructionKind::CopyI64
                | SelectedInstructionKind::ZeroExtendU8 = inst.kind
                    && inst.operands.len() == 2
                    && inst.operands[0].access == RegisterOperandAccess::Use
                    && inst.operands[1].access == RegisterOperandAccess::Def
                {
                    let source_register = inst.operands[0].virtual_register;
                    let dst = inst.operands[1].virtual_register;
                    if let Some(&cond) = bool_producers.get(source_register.0) {
                        bool_producers.insert(dst.0, cond);
                    }
                    if let Some(&saved) = saved_bool_compares.get(source_register.0) {
                        record_saved(dst, saved, saved_bool_compares, &mut *saved_bool_keys);
                    }
                    if let Some(&c) = const_01.get(source_register.0) {
                        const_01.insert(dst.0, c);
                    }
                }
            }
        }

        if block_changed {
            // Remove now-dead `MaterializeBoolean*`, boolean `SelectI64`, `CopyI64`,
            // `ZeroExtendU8`, and `MaterializeI64` instructions left unused after folding.
            for i in (0..len).rev() {
                if delete.contains(i as u32) {
                    continue;
                }
                let inst = &block.instructions[i];
                let dce_eligible = SelectI64Condition::from_materialize_boolean(inst.kind)
                    .is_some()
                    || matches!(
                        inst.kind,
                        SelectedInstructionKind::SelectI64 { .. }
                            | SelectedInstructionKind::CopyI64
                            | SelectedInstructionKind::ZeroExtendU8
                            | SelectedInstructionKind::MaterializeI64 { .. }
                    );
                if !dce_eligible
                    || (has_mem_accesses && mem_access_insts.contains(inst.id.0))
                    || super::cleanup::is_protected_foreign_instruction(
                        inst,
                        &protected_foreign_ops,
                        &protected_foreign_return_insts,
                    )
                    || !inst.implicit_defs.is_empty()
                    || !inst.clobbers.is_empty()
                    || inst.provenance.has_any_obligations()
                    || !inst.provenance.edges.is_empty()
                    || inst.operands.iter().any(|op| {
                        op.fixed_view.is_some() || op.tied_to.is_some() || op.early_clobber
                    })
                {
                    continue;
                }
                let mut defs = inst
                    .operands
                    .iter()
                    .filter(|op| op.access == RegisterOperandAccess::Def);
                let Some(def_op) = defs.next() else {
                    continue;
                };
                if defs.next().is_some()
                    || origin_index.has_other(inst.id, def_op.virtual_register)
                    || vreg_accounting.is_multi_def(def_op.virtual_register)
                    || vreg_accounting.use_count(def_op.virtual_register) != 0
                {
                    continue;
                }
                let has_work = !inst.provenance.work.is_empty();
                let later_host = (i + 1..len).find(|&k| {
                    !delete.contains(k as u32)
                        && !super::cleanup::is_protected_foreign_instruction(
                            &block.instructions[k],
                            &protected_foreign_ops,
                            &protected_foreign_return_insts,
                        )
                });
                let body_host = if let Some(host_idx) = later_host {
                    if has_work
                        && (is_work_motion_barrier(&block.instructions[host_idx])
                            || !merged_provenance_valid(
                                &block.instructions[host_idx].provenance,
                                &inst.provenance,
                            ))
                    {
                        continue;
                    }
                    Some(host_idx)
                } else if let Some(previous_instruction_index) = (0..i).rev().find(|&k| {
                    !delete.contains(k as u32)
                        && !super::cleanup::is_protected_foreign_instruction(
                            &block.instructions[k],
                            &protected_foreign_ops,
                            &protected_foreign_return_insts,
                        )
                }) {
                    let previous_instruction = &block.instructions[previous_instruction_index];
                    if !is_work_motion_barrier(previous_instruction)
                        && (!has_work
                            || merged_provenance_valid(
                                &previous_instruction.provenance,
                                &inst.provenance,
                            ))
                    {
                        Some(previous_instruction_index)
                    } else {
                        None
                    }
                } else {
                    None
                };
                if body_host.is_none()
                    && has_work
                    && (!terminator_allows_work_transfer(&block.terminator)
                        || !merged_provenance_valid(
                            &terminator_instruction(&block.terminator).provenance,
                            &inst.provenance,
                        ))
                {
                    continue;
                }
                for op in &inst.operands {
                    if op.access == RegisterOperandAccess::Use {
                        vreg_accounting.dec_use(op.virtual_register);
                    }
                }
                let dead_prov = std::mem::take(&mut block.instructions[i].provenance);
                if let Some(host_idx) = body_host {
                    merge_provenance_data(&mut block.instructions[host_idx].provenance, dead_prov);
                } else {
                    let term_prov = &mut selected_instructions::terminator_instruction_mut(
                        &mut block.terminator,
                    )
                    .provenance;
                    merge_provenance_data(term_prov, dead_prov);
                }
                delete.insert(i as u32);
            }

            // Also delete any scalar compares left flag-dead after dead MaterializeBoolean*
            // removal (e.g., when a compare was sunk past flag-clobbering ALU ops).
            let mut flags_live = term_reads_nzcv || succ_reads_nzcv;
            for i in (0..len).rev() {
                if delete.contains(i as u32) {
                    continue;
                }
                let inst = &block.instructions[i];
                if extract_live_compare(inst).is_some()
                    && !flags_live
                    && (!has_mem_accesses || !mem_access_insts.contains(inst.id.0))
                    && !super::cleanup::is_protected_foreign_instruction(
                        inst,
                        &protected_foreign_ops,
                        &protected_foreign_return_insts,
                    )
                    && !origin_index.has_any(inst.id)
                    && inst.implicit_defs.iter().all(|u| nzcv_units.contains(u))
                    && inst.clobbers.iter().all(|u| nzcv_units.contains(u))
                    && inst.provenance.edges.is_empty()
                {
                    let has_work = !inst.provenance.work.is_empty();
                    let later_host = (i + 1..len).find(|&k| {
                        !delete.contains(k as u32)
                            && !super::cleanup::is_protected_foreign_instruction(
                                &block.instructions[k],
                                &protected_foreign_ops,
                                &protected_foreign_return_insts,
                            )
                    });
                    let can_transfer = if let Some(host_idx) = later_host {
                        !has_work
                            || (!is_work_motion_barrier(&block.instructions[host_idx])
                                && merged_provenance_valid(
                                    &block.instructions[host_idx].provenance,
                                    &inst.provenance,
                                ))
                    } else {
                        !has_work
                            || (terminator_allows_work_transfer(&block.terminator)
                                && merged_provenance_valid(
                                    &terminator_instruction(&block.terminator).provenance,
                                    &inst.provenance,
                                ))
                    };
                    if can_transfer {
                        for op in &inst.operands {
                            vreg_accounting.dec_use(op.virtual_register);
                        }
                        let dead_prov = std::mem::take(&mut block.instructions[i].provenance);
                        if let Some(host_idx) = later_host {
                            merge_provenance_data(
                                &mut block.instructions[host_idx].provenance,
                                dead_prov,
                            );
                        } else {
                            let term_prov = &mut selected_instructions::terminator_instruction_mut(
                                &mut block.terminator,
                            )
                            .provenance;
                            merge_provenance_data(term_prov, dead_prov);
                        }
                        delete.insert(i as u32);
                        continue;
                    }
                }
                if inst_reads_nzcv(inst, nzcv_units) {
                    flags_live = true;
                } else if inst_writes_nzcv(inst, nzcv_units) {
                    flags_live = false;
                }
            }

            let mut idx = 0usize;
            block.instructions.retain(|_| {
                let keep = !delete.contains(idx as u32);
                idx += 1;
                keep
            });
            changed = true;
        }
    }

    if !rehomed_origins.is_empty() {
        for vreg in &mut function.virtual_registers {
            if let VirtualRegisterOrigin::InstructionScratch {
                instruction,
                operand,
            } = &mut vreg.origin
                && let Some(&(_, _, new_operand)) =
                    rehomed_origins.iter().find(|&&(id, instruction_id, _)| {
                        id == vreg.id && instruction_id == *instruction
                    })
            {
                *operand = new_operand;
            }
        }
    }

    changed
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::selected_rewrites::vector_promotion::fixtures::*;
    use register_environment::baseline_target_register_environment;
    use register_model::RegisterClassId;
    use selected_instructions::{
        SelectedFunctionContracts, SelectedLocalStorageSlot, SelectedMemoryAccess,
        SelectedMemoryAccessOrigin,
    };
    use semantic_vocabulary::{
        BlockId, EdgeId, IntegerSign, IntegerType, MachineId, PlaceId, ScalarType,
    };
    use target::NativeTarget;

    fn test_i64_type() -> ScalarType {
        ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).expect("i64"))
    }

    fn make_vreg(
        id: u32,
        class: RegisterClassId,
        origin: VirtualRegisterOrigin,
    ) -> VirtualRegister {
        plain_virtual_register(VirtualRegisterId(id), class, test_i64_type(), origin)
    }

    fn empty_function(
        virtual_registers: Vec<VirtualRegister>,
        local_storage_slots: Vec<SelectedLocalStorageSlot>,
        memory_accesses: Vec<SelectedMemoryAccess>,
        blocks: SelectedBlocks,
    ) -> SelectedFunction {
        SelectedFunction {
            contracts: std::sync::Arc::new(SelectedFunctionContracts {
                provenance: target_vocabulary::TerminalPsiProvenance {
                    operations: std::sync::Arc::from([]),
                    edges: std::sync::Arc::from([]),
                },
                local_storage_slots,
                memory_accesses,
                ..empty_contracts(MachineId::new(1).unwrap(), virtual_registers)
            }),
            entry_block: SelectedBlockId(0),
            blocks,
        }
    }

    #[test]
    fn out_of_range_vreg_lookups_fail_closed_and_spill_refs_are_counted() {
        let mut accounting = VregAccounting::default();
        accounting.reset_with_cap(2);
        accounting.bump_use(VirtualRegisterId(1));
        assert_eq!(accounting.use_count(VirtualRegisterId(0)), 0);
        assert_eq!(accounting.use_count(VirtualRegisterId(99)), usize::MAX);
        assert!(!accounting.is_multi_def(VirtualRegisterId(0)));
        assert!(accounting.is_multi_def(VirtualRegisterId(99)));

        let gpr = RegisterClassId(0);
        let function = empty_function(
            vec![
                make_vreg(0, gpr, scratch_origin(1, 0)),
                make_vreg(1, gpr, scratch_origin(2, 0)),
                make_vreg(2, gpr, scratch_origin(3, 0)),
                make_vreg(
                    3,
                    gpr,
                    VirtualRegisterOrigin::SpillAddress {
                        instruction: SelectedInstructionId(4),
                        register: VirtualRegisterId(0),
                    },
                ),
            ],
            vec![SelectedLocalStorageSlot {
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
            vec![SelectedMemoryAccess {
                instruction: SelectedInstructionId(5),
                origin: SelectedMemoryAccessOrigin::Block(BlockId::new(1).unwrap()),
                place: PlaceId::new(1).unwrap(),
                byte_offset: 0,
                byte_count: 8,
                role: SelectedMemoryAccessRole::ReadLocal {
                    slot: LocalStorageSlotId::Spill {
                        register: VirtualRegisterId(2),
                    },
                },
            }],
            Vec::new().into(),
        );
        let mut block_entry_param_seen = StampSet::default();
        count_function_vreg_uses_and_multi_def_into(
            &function,
            &mut accounting,
            &mut block_entry_param_seen,
        );
        assert_eq!(accounting.use_count(VirtualRegisterId(0)), 1);
        assert_eq!(accounting.use_count(VirtualRegisterId(1)), 1);
        assert_eq!(accounting.use_count(VirtualRegisterId(2)), 1);
        assert_eq!(accounting.use_count(VirtualRegisterId(3)), 0);
    }

    #[test]
    fn successor_flag_reader_blocks_flag_reuse_fold() {
        let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
        let keys = env.selected_keys();
        let select_key = keys.select_i64.expect("aarch64 select_i64");
        let nzcv_units = env
            .constraint(select_key)
            .expect("select row")
            .implicit_uses
            .clone();
        let gpr = env.constraint(keys.materialize_i64).unwrap().operands[0].class;

        let make_block_pair = |succ_reads_nzcv: bool| {
            let b0 = block_from_raw_ids(
                0,
                1,
                vec![
                    SelectedInstruction {
                        implicit_defs: (nzcv_units.clone()).into(),
                        ..plain_instruction(
                            SelectedInstructionId(1),
                            SelectedInstructionKind::CompareI64,
                            keys.compare_i64,
                            (vec![
                                plain_register_operand(
                                    0,
                                    VirtualRegisterId(0),
                                    RegisterOperandAccess::Use,
                                    gpr,
                                ),
                                plain_register_operand(
                                    1,
                                    VirtualRegisterId(1),
                                    RegisterOperandAccess::Use,
                                    gpr,
                                ),
                            ])
                            .into(),
                        )
                    },
                    SelectedInstruction {
                        implicit_uses: (nzcv_units.clone()).into(),
                        ..plain_instruction(
                            SelectedInstructionId(2),
                            SelectedInstructionKind::MaterializeBooleanEqual,
                            keys.materialize_boolean,
                            (vec![plain_register_operand(
                                0,
                                VirtualRegisterId(2),
                                RegisterOperandAccess::Def,
                                gpr,
                            )])
                            .into(),
                        )
                    },
                    SelectedInstruction {
                        implicit_defs: (nzcv_units.clone()).into(),
                        ..plain_instruction(
                            SelectedInstructionId(3),
                            SelectedInstructionKind::CompareI64Zero,
                            keys.compare_i64_zero,
                            (vec![plain_register_operand(
                                0,
                                VirtualRegisterId(2),
                                RegisterOperandAccess::Use,
                                gpr,
                            )])
                            .into(),
                        )
                    },
                    SelectedInstruction {
                        implicit_uses: (nzcv_units.clone()).into(),
                        ..plain_instruction(
                            SelectedInstructionId(4),
                            SelectedInstructionKind::SelectI64 {
                                condition: SelectI64Condition::NotEqual,
                            },
                            select_key,
                            (vec![
                                plain_register_operand(
                                    0,
                                    VirtualRegisterId(0),
                                    RegisterOperandAccess::Use,
                                    gpr,
                                ),
                                plain_register_operand(
                                    1,
                                    VirtualRegisterId(1),
                                    RegisterOperandAccess::Use,
                                    gpr,
                                ),
                                plain_register_operand(
                                    2,
                                    VirtualRegisterId(3),
                                    RegisterOperandAccess::Def,
                                    gpr,
                                ),
                            ])
                            .into(),
                        )
                    },
                ],
                jump_to(5, keys.jump, 1, 2, 1),
            );
            let b1_inst = if succ_reads_nzcv {
                SelectedInstruction {
                    implicit_uses: (nzcv_units.clone()).into(),
                    ..plain_instruction(
                        SelectedInstructionId(6),
                        SelectedInstructionKind::MaterializeBooleanEqual,
                        keys.materialize_boolean,
                        (vec![plain_register_operand(
                            0,
                            VirtualRegisterId(4),
                            RegisterOperandAccess::Def,
                            gpr,
                        )])
                        .into(),
                    )
                }
            } else {
                SelectedInstruction {
                    implicit_defs: (nzcv_units.clone()).into(),
                    ..plain_instruction(
                        SelectedInstructionId(6),
                        SelectedInstructionKind::CompareI64Zero,
                        keys.compare_i64_zero,
                        (vec![plain_register_operand(
                            0,
                            VirtualRegisterId(3),
                            RegisterOperandAccess::Use,
                            gpr,
                        )])
                        .into(),
                    )
                }
            };
            let b1 = block_from_raw_ids(
                1,
                2,
                vec![b1_inst],
                return_unit_terminator(7, keys.return_unit, 2),
            );
            empty_function(
                vec![
                    make_vreg(0, gpr, entry_origin(0, 1)),
                    make_vreg(1, gpr, entry_origin(1, 2)),
                    make_vreg(2, gpr, scratch_origin(2, 0)),
                    make_vreg(3, gpr, scratch_origin(4, 2)),
                    make_vreg(4, gpr, scratch_origin(6, 0)),
                ],
                Vec::new(),
                Vec::new(),
                vec![b0, b1].into(),
            )
        };

        let mut func_live = make_block_pair(true);
        assert!(
            !fold_select_flag_reuse(&mut func_live, &env, &keys),
            "must not delete CompareI64Zero when successor reads NZCV on entry"
        );
        assert!(
            func_live.blocks[0]
                .instructions
                .iter()
                .any(|inst| inst.kind == SelectedInstructionKind::CompareI64Zero)
        );

        let mut func_dead = make_block_pair(false);
        assert!(
            fold_select_flag_reuse(&mut func_dead, &env, &keys),
            "should fold CompareI64Zero when successor overwrites NZCV first"
        );
        assert!(
            !func_dead.blocks[0]
                .instructions
                .iter()
                .any(|inst| inst.kind == SelectedInstructionKind::CompareI64Zero)
        );
    }

    #[test]
    fn fold_select_flag_reuse_guards_duplicate_compare_work_barriers_and_edges() {
        use operation_evidence::provenance::{PsiProvenance, WorkSettlement};
        use semantic_vocabulary::OperationId;

        let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
        let keys = env.selected_keys();
        let cmp_row = env.constraint(keys.compare_i64).unwrap();
        let mat_bool_row = env.constraint(keys.materialize_boolean).unwrap();
        let gpr = cmp_row.operands[0].class;

        let make_func = |with_work_barrier: bool, with_edge: bool| {
            let op_id = OperationId::new(1).unwrap();
            let mut dup_prov = SelectedInstructionProvenance::default();
            if with_work_barrier {
                dup_prov.operations.push(op_id);
                dup_prov.work.push(WorkSettlement {
                    site: PsiProvenance::Operation(op_id),
                    units: 1,
                });
            }
            if with_edge {
                dup_prov.edges.push(EdgeId::new(7).unwrap());
            }
            let mut instructions = vec![instruction_from_constraint_row(
                SelectedInstructionId(1),
                SelectedInstructionKind::CompareI64,
                keys.compare_i64,
                (cleanup::make_operands(cmp_row, &[VirtualRegisterId(0), VirtualRegisterId(1)]))
                    .into(),
                cmp_row,
            )];
            if with_work_barrier {
                instructions.push(instruction_without_operands(
                    SelectedInstructionId(2),
                    SelectedInstructionKind::AtomicFence,
                    keys.jump,
                ));
            }
            instructions.push(SelectedInstruction {
                provenance: dup_prov,
                ..instruction_from_constraint_row(
                    SelectedInstructionId(3),
                    SelectedInstructionKind::CompareI64,
                    keys.compare_i64,
                    (cleanup::make_operands(
                        cmp_row,
                        &[VirtualRegisterId(0), VirtualRegisterId(1)],
                    ))
                    .into(),
                    cmp_row,
                )
            });
            instructions.push(instruction_from_constraint_row(
                SelectedInstructionId(4),
                SelectedInstructionKind::MaterializeBooleanEqual,
                keys.materialize_boolean,
                (cleanup::make_operands(mat_bool_row, &[VirtualRegisterId(2)])).into(),
                mat_bool_row,
            ));
            let ret_row = env.constraint(keys.return_i64).unwrap();
            empty_function(
                vec![
                    make_vreg(0, gpr, entry_origin(0, 1)),
                    make_vreg(1, gpr, entry_origin(1, 2)),
                    make_vreg(2, gpr, scratch_origin(4, 0)),
                ],
                Vec::new(),
                Vec::new(),
                vec![block_from_raw_ids(
                    0,
                    1,
                    instructions,
                    return_terminator(
                        instruction_from_constraint_row(
                            SelectedInstructionId(5),
                            SelectedInstructionKind::ReturnScalar,
                            keys.return_i64,
                            (cleanup::make_operands(ret_row, &[VirtualRegisterId(2)])).into(),
                            ret_row,
                        ),
                        1,
                    ),
                )]
                .into(),
            )
        };

        let mut plain = make_func(false, false);
        assert!(
            fold_select_flag_reuse(&mut plain, &env, &keys),
            "plain duplicate compare should be elided"
        );
        assert_eq!(plain.blocks[0].instructions.len(), 2);

        let mut blocked_barrier = make_func(true, false);
        assert!(
            !fold_select_flag_reuse(&mut blocked_barrier, &env, &keys),
            "must not move duplicate compare work settlement backward across AtomicFence"
        );
        assert_eq!(blocked_barrier.blocks[0].instructions.len(), 4);

        let mut blocked_edge = make_func(false, true);
        assert!(
            !fold_select_flag_reuse(&mut blocked_edge, &env, &keys),
            "must not delete duplicate compare carrying provenance edges"
        );
        assert_eq!(blocked_edge.blocks[0].instructions.len(), 3);

        // Negative twin: duplicate compare carrying inlined_obligations must not be elided.
        let mut blocked_inlined_obl = make_func(false, false);
        blocked_inlined_obl.blocks[0].instructions[1]
            .provenance
            .push_inlined_obligation(
                MachineId::new(2).unwrap(),
                semantic_vocabulary::ObligationId::new(1).unwrap(),
            );
        assert!(
            !fold_select_flag_reuse(&mut blocked_inlined_obl, &env, &keys),
            "must not elide duplicate compare carrying inlined_obligations"
        );

        // Negative twin: duplicate compare work must not move backward across an inlined_obligations barrier.
        let mut blocked_obl_barrier = make_func(true, false);
        let mut obl_prov = SelectedInstructionProvenance::default();
        obl_prov.push_inlined_obligation(
            MachineId::new(2).unwrap(),
            semantic_vocabulary::ObligationId::new(1).unwrap(),
        );
        blocked_obl_barrier.blocks[0].instructions[1].kind = SelectedInstructionKind::CopyI64;
        blocked_obl_barrier.blocks[0].instructions[1].provenance = obl_prov;
        assert!(
            !fold_select_flag_reuse(&mut blocked_obl_barrier, &env, &keys),
            "must not move duplicate compare work backward across an inlined_obligations barrier"
        );

        // Negative twin: duplicate compare with extra non-NZCV implicit_defs or clobbers must not be elided.
        let mut blocked_extra_def = make_func(false, false);
        blocked_extra_def.blocks[0].instructions[1]
            .implicit_defs
            .push(register_model::RegisterUnitId(999));
        assert!(
            !fold_select_flag_reuse(&mut blocked_extra_def, &env, &keys),
            "must not elide duplicate compare carrying extra non-NZCV implicit_defs"
        );
        let mut blocked_extra_clobber = make_func(false, false);
        blocked_extra_clobber.blocks[0].instructions[1]
            .clobbers
            .push(register_model::RegisterUnitId(999));
        assert!(
            !fold_select_flag_reuse(&mut blocked_extra_clobber, &env, &keys),
            "must not elide duplicate compare carrying extra non-NZCV clobbers"
        );

        // Negative twin: duplicate compare with early_clobber operand must not be elided.
        let mut blocked_early_clobber = make_func(false, false);
        blocked_early_clobber.blocks[0].instructions[1].operands[0].early_clobber = true;
        assert!(
            !fold_select_flag_reuse(&mut blocked_early_clobber, &env, &keys),
            "must not elide duplicate compare carrying an early_clobber operand"
        );
    }

    #[test]
    fn select_boolean_lowers_to_materialize_boolean_and_swaps_greater_compare() {
        for target in [NativeTarget::windows_x64(), NativeTarget::linux_arm64()] {
            let env = baseline_target_register_environment(target).unwrap();
            let keys = env.selected_keys();
            let cmp_row = env.constraint(keys.compare_i64).unwrap();
            let cmp_imm_row = env.constraint(keys.compare_i64_immediate).unwrap();
            let mat_row = env.constraint(keys.materialize_i64).unwrap();
            let select_key = keys.select_i64.unwrap();
            let select_row = env.constraint(select_key).unwrap();
            let ret_row = env.constraint(keys.return_i64).unwrap();
            let gpr = cmp_row.operands[0].class;

            let build_select_fn = |cond: SelectI64Condition,
                                   use_imm_cmp: bool,
                                   true_const: Option<u64>,
                                   false_const: Option<u64>| {
                let mut instructions = Vec::new();
                let t_vreg = if let Some(val) = true_const {
                    instructions.push(instruction_from_constraint_row(
                        SelectedInstructionId(1),
                        SelectedInstructionKind::MaterializeI64 {
                            value: IntegerValue::Unsigned(u128::from(val)),
                        },
                        keys.materialize_i64,
                        (cleanup::make_operands(mat_row, &[VirtualRegisterId(2)])).into(),
                        mat_row,
                    ));
                    VirtualRegisterId(2)
                } else {
                    VirtualRegisterId(0)
                };
                let f_vreg = if let Some(val) = false_const {
                    instructions.push(instruction_from_constraint_row(
                        SelectedInstructionId(2),
                        SelectedInstructionKind::MaterializeI64 {
                            value: IntegerValue::Unsigned(u128::from(val)),
                        },
                        keys.materialize_i64,
                        (cleanup::make_operands(mat_row, &[VirtualRegisterId(3)])).into(),
                        mat_row,
                    ));
                    VirtualRegisterId(3)
                } else {
                    VirtualRegisterId(0)
                };
                if use_imm_cmp {
                    instructions.push(instruction_from_constraint_row(
                        SelectedInstructionId(3),
                        SelectedInstructionKind::CompareI64Immediate {
                            immediate: IntegerValue::Unsigned(5),
                        },
                        keys.compare_i64_immediate,
                        (cleanup::make_operands(cmp_imm_row, &[VirtualRegisterId(0)])).into(),
                        cmp_imm_row,
                    ));
                } else {
                    instructions.push(instruction_from_constraint_row(
                        SelectedInstructionId(3),
                        SelectedInstructionKind::CompareI64,
                        keys.compare_i64,
                        (cleanup::make_operands(
                            cmp_row,
                            &[VirtualRegisterId(0), VirtualRegisterId(1)],
                        ))
                        .into(),
                        cmp_row,
                    ));
                }
                instructions.push(instruction_from_constraint_row(
                    SelectedInstructionId(4),
                    SelectedInstructionKind::SelectI64 { condition: cond },
                    select_key,
                    (cleanup::make_operands(select_row, &[t_vreg, f_vreg, VirtualRegisterId(4)]))
                        .into(),
                    select_row,
                ));
                empty_function(
                    vec![
                        make_vreg(0, gpr, entry_origin(0, 1)),
                        make_vreg(1, gpr, entry_origin(1, 2)),
                        make_vreg(2, gpr, scratch_origin(1, 0)),
                        make_vreg(3, gpr, scratch_origin(2, 0)),
                        make_vreg(4, gpr, scratch_origin(4, 2)),
                    ],
                    Vec::new(),
                    Vec::new(),
                    vec![block_from_raw_ids(
                        0,
                        1,
                        instructions,
                        return_terminator(
                            instruction_from_constraint_row(
                                SelectedInstructionId(5),
                                SelectedInstructionKind::ReturnScalar,
                                keys.return_i64,
                                (cleanup::make_operands(ret_row, &[VirtualRegisterId(4)])).into(),
                                ret_row,
                            ),
                            1,
                        ),
                    )]
                    .into(),
                )
            };

            // Positive 1: `SelectI64(U64LessOrEqual, 1, 0)` -> `MaterializeBooleanU64LessOrEqual`
            // and dead `MaterializeI64(1)` / `MaterializeI64(0)` are removed.
            let mut direct =
                build_select_fn(SelectI64Condition::U64LessOrEqual, false, Some(1), Some(0));
            assert!(fold_select_flag_reuse(&mut direct, &env, &keys));
            assert_eq!(
                direct.blocks[0]
                    .instructions
                    .iter()
                    .map(|i| i.kind)
                    .collect::<Vec<_>>(),
                vec![
                    SelectedInstructionKind::CompareI64,
                    SelectedInstructionKind::MaterializeBooleanU64LessOrEqual,
                ],
                "{target:?}: SelectI64(U64LessOrEqual, 1, 0) must lower to CompareI64 + MaterializeBooleanU64LessOrEqual"
            );
            selected_instructions::verify_selected_function_invariants(&direct).unwrap();

            // Positive 2: `SelectI64(U64GreaterThan, 0, 1)` -> inverted `MaterializeBooleanU64LessOrEqual`.
            let mut inverted =
                build_select_fn(SelectI64Condition::U64GreaterThan, false, Some(0), Some(1));
            assert!(fold_select_flag_reuse(&mut inverted, &env, &keys));
            assert_eq!(
                inverted.blocks[0]
                    .instructions
                    .iter()
                    .map(|i| i.kind)
                    .collect::<Vec<_>>(),
                vec![
                    SelectedInstructionKind::CompareI64,
                    SelectedInstructionKind::MaterializeBooleanU64LessOrEqual,
                ],
                "{target:?}: SelectI64(U64GreaterThan, 0, 1) must invert to MaterializeBooleanU64LessOrEqual"
            );
            selected_instructions::verify_selected_function_invariants(&inverted).unwrap();

            // Positive 3: `CompareI64(a, b); SelectI64(U64GreaterThan, 1, 0)` swaps compare to
            // `CompareI64(b, a)` + `MaterializeBooleanU64LessThan`.
            let mut swapped =
                build_select_fn(SelectI64Condition::U64GreaterThan, false, Some(1), Some(0));
            assert!(fold_select_flag_reuse(&mut swapped, &env, &keys));
            assert_eq!(
                swapped.blocks[0]
                    .instructions
                    .iter()
                    .map(|i| i.kind)
                    .collect::<Vec<_>>(),
                vec![
                    SelectedInstructionKind::CompareI64,
                    SelectedInstructionKind::MaterializeBooleanU64LessThan,
                ],
                "{target:?}: SelectI64(U64GreaterThan, 1, 0) must swap CompareI64 and emit MaterializeBooleanU64LessThan"
            );
            assert_eq!(
                swapped.blocks[0].instructions[0].operands[0].virtual_register,
                VirtualRegisterId(1)
            );
            assert_eq!(
                swapped.blocks[0].instructions[0].operands[1].virtual_register,
                VirtualRegisterId(0)
            );
            selected_instructions::verify_selected_function_invariants(&swapped).unwrap();

            // Positive 4: `SelectI64(Equal, x, x)` -> `CopyI64(x)` and dead compare removed.
            let mut same_arm = build_select_fn(SelectI64Condition::Equal, false, None, None);
            assert!(fold_select_flag_reuse(&mut same_arm, &env, &keys));
            assert_eq!(
                same_arm.blocks[0]
                    .instructions
                    .iter()
                    .map(|i| i.kind)
                    .collect::<Vec<_>>(),
                vec![SelectedInstructionKind::CopyI64],
                "{target:?}: SelectI64(Equal, x, x) must fold to CopyI64"
            );
            selected_instructions::verify_selected_function_invariants(&same_arm).unwrap();

            // Negative twin: `CompareI64Immediate(a, 5); SelectI64(U64GreaterThan, 1, 0)`
            // cannot swap immediate compare operands and must fail closed as `SelectI64`.
            let mut blocked_imm =
                build_select_fn(SelectI64Condition::U64GreaterThan, true, Some(1), Some(0));
            assert!(!fold_select_flag_reuse(&mut blocked_imm, &env, &keys));
            assert_eq!(
                blocked_imm.blocks[0].instructions.last().unwrap().kind,
                SelectedInstructionKind::SelectI64 {
                    condition: SelectI64Condition::U64GreaterThan
                },
                "{target:?}: SelectI64(U64GreaterThan, 1, 0) after CompareI64Immediate must fail closed"
            );
        }
    }
}
