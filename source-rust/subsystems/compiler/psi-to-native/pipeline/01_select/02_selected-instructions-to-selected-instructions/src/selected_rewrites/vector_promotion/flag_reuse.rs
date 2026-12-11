/*
  Flag reuse and duplicate-compare elimination for `if_convert`.

  Folds `MaterializeBoolean*` / boolean `SelectI64` + `CompareI64Zero` /
  `CompareI64Immediate(0|1)` + `SelectI64` / `ConditionalBranch*` sharing live
  NZCV flags, elides duplicate consecutive compares with identical live operands,
  and cleans up any instructions left dead by folding.
*/

use super::if_convert::{merge_provenance_data, origin_instruction};
use super::*;
use selected_instructions::{
    SelectI64Condition, SelectedCasePayloadTransport, SelectedStructuralTransport,
};

#[derive(Clone, Copy, PartialEq, Eq)]
enum LiveCompare {
    Pair(VirtualRegisterId, VirtualRegisterId),
    Immediate(VirtualRegisterId, IntegerValue),
    Zero(VirtualRegisterId),
}

impl LiveCompare {
    const fn uses_vreg(self, vreg: VirtualRegisterId) -> bool {
        match self {
            Self::Pair(lhs, rhs) => lhs.0 == vreg.0 || rhs.0 == vreg.0,
            Self::Immediate(lhs, _) | Self::Zero(lhs) => lhs.0 == vreg.0,
        }
    }
}

fn extract_live_compare(inst: &SelectedInstruction) -> Option<LiveCompare> {
    if !inst.provenance.obligations.is_empty()
        || inst.operands.iter().any(|op| {
            op.access != RegisterOperandAccess::Use
                || op.fixed_view.is_some()
                || op.tied_to.is_some()
        })
    {
        return None;
    }
    #[allow(clippy::wildcard_enum_match_arm)]
    // Only recognizes compare instructions for flag reuse; all other kinds return None.
    match inst.kind {
        SelectedInstructionKind::CompareI64 if inst.operands.len() == 2 => Some(LiveCompare::Pair(
            inst.operands[0].virtual_register,
            inst.operands[1].virtual_register,
        )),
        SelectedInstructionKind::CompareI64Immediate { immediate } if inst.operands.len() == 1 => {
            Some(LiveCompare::Immediate(
                inst.operands[0].virtual_register,
                immediate,
            ))
        }
        SelectedInstructionKind::CompareI64Zero if inst.operands.len() == 1 => {
            Some(LiveCompare::Zero(inst.operands[0].virtual_register))
        }
        _ => None,
    }
}

fn extract_bool_compare_operand(inst: &SelectedInstruction) -> Option<(VirtualRegisterId, bool)> {
    match extract_live_compare(inst)? {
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
    inst: &SelectedInstruction,
    nzcv_units: &[register_model::RegisterUnitId],
) -> bool {
    inst.implicit_defs.iter().any(|u| nzcv_units.contains(u))
        || inst.clobbers.iter().any(|u| nzcv_units.contains(u))
}

fn inst_reads_nzcv(
    inst: &SelectedInstruction,
    nzcv_units: &[register_model::RegisterUnitId],
) -> bool {
    inst.implicit_uses.iter().any(|u| nzcv_units.contains(u))
}

fn bump_vreg_use(uses: &mut Vec<usize>, vreg: VirtualRegisterId) {
    let idx = vreg.0 as usize;
    if idx >= uses.len() {
        uses.resize(idx + 1, 0);
    }
    uses[idx] += 1;
}

fn dec_vreg_use(uses: &mut [usize], vreg: VirtualRegisterId) {
    if let Some(c) = uses.get_mut(vreg.0 as usize) {
        *c = c.saturating_sub(1);
    }
}

fn bump_vreg_def(defs: &mut Vec<u8>, vreg: VirtualRegisterId) {
    let idx = vreg.0 as usize;
    if idx >= defs.len() {
        defs.resize(idx + 1, 0);
    }
    defs[idx] = defs[idx].saturating_add(1);
}

fn count_function_vreg_uses_and_multi_def(function: &SelectedFunction) -> (Vec<usize>, Vec<bool>) {
    let cap = function
        .virtual_registers
        .iter()
        .map(|r| r.id.0 as usize + 1)
        .max()
        .unwrap_or(0);
    let mut uses = vec![0usize; cap];
    let mut def_counts = vec![0u8; cap];
    for reg in &function.virtual_registers {
        if matches!(
            reg.origin,
            VirtualRegisterOrigin::EntryParameter { .. }
                | VirtualRegisterOrigin::StructuralParameter { .. }
                | VirtualRegisterOrigin::BlockParameter { .. }
        ) {
            bump_vreg_def(&mut def_counts, reg.id);
        }
    }
    let count_succ = |uses: &mut Vec<usize>, succ: &selected_instructions::SelectedSuccessor| {
        for b in &succ.bindings {
            if let SelectedValueTransport::Registers { argument, .. } = b.transport {
                bump_vreg_use(uses, argument);
            }
        }
        for sb in &succ.structural_bindings {
            match sb.transport {
                SelectedStructuralTransport::WholeValue { argument, .. } => {
                    bump_vreg_use(uses, argument);
                }
                SelectedStructuralTransport::ScalarReference {
                    base: selected_instructions::SelectedAddressBase::Register(argument),
                    ..
                }
                | SelectedStructuralTransport::Address {
                    base: selected_instructions::SelectedAddressBase::Register(argument),
                    ..
                } => {
                    bump_vreg_use(uses, argument);
                }
                SelectedStructuralTransport::ScalarReference {
                    base: selected_instructions::SelectedAddressBase::Local(_),
                    ..
                }
                | SelectedStructuralTransport::Address {
                    base: selected_instructions::SelectedAddressBase::Local(_),
                    ..
                }
                | SelectedStructuralTransport::Unused => {}
            }
        }
        if let Some(case) = &succ.structural_case {
            if let selected_instructions::SelectedCaseDispatchSource::Borrowed { pointer, .. } =
                case.source
            {
                bump_vreg_use(uses, pointer);
            }
            for p in &case.payloads {
                if let SelectedCasePayloadTransport::Registers { argument, .. } = p.transport {
                    bump_vreg_use(uses, argument);
                }
            }
        }
    };
    for block in function.blocks.iter() {
        for inst in &block.instructions {
            for op in &inst.operands {
                if !matches!(op.access, RegisterOperandAccess::Def) {
                    bump_vreg_use(&mut uses, op.virtual_register);
                }
                if matches!(
                    op.access,
                    RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                ) {
                    bump_vreg_def(&mut def_counts, op.virtual_register);
                }
            }
        }
        for op in &terminator_instruction(&block.terminator).operands {
            if !matches!(op.access, RegisterOperandAccess::Def) {
                bump_vreg_use(&mut uses, op.virtual_register);
            }
            if matches!(
                op.access,
                RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
            ) {
                bump_vreg_def(&mut def_counts, op.virtual_register);
            }
        }
        for succ in terminator_successors(&block.terminator) {
            count_succ(&mut uses, succ);
        }
    }
    let is_multi_def = def_counts.into_iter().map(|c| c > 1).collect();
    (uses, is_multi_def)
}

fn inst_has_other_live_origin(
    origin_pairs: &[(SelectedInstructionId, VirtualRegisterId)],
    inst_id: SelectedInstructionId,
    def_vreg: VirtualRegisterId,
    use_counts: &[usize],
) -> bool {
    let start = origin_pairs.partition_point(|&(id, _)| id < inst_id);
    origin_pairs[start..]
        .iter()
        .take_while(|&&(id, _)| id == inst_id)
        .any(|&(_, r)| r != def_vreg && use_counts.get(r.0 as usize).copied().unwrap_or(0) > 0)
}

use selected_instructions::scratch::{StampMap, StampSet};

#[derive(Clone, Copy)]
struct SavedBoolCompare {
    cmp_idx: usize,
    cmp: LiveCompare,
    cond: SelectI64Condition,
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

fn swap_compare_pair_operands(inst: &mut SelectedInstruction) {
    debug_assert_eq!(inst.kind, SelectedInstructionKind::CompareI64);
    debug_assert_eq!(inst.operands.len(), 2);
    let lhs = inst.operands[0].virtual_register;
    let rhs = inst.operands[1].virtual_register;
    inst.operands[0].virtual_register = rhs;
    inst.operands[1].virtual_register = lhs;
}

fn can_swap_live_compare_for_branch(
    instructions: &[SelectedInstruction],
    cmp_idx: usize,
    fold_idx: usize,
    cond_vreg: VirtualRegisterId,
    use_counts: &[usize],
    is_multi_def: &[bool],
    nzcv_units: &[register_model::RegisterUnitId],
) -> bool {
    if use_counts.get(cond_vreg.0 as usize).copied().unwrap_or(0) != 1
        || is_multi_def
            .get(cond_vreg.0 as usize)
            .copied()
            .unwrap_or(false)
    {
        return false;
    }
    (cmp_idx + 1..fold_idx).all(|k| {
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
pub(super) fn fold_select_flag_reuse(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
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

    // Zero-allocation fast path: skip all setup when no multi-instruction block
    // contains a scalar compare eligible for flag reuse or duplicate elision.
    let has_candidate_compare = function.blocks.iter().any(|block| {
        block.instructions.len() >= 2
            && block.instructions.iter().any(|inst| {
                matches!(
                    inst.kind,
                    SelectedInstructionKind::CompareI64
                        | SelectedInstructionKind::CompareI64Zero
                        | SelectedInstructionKind::CompareI64Immediate { .. }
                )
            })
    });
    if !has_candidate_compare {
        return false;
    }

    let mut mem_access_insts = StampSet::new();
    for access in &function.memory_accesses {
        mem_access_insts.insert(access.instruction.0);
    }
    let has_mem_accesses = !function.memory_accesses.is_empty();
    let mut origin_pairs: Vec<(SelectedInstructionId, VirtualRegisterId)> = Vec::new();
    for r in &function.virtual_registers {
        if let Some(inst_id) = origin_instruction(r.origin) {
            origin_pairs.push((inst_id, r.id));
        }
    }
    if !origin_pairs.is_sorted() {
        origin_pairs.sort_unstable();
    }
    let (mut use_counts, is_multi_def) = count_function_vreg_uses_and_multi_def(function);
    let mut changed = false;

    // Reusable per-block O(1) scratch maps/buffers hoisted out of the block loop.
    let mut const_01: StampMap<u8> = StampMap::new();
    let mut bool_producers: StampMap<SelectI64Condition> = StampMap::new();
    let mut saved_bool_compares: StampMap<SavedBoolCompare> = StampMap::new();
    let mut saved_bool_keys: Vec<VirtualRegisterId> = Vec::new();
    let mut delete: Vec<bool> = Vec::new();
    let mut consumer_rewrites: Vec<(usize, SelectedInstructionKind)> = Vec::new();

    for block in function.blocks.iter_mut() {
        let len = block.instructions.len();
        if len < 2 {
            continue;
        }
        let term_reads_nzcv =
            inst_reads_nzcv(terminator_instruction(&block.terminator), nzcv_units);
        const_01.clear();
        bool_producers.clear();
        saved_bool_compares.clear();
        saved_bool_keys.clear();
        let mut live_cmp: Option<(usize, LiveCompare)> = None;
        let mut live_negated_bool: Option<SavedBoolCompare> = None;
        delete.clear();
        delete.resize(len, false);
        let mut block_changed = false;

        for i in 0..len {
            if delete[i] {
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
                        let cmp_ok = !delete[saved.cmp_idx]
                            && extract_live_compare(&block.instructions[saved.cmp_idx])
                                == Some(saved.cmp);
                        let uses = use_counts.get(cond_vreg.0 as usize).copied().unwrap_or(0);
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
                let mut term_new_cond: Option<SelectI64Condition> = None;
                let mut swap_cmp_for_term: Option<usize> = None;
                if !hit_flag_write && term_reads_nzcv {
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
                        .filter(|&cmp_idx| !delete[cmp_idx]);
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
                                    &use_counts,
                                    &is_multi_def,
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
                if can_fold && (!consumer_rewrites.is_empty() || term_new_cond.is_some()) {
                    for &(j, new_kind) in &consumer_rewrites {
                        block.instructions[j].kind = new_kind;
                    }
                    if let Some(saved) = resink_cmp {
                        // Replace `CompareI64Zero(b)` in place with the earlier compare.
                        let src_cmp = block.instructions[saved.cmp_idx].clone();
                        let dst_inst = &mut block.instructions[i];
                        dst_inst.kind = src_cmp.kind;
                        dst_inst.constraint = src_cmp.constraint;
                        dst_inst.operands = src_cmp.operands;
                        dst_inst.implicit_uses = src_cmp.implicit_uses;
                        dst_inst.implicit_defs = src_cmp.implicit_defs;
                        dst_inst.clobbers = src_cmp.clobbers;
                        if swap_cmp_for_term == Some(i) {
                            swap_compare_pair_operands(dst_inst);
                        }
                        dec_vreg_use(&mut use_counts, cond_vreg);
                        for op in &dst_inst.operands {
                            bump_vreg_use(&mut use_counts, op.virtual_register);
                        }
                        bool_producers.clear();
                        live_negated_bool = None;
                        live_cmp = extract_live_compare(dst_inst).map(|c| (i, c));
                    } else {
                        if let Some(cmp_idx) = swap_cmp_for_term {
                            swap_compare_pair_operands(&mut block.instructions[cmp_idx]);
                            live_cmp = extract_live_compare(&block.instructions[cmp_idx])
                                .map(|c| (cmp_idx, c));
                        }
                        let folded_prov = std::mem::take(&mut block.instructions[i].provenance);
                        if term_new_cond.is_some() && consumer_rewrites.is_empty() {
                            if let Some((cmp_idx, _)) = live_cmp
                                && !delete[cmp_idx]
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
                        delete[i] = true;
                        dec_vreg_use(&mut use_counts, cond_vreg);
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
                && let Some(cur_cmp) = extract_live_compare(&block.instructions[i])
                && let Some((prev_idx, prev_cmp)) = live_cmp
                && prev_cmp == cur_cmp
            {
                let dup_prov = std::mem::take(&mut block.instructions[i].provenance);
                merge_provenance_data(&mut block.instructions[prev_idx].provenance, dup_prov);
                delete[i] = true;
                for op in &block.instructions[i].operands {
                    dec_vreg_use(&mut use_counts, op.virtual_register);
                }
                block_changed = true;
                continue;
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
                .all(|op| op.fixed_view.is_none() && op.tied_to.is_none());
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
                #[allow(clippy::wildcard_enum_match_arm)]
                // Only tracks boolean/constant producers; unrelated instructions are already invalidated above.
                match inst.kind {
                    SelectedInstructionKind::MaterializeI64 { value }
                        if inst.operands.len() == 1
                            && inst.operands[0].access == RegisterOperandAccess::Def =>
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
                    }
                    kind if inst.operands.len() == 1
                        && inst.operands[0].access == RegisterOperandAccess::Def
                        && inst_reads_nzcv(inst, nzcv_units) =>
                    {
                        if let Some(cond) = SelectI64Condition::from_materialize_boolean(kind) {
                            let dst = inst.operands[0].virtual_register;
                            bool_producers.insert(dst.0, cond);
                            if kind == SelectedInstructionKind::MaterializeBooleanEqual
                                && let Some(neg_saved) = live_negated_bool
                            {
                                record_saved(
                                    dst,
                                    neg_saved,
                                    &mut saved_bool_compares,
                                    &mut saved_bool_keys,
                                );
                            } else if let Some((cmp_idx, cmp)) = live_cmp {
                                record_saved(
                                    dst,
                                    SavedBoolCompare { cmp_idx, cmp, cond },
                                    &mut saved_bool_compares,
                                    &mut saved_bool_keys,
                                );
                            }
                        }
                    }
                    SelectedInstructionKind::SelectI64 { condition }
                        if inst.operands.len() == 3
                            && inst.operands[0].access == RegisterOperandAccess::Use
                            && inst.operands[1].access == RegisterOperandAccess::Use
                            && inst.operands[2].access == RegisterOperandAccess::Def
                            && inst_reads_nzcv(inst, nzcv_units) =>
                    {
                        let t = const_01.get(inst.operands[0].virtual_register.0).copied();
                        let f = const_01.get(inst.operands[1].virtual_register.0).copied();
                        let dst = inst.operands[2].virtual_register;
                        match (t, f) {
                            (Some(1), Some(0)) => {
                                bool_producers.insert(dst.0, condition);
                                if let Some((cmp_idx, cmp)) = live_cmp {
                                    record_saved(
                                        dst,
                                        SavedBoolCompare {
                                            cmp_idx,
                                            cmp,
                                            cond: condition,
                                        },
                                        &mut saved_bool_compares,
                                        &mut saved_bool_keys,
                                    );
                                }
                            }
                            (Some(0), Some(1)) => {
                                let inv = condition.invert();
                                bool_producers.insert(dst.0, inv);
                                if let Some((cmp_idx, cmp)) = live_cmp {
                                    record_saved(
                                        dst,
                                        SavedBoolCompare {
                                            cmp_idx,
                                            cmp,
                                            cond: inv,
                                        },
                                        &mut saved_bool_compares,
                                        &mut saved_bool_keys,
                                    );
                                }
                            }
                            _ => {}
                        }
                    }
                    SelectedInstructionKind::CopyI64 | SelectedInstructionKind::ZeroExtendU8
                        if inst.operands.len() == 2
                            && inst.operands[0].access == RegisterOperandAccess::Use
                            && inst.operands[1].access == RegisterOperandAccess::Def =>
                    {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        if let Some(&cond) = bool_producers.get(src.0) {
                            bool_producers.insert(dst.0, cond);
                        }
                        if let Some(&saved) = saved_bool_compares.get(src.0) {
                            record_saved(
                                dst,
                                saved,
                                &mut saved_bool_compares,
                                &mut saved_bool_keys,
                            );
                        }
                        if let Some(&c) = const_01.get(src.0) {
                            const_01.insert(dst.0, c);
                        }
                    }
                    _ => {}
                }
            }
        }

        if block_changed {
            // Remove now-dead `MaterializeBoolean*`, boolean `SelectI64`, `CopyI64`,
            // `ZeroExtendU8`, and `MaterializeI64` instructions left unused after folding.
            for i in (0..len).rev() {
                if delete[i] {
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
                    || !inst.implicit_defs.is_empty()
                    || !inst.clobbers.is_empty()
                    || !inst.provenance.obligations.is_empty()
                    || inst
                        .operands
                        .iter()
                        .any(|op| op.fixed_view.is_some() || op.tied_to.is_some())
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
                    || inst_has_other_live_origin(
                        &origin_pairs,
                        inst.id,
                        def_op.virtual_register,
                        &use_counts,
                    )
                    || is_multi_def
                        .get(def_op.virtual_register.0 as usize)
                        .copied()
                        .unwrap_or(false)
                    || use_counts
                        .get(def_op.virtual_register.0 as usize)
                        .copied()
                        .unwrap_or(0)
                        != 0
                {
                    continue;
                }
                let later_host = (i + 1..len).find(|&k| !delete[k]);
                let earlier_host = if later_host.is_none() {
                    (0..i).rev().find(|&k| {
                        !delete[k]
                            && block.instructions[k].kind.call_target().is_none()
                            && !matches!(
                                block.instructions[k].kind,
                                SelectedInstructionKind::NormalizedForeignCall { .. }
                            )
                    })
                } else {
                    None
                };
                let body_host = later_host.or(earlier_host);
                if body_host.is_none() {
                    let can_transfer_to_term = !matches!(
                        block.terminator,
                        SelectedTerminator::OperationInvokeNoNormal { .. }
                            | SelectedTerminator::OperationTrap { .. }
                    ) && !selected_instructions::terminator_successors(&block.terminator)
                        .iter()
                        .any(|s| {
                            matches!(
                                s.role,
                                selected_instructions::SelectedSuccessorRole::OperationContinuation { .. }
                            )
                        });
                    if (!can_transfer_to_term && !inst.provenance.work.is_empty())
                        || !inst.provenance.edges.is_empty()
                    {
                        continue;
                    }
                }
                for op in &inst.operands {
                    if op.access == RegisterOperandAccess::Use {
                        dec_vreg_use(&mut use_counts, op.virtual_register);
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
                delete[i] = true;
            }

            // Also delete any scalar compares left flag-dead after dead MaterializeBoolean*
            // removal (e.g., when a compare was sunk past flag-clobbering ALU ops).
            let mut flags_live =
                inst_reads_nzcv(terminator_instruction(&block.terminator), nzcv_units);
            for i in (0..len).rev() {
                if delete[i] {
                    continue;
                }
                let inst = &block.instructions[i];
                if extract_live_compare(inst).is_some()
                    && !flags_live
                    && (!has_mem_accesses || !mem_access_insts.contains(inst.id.0))
                {
                    let later_host = (i + 1..len).find(|&k| !delete[k]);
                    let can_transfer = if later_host.is_some() {
                        true
                    } else {
                        let can_transfer_to_term = !matches!(
                            block.terminator,
                            SelectedTerminator::OperationInvokeNoNormal { .. }
                                | SelectedTerminator::OperationTrap { .. }
                        ) && !selected_instructions::terminator_successors(&block.terminator)
                            .iter()
                            .any(|s| {
                                matches!(
                                    s.role,
                                    selected_instructions::SelectedSuccessorRole::OperationContinuation { .. }
                                )
                            });
                        (can_transfer_to_term || inst.provenance.work.is_empty())
                            && inst.provenance.edges.is_empty()
                    };
                    if can_transfer {
                        for op in &inst.operands {
                            dec_vreg_use(&mut use_counts, op.virtual_register);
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
                        delete[i] = true;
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
                let keep = !delete[idx];
                idx += 1;
                keep
            });
            changed = true;
        }
    }

    changed
}
