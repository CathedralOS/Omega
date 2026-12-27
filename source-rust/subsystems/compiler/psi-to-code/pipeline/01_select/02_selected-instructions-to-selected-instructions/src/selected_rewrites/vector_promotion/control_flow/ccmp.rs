// AArch64 conditional-compare (`ccmp`) chain folding for `vector_promotion`:
// collapses single-block boolean compare-select chains (`cmp; cset; cmp; csel #1/#0`)
// into `cmp; ccmp...; cset` whenever NZCV flags are dead past the select.

use crate::selected_rewrites::successors::terminator_successors;
use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::{RegisterInstructionConstraint, RegisterOperandAccess, RegisterUnitId};
use selected_instructions::compaction::{
    EdgeRegister, OriginInstructionIndex, successor_registers,
};
use selected_instructions::{
    LocalStorageSlotId, SelectI64Condition, SelectedBlock, SelectedConstraintKeys,
    SelectedFunction, SelectedInstruction, SelectedInstructionId, SelectedInstructionKind,
    SelectedInstructionProvenance, SelectedTerminator, VirtualRegisterId, VirtualRegisterOrigin,
    terminator_instruction,
};
use semantic_vocabulary::IntegerValue;

use super::cleanup::{
    collect_protected_foreign_ops, collect_protected_foreign_return_transport_inst_ids,
    is_protected_foreign_instruction, make_operands,
    merge_provenance_into as merge_provenance_data,
};
use super::strength_reduce::{
    compute_flags_live_on_entry, flags_dead_into_successors, spill_register_of_memory_access,
};

#[derive(Clone, Copy, PartialEq, Eq)]
enum BoolCombineOp {
    Or,
    And,
}

#[derive(Clone, Copy)]
struct ChainMeta {
    head_cond: SelectI64Condition, // condition tested by the chain's leading plain compare
    out_cond: SelectI64Condition,  // condition materialized by the chain's trailing `cset`
    uniform_op: Option<BoolCombineOp>, // `Some(op)` while every `ccmp` step uses the same associative combine op
    chain_len: usize, // number of compares (1 plain + `chain_len - 1` `ccmp` steps)
}

#[derive(Clone, Copy)]
struct ActiveBoolChain {
    mat_idx: usize,   // index of the `MaterializeBoolean*` producing the boolean vreg
    first_idx: usize, // index of the chain's leading plain compare
    last_idx: usize,  // index of the chain's final compare or `ccmp`
    meta: ChainMeta,
}

#[derive(Clone, Copy)]
enum CcmpForm {
    Imm(u8),
    Reg { swap: bool },
}

const fn materialize_boolean_kind(cond: SelectI64Condition) -> Option<SelectedInstructionKind> {
    match cond {
        SelectI64Condition::Equal => Some(SelectedInstructionKind::MaterializeBooleanEqual),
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
        SelectI64Condition::NotEqual
        | SelectI64Condition::U64GreaterOrEqual
        | SelectI64Condition::I64GreaterOrEqual
        | SelectI64Condition::U64GreaterThan
        | SelectI64Condition::I64GreaterThan => None,
    }
}

fn inst_reads_nzcv(inst: &SelectedInstruction, nzcv_units: &[RegisterUnitId]) -> bool {
    inst.implicit_uses
        .iter()
        .any(|unit| nzcv_units.contains(unit))
}

fn inst_writes_nzcv(inst: &SelectedInstruction, nzcv_units: &[RegisterUnitId]) -> bool {
    inst.implicit_defs
        .iter()
        .any(|unit| nzcv_units.contains(unit))
        || inst.clobbers.iter().any(|unit| nzcv_units.contains(unit))
}

const fn is_plain_compare(kind: SelectedInstructionKind) -> bool {
    matches!(
        kind,
        SelectedInstructionKind::CompareI64
            | SelectedInstructionKind::CompareI64Zero
            | SelectedInstructionKind::CompareI64Immediate { .. }
    )
}

const fn is_ccmp(kind: SelectedInstructionKind) -> bool {
    matches!(
        kind,
        SelectedInstructionKind::ConditionalCompareI64 { .. }
            | SelectedInstructionKind::ConditionalCompareI64Immediate { .. }
    )
}

use selected_instructions::scratch::{StampMap, StampSet};

fn is_simple_inst(
    inst: &SelectedInstruction,
    has_mem_accesses: bool,
    mem_access_insts: &StampSet,
) -> bool {
    (!has_mem_accesses || !mem_access_insts.contains(inst.id.0))
        && !inst.provenance.has_any_obligations()
        && inst.operands.iter().all(|operand| {
            operand.fixed_view.is_none() && operand.tied_to.is_none() && !operand.early_clobber
        })
}

fn is_work_motion_barrier(inst: &SelectedInstruction) -> bool {
    inst.provenance.has_any_obligations()
        || inst.kind.is_call_or_barrier()
        || inst.kind.effect().may_trap
}

fn row_effects_fit(row: &RegisterInstructionConstraint, existing: &SelectedInstruction) -> bool {
    row.implicit_defs == existing.implicit_defs
        && row
            .clobbers
            .iter()
            .all(|unit| existing.clobbers.contains(unit))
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
    ) && !terminator_successors(terminator).iter().any(|successor| {
        matches!(
            successor.role,
            selected_instructions::SelectedSuccessorRole::OperationContinuation { .. }
        )
    }) && !is_work_motion_barrier(terminator_instruction(terminator))
}

fn ccmp_form_for(
    inst: &SelectedInstruction,
    cond: SelectI64Condition,
    allow_swap: bool,
) -> Option<(CcmpForm, SelectI64Condition)> {
    #[allow(clippy::wildcard_enum_match_arm)]
    // Targeted scalar-compare to ccmp recognizer; non-compare kinds return None.
    match inst.kind {
        SelectedInstructionKind::CompareI64Zero
            if inst.operands.len() == 1
                && inst.operands[0].access == RegisterOperandAccess::Use =>
        {
            Some((CcmpForm::Imm(0), cond))
        }
        SelectedInstructionKind::CompareI64Immediate { immediate }
            if inst.operands.len() == 1
                && inst.operands[0].access == RegisterOperandAccess::Use =>
        {
            let imm5 = match immediate {
                IntegerValue::Unsigned(value) if value <= 31 => Some(value as u8),
                IntegerValue::Signed(value) if (0..=31).contains(&value) => Some(value as u8),
                IntegerValue::Unsigned(_) | IntegerValue::Signed(_) => None,
            }?;
            Some((CcmpForm::Imm(imm5), cond))
        }
        SelectedInstructionKind::CompareI64
            if inst.operands.len() == 2
                && inst.operands[0].access == RegisterOperandAccess::Use
                && inst.operands[1].access == RegisterOperandAccess::Use =>
        {
            if materialize_boolean_kind(cond).is_some() {
                Some((CcmpForm::Reg { swap: false }, cond))
            } else if allow_swap && materialize_boolean_kind(cond.swap_operands()).is_some() {
                Some((CcmpForm::Reg { swap: true }, cond.swap_operands()))
            } else {
                Some((CcmpForm::Reg { swap: false }, cond))
            }
        }
        _ => None,
    }
}

fn rewrite_compare_to_ccmp(
    inst: &mut SelectedInstruction,
    form: CcmpForm,
    ccmp_cond: SelectI64Condition,
    nzcv: u8,
    ccmp_reg_row: &RegisterInstructionConstraint,
    ccmp_imm_row: &RegisterInstructionConstraint,
) {
    match form {
        CcmpForm::Imm(imm5) => {
            let lhs = inst.operands[0].virtual_register;
            inst.kind = SelectedInstructionKind::ConditionalCompareI64Immediate {
                immediate: imm5,
                condition: ccmp_cond,
                nzcv,
            };
            inst.constraint = ccmp_imm_row.key;
            inst.operands = make_operands(ccmp_imm_row, &[lhs]).into();
            inst.implicit_uses = (ccmp_imm_row.implicit_uses.as_slice()).into();
            inst.implicit_defs = (ccmp_imm_row.implicit_defs.as_slice()).into();
            inst.clobbers = (ccmp_imm_row.clobbers.as_slice()).into();
        }
        CcmpForm::Reg { swap } => {
            let lhs = inst.operands[0].virtual_register;
            let rhs = inst.operands[1].virtual_register;
            let ops = if swap { [rhs, lhs] } else { [lhs, rhs] };
            inst.kind = SelectedInstructionKind::ConditionalCompareI64 {
                condition: ccmp_cond,
                nzcv,
            };
            inst.constraint = ccmp_reg_row.key;
            inst.operands = make_operands(ccmp_reg_row, &ops).into();
            inst.implicit_uses = (ccmp_reg_row.implicit_uses.as_slice()).into();
            inst.implicit_defs = (ccmp_reg_row.implicit_defs.as_slice()).into();
            inst.clobbers = (ccmp_reg_row.clobbers.as_slice()).into();
        }
    }
}

fn rewrite_select_to_materialize_boolean(
    inst: &mut SelectedInstruction,
    mat_kind: SelectedInstructionKind,
    destination: VirtualRegisterId,
    mat_row: &RegisterInstructionConstraint,
) {
    inst.kind = mat_kind;
    inst.constraint = mat_row.key;
    inst.operands = make_operands(mat_row, &[destination]).into();
    inst.implicit_uses = (mat_row.implicit_uses.as_slice()).into();
    inst.implicit_defs = (mat_row.implicit_defs.as_slice()).into();
    inst.clobbers = (mat_row.clobbers.as_slice()).into();
}

fn nzcv_live_after(
    block: &SelectedBlock,
    after_idx: usize,
    nzcv_units: &[RegisterUnitId],
    flags_live_on_entry: &[bool],
) -> bool {
    for inst in &block.instructions[after_idx + 1..] {
        if inst_reads_nzcv(inst, nzcv_units) {
            return true;
        }
        if inst_writes_nzcv(inst, nzcv_units) {
            return false;
        }
    }
    let term = terminator_instruction(&block.terminator);
    if inst_reads_nzcv(term, nzcv_units) {
        return true;
    }
    if inst_writes_nzcv(term, nzcv_units) {
        return false;
    }
    !flags_dead_into_successors(&block.terminator, flags_live_on_entry)
}

const fn combine_uniform_op(
    chain_len: usize,
    prev: Option<BoolCombineOp>,
    combine_operation: BoolCombineOp,
) -> Option<BoolCombineOp> {
    if chain_len == 1 {
        Some(combine_operation)
    } else if let Some(prev_op) = prev {
        match (prev_op, combine_operation) {
            (BoolCombineOp::Or, BoolCombineOp::Or) | (BoolCombineOp::And, BoolCombineOp::And) => {
                Some(combine_operation)
            }
            (BoolCombineOp::Or, BoolCombineOp::And) | (BoolCombineOp::And, BoolCombineOp::Or) => {
                None
            }
        }
    } else {
        None
    }
}

fn count_vreg_uses_and_multi_def(function: &SelectedFunction) -> (Vec<usize>, Vec<bool>) {
    let max_id = function
        .virtual_registers
        .iter()
        .map(|register| register.id.0 as usize)
        .max()
        .unwrap_or(0);
    let mut uses = vec![0usize; max_id + 1];
    let mut def_counts = vec![0u8; max_id + 1];
    let mut block_entry_param_seen = StampSet::new();
    let bump_def = |defs: &mut Vec<u8>, register: VirtualRegisterId| {
        let register_index = register.0 as usize;
        if register_index >= defs.len() {
            defs.resize(register_index + 1, 0);
        }
        defs[register_index] = defs[register_index].saturating_add(1);
    };
    let mut bump_use = |register: VirtualRegisterId| {
        let register_index = register.0 as usize;
        if register_index >= uses.len() {
            uses.resize(register_index + 1, 0);
        }
        uses[register_index] += 1;
    };
    for reg in &function.virtual_registers {
        if reg.origin.is_entry_defined()
            || reg.entry_fixed_view.is_some()
            || (matches!(reg.origin, VirtualRegisterOrigin::BlockParameter { .. })
                && block_entry_param_seen.insert(reg.id.0))
        {
            bump_def(&mut def_counts, reg.id);
        }
        if let VirtualRegisterOrigin::SpillAddress { register, .. } = reg.origin {
            bump_use(register);
        }
    }
    for slot in &function.local_storage_slots {
        if let LocalStorageSlotId::Spill { register } = slot.id {
            bump_use(register);
        }
    }
    for access in &function.memory_accesses {
        if let Some(register) = spill_register_of_memory_access(access.role) {
            bump_use(register);
        }
    }
    for block in &function.blocks {
        for inst in &block.instructions {
            for operand in &inst.operands {
                if !matches!(operand.access, RegisterOperandAccess::Def) {
                    bump_use(operand.virtual_register);
                }
                if matches!(
                    operand.access,
                    RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                ) {
                    bump_def(&mut def_counts, operand.virtual_register);
                }
            }
        }
        for operand in &terminator_instruction(&block.terminator).operands {
            if !matches!(operand.access, RegisterOperandAccess::Def) {
                bump_use(operand.virtual_register);
            }
            if matches!(
                operand.access,
                RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
            ) {
                bump_def(&mut def_counts, operand.virtual_register);
            }
        }
        for succ in terminator_successors(&block.terminator) {
            successor_registers(succ, |role, reg| match role {
                EdgeRegister::Argument | EdgeRegister::Structural | EdgeRegister::Case => {
                    bump_use(reg);
                }
                EdgeRegister::Parameter | EdgeRegister::CaseParameter => {
                    if block_entry_param_seen.insert(reg.0) {
                        bump_def(&mut def_counts, reg);
                    }
                }
            });
        }
    }
    let is_multi_def = def_counts.into_iter().map(|count| count > 1).collect();
    (uses, is_multi_def)
}

// Fail closed on out-of-range vreg IDs so newly synthesized or unindexed vregs
// are never treated as single-def or dead.
#[inline]
fn is_multi_def_vreg(is_multi_def: &[bool], vreg: VirtualRegisterId) -> bool {
    is_multi_def.get(vreg.0 as usize) != Some(&false)
}

#[derive(Clone, Copy, Default)]
struct FlagTrack {
    first_index: usize,
    last_index: usize,
    chain_len: usize,
    live_plain_compare: Option<usize>, // `Some(idx)` only when NZCV came directly from a single plain compare, not a `ccmp`
}

#[derive(Default)]
struct CcmpBlockScratch {
    const_01: StampMap<u8>,
    bool_chains: StampMap<ActiveBoolChain>,
    chain_metas: StampMap<ChainMeta>,
    delete: Vec<bool>,
}

fn vreg_use_count(uses: &[usize], vreg: VirtualRegisterId) -> usize {
    uses.get(vreg.0 as usize).copied().unwrap_or(usize::MAX)
}

fn dec_vreg_use(uses: &mut [usize], register: VirtualRegisterId) {
    if let Some(slot) = uses.get_mut(register.0 as usize) {
        *slot = slot.saturating_sub(1);
    }
}

/// Folds single-block AArch64 boolean compare-select chains into `cmp` + `ccmp`
/// chains followed by a single `MaterializeBoolean*`.
pub(super) fn fold_select_chains_to_ccmp(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
) -> bool {
    let (Some(ccmp_reg_key), Some(ccmp_imm_key), Some(_select_key)) = (
        keys.conditional_compare_i64,
        keys.conditional_compare_i64_immediate,
        keys.select_i64,
    ) else {
        return false;
    };
    let (Some(ccmp_reg_row), Some(ccmp_imm_row), Some(mat_row)) = (
        environment.constraint(ccmp_reg_key),
        environment.constraint(ccmp_imm_key),
        environment.constraint(keys.materialize_boolean),
    ) else {
        return false;
    };
    let nzcv_units = &ccmp_imm_row.implicit_uses;
    if nzcv_units.is_empty()
        || mat_row.operands.len() != 1
        || ccmp_reg_row.operands.len() != 2
        || ccmp_imm_row.operands.len() != 1
    {
        return false;
    }

    // Zero-allocation fast path: skip all setup when no eligible block has a SelectI64.
    let has_candidate_select = function.blocks.iter().any(|block| {
        block.instructions.len() >= 4
            && block
                .instructions
                .iter()
                .any(|inst| matches!(inst.kind, SelectedInstructionKind::SelectI64 { .. }))
    });
    if !has_candidate_select {
        return false;
    }

    let mut mem_access_insts = StampSet::new();
    for access in &function.memory_accesses {
        mem_access_insts.insert(access.instruction.0);
    }
    let has_mem_accesses = !function.memory_accesses.is_empty();

    let origin_index = OriginInstructionIndex::from_function(function);

    let protected_foreign_ops = if function.normalized_foreign_calls.is_empty() {
        Vec::new()
    } else {
        collect_protected_foreign_ops(function)
    };
    let protected_foreign_return_insts = if function.normalized_foreign_calls.is_empty() {
        Vec::new()
    } else {
        collect_protected_foreign_return_transport_inst_ids(function)
    };

    let (has_settlements, settled_blocks) = super::cleanup::collect_settled_blocks(function);
    let (mut use_counts, is_multi_def) = count_vreg_uses_and_multi_def(function);
    let flags_live_on_entry = compute_flags_live_on_entry(&function.blocks, nzcv_units);
    let mut rehomed_to_op0: Vec<(SelectedInstructionId, VirtualRegisterId)> = Vec::new();
    let mut scratch = CcmpBlockScratch::default();
    let mut any_changed = false;

    for block in &mut function.blocks {
        if block.instructions.len() < 4 || (has_settlements && settled_blocks.contains(block.id.0))
        {
            continue;
        }
        scratch.chain_metas.clear();
        let mut block_changed = false;

        loop {
            let folded = fold_one_select_in_block(
                block,
                nzcv_units,
                &flags_live_on_entry,
                ccmp_reg_row,
                ccmp_imm_row,
                mat_row,
                has_mem_accesses,
                &mem_access_insts,
                &origin_index,
                &is_multi_def,
                &mut use_counts,
                &mut scratch,
                &mut rehomed_to_op0,
            );
            if !folded {
                break;
            }
            block_changed = true;
            any_changed = true;
        }

        if block_changed {
            cleanup_dead_materialize_i64(
                block,
                has_mem_accesses,
                &mem_access_insts,
                &origin_index,
                &is_multi_def,
                &use_counts,
                &protected_foreign_ops,
                &protected_foreign_return_insts,
                &mut scratch.delete,
            );
        }
    }

    if !rehomed_to_op0.is_empty() {
        if !rehomed_to_op0.is_sorted() {
            rehomed_to_op0.sort_unstable();
        }
        rehomed_to_op0.dedup();
        for reg in &mut function.virtual_registers {
            let reg_id = reg.id;
            if let VirtualRegisterOrigin::InstructionScratch {
                instruction,
                operand,
            } = &mut reg.origin
                && rehomed_to_op0
                    .binary_search(&(*instruction, reg_id))
                    .is_ok()
            {
                *operand = 0;
            }
        }
    }

    any_changed
}

fn fold_one_select_in_block(
    block: &mut SelectedBlock,
    nzcv_units: &[RegisterUnitId],
    flags_live_on_entry: &[bool],
    ccmp_reg_row: &RegisterInstructionConstraint,
    ccmp_imm_row: &RegisterInstructionConstraint,
    mat_row: &RegisterInstructionConstraint,
    has_mem_accesses: bool,
    mem_access_insts: &StampSet,
    origin_index: &OriginInstructionIndex,
    is_multi_def: &[bool],
    use_counts: &mut [usize],
    scratch: &mut CcmpBlockScratch,
    rehomed_to_op0: &mut Vec<(SelectedInstructionId, VirtualRegisterId)>,
) -> bool {
    scratch.const_01.clear();
    scratch.bool_chains.clear();
    let const_01 = &mut scratch.const_01;
    let bool_chains = &mut scratch.bool_chains;
    let chain_metas = &mut scratch.chain_metas;
    let mut flag_track = FlagTrack::default();

    for inst_index in 0..block.instructions.len() {
        let inst = &block.instructions[inst_index];

        if let SelectedInstructionKind::SelectI64 {
            condition: sel_cond,
        } = inst.kind
            && inst.operands.len() == 3
            && inst.operands[0].access == RegisterOperandAccess::Use
            && inst.operands[1].access == RegisterOperandAccess::Use
            && inst.operands[2].access == RegisterOperandAccess::Def
            && inst_reads_nzcv(inst, nzcv_units)
            && !inst_writes_nzcv(inst, nzcv_units)
            && mat_row.implicit_uses == inst.implicit_uses
            && row_effects_fit(mat_row, inst)
            && is_simple_inst(inst, has_mem_accesses, mem_access_insts)
            && let Some(cmp2_idx) = flag_track.live_plain_compare
            && !nzcv_live_after(block, inst_index, nzcv_units, flags_live_on_entry)
        {
            let t_vreg = inst.operands[0].virtual_register;
            let f_vreg = inst.operands[1].virtual_register;
            let dst_vreg = inst.operands[2].virtual_register;

            let candidate = match (
                const_01.get(t_vreg.0).copied(),
                const_01.get(f_vreg.0).copied(),
            ) {
                (Some(1), None) => Some((BoolCombineOp::Or, sel_cond, f_vreg, t_vreg)),
                (None, Some(1)) => Some((BoolCombineOp::Or, sel_cond.invert(), t_vreg, f_vreg)),
                (None, Some(0)) => Some((BoolCombineOp::And, sel_cond, t_vreg, f_vreg)),
                (Some(0), None) => Some((BoolCombineOp::And, sel_cond.invert(), f_vreg, t_vreg)),
                _ => None,
            };

            if let Some((combine_operation, c2, inner_vreg, const_vreg)) = candidate
                && let Some(&chain1) = bool_chains.get(inner_vreg.0)
                && chain1.mat_idx < cmp2_idx
                && cmp2_idx < inst_index
                && vreg_use_count(use_counts, inner_vreg) == 1
                && !is_multi_def_vreg(is_multi_def, inner_vreg)
                && !origin_index.has_other(inst.id, dst_vreg)
                && !origin_index.has_other(block.instructions[chain1.mat_idx].id, inner_vreg)
                && !origin_index.has_any(block.instructions[cmp2_idx].id)
                && is_simple_inst(
                    &block.instructions[chain1.mat_idx],
                    has_mem_accesses,
                    mem_access_insts,
                )
                && is_simple_inst(
                    &block.instructions[cmp2_idx],
                    has_mem_accesses,
                    mem_access_insts,
                )
                && block.instructions[chain1.mat_idx]
                    .provenance
                    .edges
                    .is_empty()
                && (block.instructions[chain1.mat_idx]
                    .provenance
                    .work
                    .is_empty()
                    || ((chain1.mat_idx + 1)..inst_index).all(|between_index| {
                        !is_work_motion_barrier(&block.instructions[between_index])
                    }))
                && merged_provenance_valid(
                    &block.instructions[inst_index].provenance,
                    &block.instructions[chain1.mat_idx].provenance,
                )
            {
                let gap_a_clean = ((chain1.last_idx + 1)..cmp2_idx).all(|between_index| {
                    between_index == chain1.mat_idx
                        || (!inst_reads_nzcv(&block.instructions[between_index], nzcv_units)
                            && !inst_writes_nzcv(&block.instructions[between_index], nzcv_units))
                });
                let gap_b_clean = ((cmp2_idx + 1)..inst_index).all(|between_index| {
                    !inst_reads_nzcv(&block.instructions[between_index], nzcv_units)
                        && !inst_writes_nzcv(&block.instructions[between_index], nzcv_units)
                });

                if gap_a_clean && gap_b_clean {
                    // Case A: keep `chain1` first and turn `cmp2` into `ccmp`.
                    if let Some((form, eff_c2)) =
                        ccmp_form_for(&block.instructions[cmp2_idx], c2, true)
                        && let Some(mat_kind) = materialize_boolean_kind(eff_c2)
                        && block.instructions[cmp2_idx].implicit_uses.is_empty()
                        && row_effects_fit(
                            match form {
                                CcmpForm::Imm(_) => ccmp_imm_row,
                                CcmpForm::Reg { .. } => ccmp_reg_row,
                            },
                            &block.instructions[cmp2_idx],
                        )
                    {
                        let (ccmp_cond, nzcv) = match combine_operation {
                            BoolCombineOp::Or => {
                                (chain1.meta.out_cond.invert(), eff_c2.aarch64_nzcv_true())
                            }
                            BoolCombineOp::And => {
                                (chain1.meta.out_cond, eff_c2.aarch64_nzcv_false())
                            }
                        };
                        let sel_id = block.instructions[inst_index].id;
                        rewrite_compare_to_ccmp(
                            &mut block.instructions[cmp2_idx],
                            form,
                            ccmp_cond,
                            nzcv,
                            ccmp_reg_row,
                            ccmp_imm_row,
                        );
                        rewrite_select_to_materialize_boolean(
                            &mut block.instructions[inst_index],
                            mat_kind,
                            dst_vreg,
                            mat_row,
                        );
                        let mat_prov =
                            std::mem::take(&mut block.instructions[chain1.mat_idx].provenance);
                        merge_provenance_data(
                            &mut block.instructions[inst_index].provenance,
                            mat_prov,
                        );
                        block.instructions.remove(chain1.mat_idx);

                        dec_vreg_use(use_counts, inner_vreg);
                        dec_vreg_use(use_counts, const_vreg);
                        rehomed_to_op0.push((sel_id, dst_vreg));

                        let new_meta = ChainMeta {
                            head_cond: chain1.meta.head_cond,
                            out_cond: eff_c2,
                            uniform_op: combine_uniform_op(
                                chain1.meta.chain_len,
                                chain1.meta.uniform_op,
                                combine_operation,
                            ),
                            chain_len: chain1.meta.chain_len + 1,
                        };
                        chain_metas.insert(sel_id.0, new_meta);
                        return true;
                    }

                    // Case B: move `cmp2` before `chain1.first_idx` and turn `chain1`'s
                    // head compare into `ccmp` (sound when `chain1` is length 1 or all
                    // existing `ccmp` steps in `chain1` use the same associative op).
                    let head_idx = chain1.first_idx;
                    let uniform_ok = chain1.meta.chain_len == 1
                        || chain1.meta.uniform_op == Some(combine_operation);
                    if uniform_ok
                        && let Some(mat_kind) = materialize_boolean_kind(chain1.meta.out_cond)
                        && is_simple_inst(
                            &block.instructions[head_idx],
                            has_mem_accesses,
                            mem_access_insts,
                        )
                        && !origin_index.has_any(block.instructions[head_idx].id)
                        && block.instructions[head_idx].implicit_uses.is_empty()
                        && block.instructions[cmp2_idx].implicit_uses.is_empty()
                        && block.instructions[cmp2_idx]
                            .implicit_defs
                            .iter()
                            .all(|unit| nzcv_units.contains(unit))
                        && block.instructions[cmp2_idx]
                            .clobbers
                            .iter()
                            .all(|unit| nzcv_units.contains(unit))
                        && block.instructions[cmp2_idx].provenance.edges.is_empty()
                        && (block.instructions[cmp2_idx].provenance.work.is_empty()
                            || (head_idx..cmp2_idx).all(|between_index| {
                                !is_work_motion_barrier(&block.instructions[between_index])
                            }))
                        && let Some((head_form, _)) = ccmp_form_for(
                            &block.instructions[head_idx],
                            chain1.meta.head_cond,
                            false,
                        )
                        && row_effects_fit(
                            match head_form {
                                CcmpForm::Imm(_) => ccmp_imm_row,
                                CcmpForm::Reg { .. } => ccmp_reg_row,
                            },
                            &block.instructions[head_idx],
                        )
                    {
                        let cmp2_inputs_safe =
                            block.instructions[cmp2_idx].operands.iter().all(|use_op| {
                                (head_idx..cmp2_idx).all(|between_index| {
                                    block.instructions[between_index]
                                        .operands
                                        .iter()
                                        .all(|op_k| {
                                            !op_k.access.writes()
                                                || op_k.virtual_register != use_op.virtual_register
                                        })
                                })
                            });
                        let span_flags_clean = ((head_idx + 1)..cmp2_idx).all(|between_index| {
                            between_index == chain1.mat_idx
                                || (between_index <= chain1.last_idx
                                    && is_ccmp(block.instructions[between_index].kind))
                                || (!inst_reads_nzcv(
                                    &block.instructions[between_index],
                                    nzcv_units,
                                ) && !inst_writes_nzcv(
                                    &block.instructions[between_index],
                                    nzcv_units,
                                ))
                        });
                        if cmp2_inputs_safe && span_flags_clean {
                            let (ccmp_cond, nzcv) = match combine_operation {
                                BoolCombineOp::Or => {
                                    (c2.invert(), chain1.meta.head_cond.aarch64_nzcv_true())
                                }
                                BoolCombineOp::And => {
                                    (c2, chain1.meta.head_cond.aarch64_nzcv_false())
                                }
                            };
                            let sel_id = block.instructions[inst_index].id;
                            let cmp2_inst = block.instructions.remove(cmp2_idx);
                            block.instructions.insert(head_idx, cmp2_inst);
                            // `head_idx..cmp2_idx` shifted right by 1; `i` is unchanged.
                            rewrite_compare_to_ccmp(
                                &mut block.instructions[head_idx + 1],
                                head_form,
                                ccmp_cond,
                                nzcv,
                                ccmp_reg_row,
                                ccmp_imm_row,
                            );
                            rewrite_select_to_materialize_boolean(
                                &mut block.instructions[inst_index],
                                mat_kind,
                                dst_vreg,
                                mat_row,
                            );
                            let mat_prov = std::mem::take(
                                &mut block.instructions[chain1.mat_idx + 1].provenance,
                            );
                            merge_provenance_data(
                                &mut block.instructions[inst_index].provenance,
                                mat_prov,
                            );
                            block.instructions.remove(chain1.mat_idx + 1);

                            dec_vreg_use(use_counts, inner_vreg);
                            dec_vreg_use(use_counts, const_vreg);
                            rehomed_to_op0.push((sel_id, dst_vreg));

                            let new_meta = ChainMeta {
                                head_cond: c2,
                                out_cond: chain1.meta.out_cond,
                                uniform_op: Some(combine_operation),
                                chain_len: chain1.meta.chain_len + 1,
                            };
                            chain_metas.insert(sel_id.0, new_meta);
                            return true;
                        }
                    }
                }
            }
        }

        // Advance per-instruction state.
        let inst = &block.instructions[inst_index];
        if inst_writes_nzcv(inst, nzcv_units) {
            if is_plain_compare(inst.kind) {
                flag_track = FlagTrack {
                    first_index: inst_index,
                    last_index: inst_index,
                    chain_len: 1,
                    live_plain_compare: Some(inst_index),
                };
            } else if is_ccmp(inst.kind) && flag_track.chain_len > 0 {
                flag_track.last_index = inst_index;
                flag_track.chain_len += 1;
                flag_track.live_plain_compare = None;
            } else {
                flag_track = FlagTrack::default();
            }
        }

        for operand in &inst.operands {
            if operand.access.writes() {
                const_01.remove(operand.virtual_register.0);
                bool_chains.remove(operand.virtual_register.0);
            }
        }

        if is_simple_inst(inst, has_mem_accesses, mem_access_insts) {
            #[allow(clippy::wildcard_enum_match_arm)]
            // Only MaterializeI64 and MaterializeBoolean* seed ccmp boolean chains; other ops are ignored.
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
                    && inst_reads_nzcv(inst, nzcv_units)
                    && flag_track.chain_len > 0 =>
                {
                    if let Some(cond) = SelectI64Condition::from_materialize_boolean(kind) {
                        let meta = chain_metas
                            .get(inst.id.0)
                            .copied()
                            .filter(|match_info| match_info.chain_len == flag_track.chain_len)
                            .or_else(|| {
                                (flag_track.chain_len == 1).then_some(ChainMeta {
                                    head_cond: cond,
                                    out_cond: cond,
                                    uniform_op: None,
                                    chain_len: 1,
                                })
                            });
                        if let Some(meta) = meta {
                            let vreg = inst.operands[0].virtual_register;
                            bool_chains.insert(
                                vreg.0,
                                ActiveBoolChain {
                                    mat_idx: inst_index,
                                    first_idx: flag_track.first_index,
                                    last_idx: flag_track.last_index,
                                    meta,
                                },
                            );
                        }
                    }
                }
                _ => {}
            }
        }
    }

    false
}

fn cleanup_dead_materialize_i64(
    block: &mut SelectedBlock,
    has_mem_accesses: bool,
    mem_access_insts: &StampSet,
    origin_index: &OriginInstructionIndex,
    is_multi_def: &[bool],
    use_counts: &[usize],
    protected_foreign_ops: &[semantic_vocabulary::OperationId],
    protected_foreign_return_insts: &[SelectedInstructionId],
    delete: &mut Vec<bool>,
) {
    let len = block.instructions.len();
    delete.clear();
    delete.resize(len, false);
    let mut removed_any = false;

    for inst_index in (0..len).rev() {
        let inst = &block.instructions[inst_index];
        if !matches!(inst.kind, SelectedInstructionKind::MaterializeI64 { .. })
            || !is_simple_inst(inst, has_mem_accesses, mem_access_insts)
            || is_protected_foreign_instruction(
                inst,
                protected_foreign_ops,
                protected_foreign_return_insts,
            )
            || !inst.implicit_uses.is_empty()
            || !inst.implicit_defs.is_empty()
            || !inst.clobbers.is_empty()
            || !inst.provenance.edges.is_empty()
            || inst.operands.len() != 1
            || inst.operands[0].access != RegisterOperandAccess::Def
        {
            continue;
        }
        let def_vreg = inst.operands[0].virtual_register;
        if vreg_use_count(use_counts, def_vreg) != 0
            || is_multi_def_vreg(is_multi_def, def_vreg)
            || origin_index.has_other(inst.id, def_vreg)
        {
            continue;
        }
        let later_host = ((inst_index + 1)..len).find(|&later_index| {
            !delete[later_index]
                && !is_protected_foreign_instruction(
                    &block.instructions[later_index],
                    protected_foreign_ops,
                    protected_foreign_return_insts,
                )
        });
        let has_work = !inst.provenance.work.is_empty();
        if let Some(host_idx) = later_host {
            if has_work
                && (is_work_motion_barrier(&block.instructions[host_idx])
                    || !merged_provenance_valid(
                        &block.instructions[host_idx].provenance,
                        &inst.provenance,
                    ))
            {
                continue;
            }
        } else if has_work
            && (!terminator_allows_work_transfer(&block.terminator)
                || !merged_provenance_valid(
                    &terminator_instruction(&block.terminator).provenance,
                    &inst.provenance,
                ))
        {
            continue;
        }
        let dead_prov = std::mem::take(&mut block.instructions[inst_index].provenance);
        if let Some(host_idx) = later_host {
            merge_provenance_data(&mut block.instructions[host_idx].provenance, dead_prov);
        } else {
            let term_prov =
                &mut selected_instructions::terminator_instruction_mut(&mut block.terminator)
                    .provenance;
            merge_provenance_data(term_prov, dead_prov);
        }
        delete[inst_index] = true;
        removed_any = true;
    }

    if removed_any {
        let mut inst_index = 0usize;
        block.instructions.retain(|_| {
            let keep = !delete[inst_index];
            inst_index += 1;
            keep
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use register_model::{RegisterClassId, RegisterConstraintKey};
    use selected_instructions::{SelectedInstructionProvenance, SelectedOperand};

    #[test]
    fn out_of_range_vreg_lookups_fail_closed() {
        let uses = [0usize, 1usize];
        let is_multi_def = [false, false];
        assert_eq!(vreg_use_count(&uses, VirtualRegisterId(0)), 0);
        assert_eq!(vreg_use_count(&uses, VirtualRegisterId(99)), usize::MAX);
        assert!(!is_multi_def_vreg(&is_multi_def, VirtualRegisterId(0)));
        assert!(is_multi_def_vreg(&is_multi_def, VirtualRegisterId(99)));
    }

    #[test]
    fn ccmp_form_for_requires_use_operands() {
        let mut compare = SelectedInstruction {
            id: SelectedInstructionId(1),
            kind: SelectedInstructionKind::CompareI64Immediate {
                immediate: IntegerValue::Unsigned(3),
            },
            constraint: RegisterConstraintKey::instruction(1),
            operands: (vec![SelectedOperand {
                operand: 0,
                virtual_register: VirtualRegisterId(0),
                access: RegisterOperandAccess::Def,
                class: RegisterClassId(0),
                fixed_view: None,
                tied_to: None,
                early_clobber: false,
            }])
            .into(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        };
        assert!(ccmp_form_for(&compare, SelectI64Condition::Equal, true).is_none());
        compare.operands[0].access = RegisterOperandAccess::Use;
        assert!(ccmp_form_for(&compare, SelectI64Condition::Equal, true).is_some());
    }

    #[test]
    fn nzcv_live_after_respects_cross_block_flag_readers() {
        use selected_instructions::{
            SelectedBlockId, SelectedBlockOrigin, SelectedBlocks, SelectedSuccessor,
            SelectedSuccessorRole,
        };
        use semantic_vocabulary::{BlockId, EdgeId};

        let nzcv = RegisterUnitId(99);
        let jump_block = SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: vec![SelectedInstruction {
                id: SelectedInstructionId(1),
                kind: SelectedInstructionKind::CompareI64Zero,
                constraint: RegisterConstraintKey::instruction(1),
                operands: Default::default(),
                implicit_uses: Default::default(),
                implicit_defs: ([nzcv]).into(),
                clobbers: Default::default(),
                provenance: SelectedInstructionProvenance::default(),
            }],
            terminator: SelectedTerminator::Jump {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(2),
                    kind: SelectedInstructionKind::Jump,
                    constraint: RegisterConstraintKey::instruction(2),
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
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
            },
        };
        let make_succ = |reads: bool| SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
            instructions: vec![SelectedInstruction {
                id: SelectedInstructionId(3),
                kind: SelectedInstructionKind::MaterializeBooleanEqual,
                constraint: RegisterConstraintKey::instruction(3),
                operands: Default::default(),
                implicit_uses: (if reads { vec![nzcv] } else { Vec::new() }).into(),
                implicit_defs: (if reads { Vec::new() } else { vec![nzcv] }).into(),
                clobbers: Default::default(),
                provenance: SelectedInstructionProvenance::default(),
            }],
            terminator: SelectedTerminator::Return {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(4),
                    kind: SelectedInstructionKind::ReturnUnit,
                    constraint: RegisterConstraintKey::instruction(4),
                    operands: Default::default(),
                    implicit_uses: Default::default(),
                    implicit_defs: Default::default(),
                    clobbers: Default::default(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                psi_return_edge: EdgeId::new(2).unwrap(),
            },
        };

        let blocks_live: SelectedBlocks = vec![jump_block.clone(), make_succ(true)].into();
        let live_table = compute_flags_live_on_entry(&blocks_live, &[nzcv]);
        assert!(nzcv_live_after(&blocks_live[0], 0, &[nzcv], &live_table));

        let blocks_dead: SelectedBlocks = vec![jump_block, make_succ(false)].into();
        let dead_table = compute_flags_live_on_entry(&blocks_dead, &[nzcv]);
        assert!(!nzcv_live_after(&blocks_dead[0], 0, &[nzcv], &dead_table));
    }

    #[test]
    fn count_vreg_uses_counts_spill_references_and_block_parameters() {
        use selected_instructions::{
            SelectedBlockId, SelectedBlockOrigin, SelectedFunctionContracts,
            SelectedLocalStorageSlot, SelectedMemoryAccess, SelectedMemoryAccessOrigin,
            SelectedMemoryAccessRole, VirtualRegister,
        };
        use semantic_vocabulary::{
            BlockId, EdgeId, IntegerSign, IntegerType, MachineId, PlaceId, ScalarType, ValueId,
        };

        let i64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).expect("i64"));
        let vreg = |id: u32, origin: VirtualRegisterOrigin| VirtualRegister {
            id: VirtualRegisterId(id),
            class: RegisterClassId(0),
            scalar_type: i64_ty,
            origin,
            definition_site: None,
            entry_fixed_view: None,
        };
        let func = SelectedFunction {
            contracts: std::sync::Arc::new(SelectedFunctionContracts {
                structural_block_parameters: Vec::new(),
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: target_vocabulary::TerminalPsiProvenance {
                    operations: std::sync::Arc::from([]),
                    edges: std::sync::Arc::from([]),
                },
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
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: vec![SelectedMemoryAccess {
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
                boundary_settlements: Vec::new(),
                virtual_registers: vec![
                    vreg(
                        0,
                        VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(1),
                            operand: 0,
                        },
                    ),
                    vreg(
                        1,
                        VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(2),
                            operand: 0,
                        },
                    ),
                    vreg(
                        2,
                        VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(3),
                            operand: 0,
                        },
                    ),
                    vreg(
                        3,
                        VirtualRegisterOrigin::SpillAddress {
                            instruction: SelectedInstructionId(4),
                            register: VirtualRegisterId(0),
                        },
                    ),
                    vreg(
                        4,
                        VirtualRegisterOrigin::BlockParameter {
                            source_value: ValueId::new(1).unwrap(),
                            block: SelectedBlockId(0),
                            parameter_index: 0,
                        },
                    ),
                ],
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![SelectedInstruction {
                    id: SelectedInstructionId(6),
                    kind: SelectedInstructionKind::MaterializeI64 {
                        value: IntegerValue::Signed(0),
                    },
                    constraint: RegisterConstraintKey::instruction(1),
                    operands: (vec![SelectedOperand {
                        operand: 0,
                        virtual_register: VirtualRegisterId(4),
                        access: RegisterOperandAccess::Def,
                        class: RegisterClassId(0),
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    }])
                    .into(),
                    implicit_uses: Default::default(),
                    implicit_defs: Default::default(),
                    clobbers: Default::default(),
                    provenance: SelectedInstructionProvenance::default(),
                }],
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(7),
                        kind: SelectedInstructionKind::ReturnUnit,
                        constraint: RegisterConstraintKey::instruction(2),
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
        };

        let (uses, is_multi_def) = count_vreg_uses_and_multi_def(&func);
        assert_eq!(vreg_use_count(&uses, VirtualRegisterId(0)), 1);
        assert_eq!(vreg_use_count(&uses, VirtualRegisterId(1)), 1);
        assert_eq!(vreg_use_count(&uses, VirtualRegisterId(2)), 1);
        assert_eq!(vreg_use_count(&uses, VirtualRegisterId(3)), 0);
        assert!(is_multi_def_vreg(&is_multi_def, VirtualRegisterId(4)));
    }

    #[test]
    fn fold_select_chains_to_ccmp_preserves_def_only_origins_and_work_barriers() {
        use operation_evidence::provenance::{PsiProvenance, WorkSettlement};
        use register_environment::baseline_target_register_environment;
        use selected_instructions::{
            SelectedBlockId, SelectedBlockOrigin, SelectedFunctionContracts, VirtualRegister,
        };
        use semantic_vocabulary::{
            BlockId, EdgeId, IntegerSign, IntegerType, MachineId, OperationId, ScalarType, ValueId,
        };
        use target::NativeTarget;

        let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
        let keys = env.selected_keys();
        let select_key = keys.select_i64.unwrap();
        let cmp_row = env.constraint(keys.compare_i64_immediate).unwrap();
        let mat_bool_row = env.constraint(keys.materialize_boolean).unwrap();
        let mat_i64_row = env.constraint(keys.materialize_i64).unwrap();
        let sel_row = env.constraint(select_key).unwrap();
        let gpr_class = cmp_row.operands[0].class;
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

        let mk_inst =
            |id: u32,
             key: RegisterConstraintKey,
             row: &RegisterInstructionConstraint,
             kind: SelectedInstructionKind,
             regs: &[VirtualRegisterId],
             provenance: SelectedInstructionProvenance| SelectedInstruction {
                id: SelectedInstructionId(id),
                kind,
                constraint: key,
                operands: make_operands(row, regs).into(),
                implicit_uses: (row.implicit_uses.as_slice()).into(),
                implicit_defs: (row.implicit_defs.as_slice()).into(),
                clobbers: (row.clobbers.as_slice()).into(),
                provenance,
            };

        let build = |with_def_only_origin: bool, with_work_barrier: bool| {
            let op_id = OperationId::new(1).unwrap();
            let mut mat1_prov = SelectedInstructionProvenance::default();
            if with_work_barrier {
                mat1_prov.operations.push(op_id);
                mat1_prov.work.push(WorkSettlement {
                    site: PsiProvenance::Operation(op_id),
                    units: 1,
                });
            }
            let mut instructions = vec![
                mk_inst(
                    1,
                    keys.materialize_i64,
                    mat_i64_row,
                    SelectedInstructionKind::MaterializeI64 {
                        value: IntegerValue::Unsigned(0),
                    },
                    &[VirtualRegisterId(2)],
                    SelectedInstructionProvenance::default(),
                ),
                mk_inst(
                    2,
                    keys.compare_i64_immediate,
                    cmp_row,
                    SelectedInstructionKind::CompareI64Immediate {
                        immediate: IntegerValue::Unsigned(10),
                    },
                    &[VirtualRegisterId(0)],
                    SelectedInstructionProvenance::default(),
                ),
                mk_inst(
                    3,
                    keys.materialize_boolean,
                    mat_bool_row,
                    SelectedInstructionKind::MaterializeBooleanU64LessThan,
                    &[VirtualRegisterId(3)],
                    mat1_prov,
                ),
            ];
            if with_work_barrier {
                instructions.push(SelectedInstruction {
                    id: SelectedInstructionId(4),
                    kind: SelectedInstructionKind::AtomicFence,
                    constraint: keys.jump,
                    operands: Default::default(),
                    implicit_uses: Default::default(),
                    implicit_defs: Default::default(),
                    clobbers: Default::default(),
                    provenance: SelectedInstructionProvenance::default(),
                });
            }
            if with_def_only_origin {
                // v5 is only Def'd (use_count == 0) but its origin anchors to mat1 (id 3).
                instructions.push(mk_inst(
                    5,
                    keys.materialize_i64,
                    mat_i64_row,
                    SelectedInstructionKind::MaterializeI64 {
                        value: IntegerValue::Unsigned(7),
                    },
                    &[VirtualRegisterId(5)],
                    SelectedInstructionProvenance::default(),
                ));
            }
            instructions.push(mk_inst(
                6,
                keys.compare_i64_immediate,
                cmp_row,
                SelectedInstructionKind::CompareI64Immediate {
                    immediate: IntegerValue::Unsigned(5),
                },
                &[VirtualRegisterId(1)],
                SelectedInstructionProvenance::default(),
            ));
            instructions.push(mk_inst(
                7,
                select_key,
                sel_row,
                SelectedInstructionKind::SelectI64 {
                    condition: SelectI64Condition::U64LessThan,
                },
                &[
                    VirtualRegisterId(3),
                    VirtualRegisterId(2),
                    VirtualRegisterId(4),
                ],
                SelectedInstructionProvenance::default(),
            ));

            let mut virtual_registers = vec![
                VirtualRegister {
                    id: VirtualRegisterId(0),
                    class: gpr_class,
                    scalar_type: u64_ty,
                    origin: VirtualRegisterOrigin::EntryParameter {
                        source_value: ValueId::new(1).unwrap(),
                        parameter_index: 0,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: VirtualRegisterId(1),
                    class: gpr_class,
                    scalar_type: u64_ty,
                    origin: VirtualRegisterOrigin::EntryParameter {
                        source_value: ValueId::new(2).unwrap(),
                        parameter_index: 1,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: VirtualRegisterId(2),
                    class: gpr_class,
                    scalar_type: u64_ty,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(1),
                        operand: 0,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: VirtualRegisterId(3),
                    class: gpr_class,
                    scalar_type: u64_ty,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(3),
                        operand: 0,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: VirtualRegisterId(4),
                    class: gpr_class,
                    scalar_type: u64_ty,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(7),
                        operand: 2,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
            ];
            if with_def_only_origin {
                virtual_registers.push(VirtualRegister {
                    id: VirtualRegisterId(5),
                    class: gpr_class,
                    scalar_type: u64_ty,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        source_value: ValueId::new(3).unwrap(),
                        instruction: SelectedInstructionId(3),
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                });
            }

            SelectedFunction {
                contracts: std::sync::Arc::new(SelectedFunctionContracts {
                    structural_block_parameters: Vec::new(),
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
                    virtual_registers,
                }),
                entry_block: SelectedBlockId(0),
                blocks: vec![SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions,
                    terminator: SelectedTerminator::Return {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(9),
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

        let mut plain = build(false, false);
        assert!(
            fold_select_chains_to_ccmp(&mut plain, &env, &keys),
            "plain ccmp chain should fold"
        );
        assert!(plain.blocks[0].instructions.iter().any(|inst| matches!(
            inst.kind,
            SelectedInstructionKind::ConditionalCompareI64Immediate { .. }
        )));

        let mut with_origin = build(true, false);
        assert!(
            !fold_select_chains_to_ccmp(&mut with_origin, &env, &keys),
            "must not delete mat1 when a Def-only vreg anchors its origin to mat1"
        );

        let mut with_barrier = build(false, true);
        assert!(
            !fold_select_chains_to_ccmp(&mut with_barrier, &env, &keys),
            "must not move mat1 work settlement across an AtomicFence barrier"
        );

        // Negative twin: mat1 carrying inlined_obligations must block ccmp folding.
        let mut with_inlined_obl = build(false, false);
        with_inlined_obl.blocks[0].instructions[2]
            .provenance
            .push_inlined_obligation(
                MachineId::new(2).unwrap(),
                semantic_vocabulary::ObligationId::new(1).unwrap(),
            );
        assert!(
            !fold_select_chains_to_ccmp(&mut with_inlined_obl, &env, &keys),
            "must not fold ccmp chain when MaterializeBoolean carries inlined_obligations"
        );

        // Negative twin: mat1 work settlement moving across an intervening inlined_obligations barrier.
        let mut with_obl_barrier = build(false, false);
        let op_id = OperationId::new(1).unwrap();
        with_obl_barrier.blocks[0].instructions[2]
            .provenance
            .operations
            .push(op_id);
        with_obl_barrier.blocks[0].instructions[2]
            .provenance
            .work
            .push(WorkSettlement {
                site: PsiProvenance::Operation(op_id),
                units: 1,
            });
        let mut obl_prov = SelectedInstructionProvenance::default();
        obl_prov.push_inlined_obligation(
            MachineId::new(2).unwrap(),
            semantic_vocabulary::ObligationId::new(1).unwrap(),
        );
        with_obl_barrier.blocks[0].instructions.insert(
            3,
            SelectedInstruction {
                id: SelectedInstructionId(99),
                kind: SelectedInstructionKind::CopyI64,
                constraint: keys.copy_i64,
                operands: Default::default(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: obl_prov,
            },
        );
        assert!(
            !fold_select_chains_to_ccmp(&mut with_obl_barrier, &env, &keys),
            "must not move mat1 work settlement across an intervening inlined_obligations barrier"
        );

        // Negative twin: early_clobber operand on SelectI64 must block ccmp folding.
        let mut with_early_clobber = build(false, false);
        with_early_clobber.blocks[0].instructions[4].operands[2].early_clobber = true;
        assert!(
            !fold_select_chains_to_ccmp(&mut with_early_clobber, &env, &keys),
            "must not fold ccmp chain when SelectI64 carries an early_clobber operand"
        );

        // Negative twin: extra implicit_uses on cmp2 or SelectI64 must block ccmp folding.
        let mut with_extra_cmp_use = build(false, false);
        with_extra_cmp_use.blocks[0].instructions[3]
            .implicit_uses
            .push(RegisterUnitId(999));
        assert!(
            !fold_select_chains_to_ccmp(&mut with_extra_cmp_use, &env, &keys),
            "must not rewrite compare with non-empty implicit_uses into ccmp"
        );
        let mut with_extra_sel_use = build(false, false);
        with_extra_sel_use.blocks[0].instructions[4]
            .implicit_uses
            .push(RegisterUnitId(999));
        assert!(
            !fold_select_chains_to_ccmp(&mut with_extra_sel_use, &env, &keys),
            "must not rewrite SelectI64 with extra implicit_uses into MaterializeBoolean"
        );
    }
}
