// AArch64 conditional-compare (`ccmp`) chain folding for `vector_promotion`:
// collapses single-block boolean compare-select chains (`cmp; cset; cmp; csel #1/#0`)
// into `cmp; ccmp...; cset` whenever NZCV flags are dead past the select.

use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::{RegisterInstructionConstraint, RegisterOperandAccess, RegisterUnitId};
use selected_instructions::compaction::{EdgeRegister, successor_registers};
use selected_instructions::{
    LocalStorageSlotId, SelectI64Condition, SelectedBlock, SelectedConstraintKeys,
    SelectedFunction, SelectedInstruction, SelectedInstructionId, SelectedInstructionKind,
    SelectedTerminator, VirtualRegisterId, VirtualRegisterOrigin, terminator_instruction,
    terminator_successors,
};
use semantic_vocabulary::IntegerValue;

use super::cleanup::{make_operands, merge_provenance_into as merge_provenance_data};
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
    inst.implicit_uses.iter().any(|u| nzcv_units.contains(u))
}

fn inst_writes_nzcv(inst: &SelectedInstruction, nzcv_units: &[RegisterUnitId]) -> bool {
    inst.implicit_defs.iter().any(|u| nzcv_units.contains(u))
        || inst.clobbers.iter().any(|u| nzcv_units.contains(u))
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
        && inst.provenance.obligations.is_empty()
        && inst
            .operands
            .iter()
            .all(|op| op.fixed_view.is_none() && op.tied_to.is_none())
}

const fn origin_instruction(origin: VirtualRegisterOrigin) -> Option<SelectedInstructionId> {
    match origin {
        VirtualRegisterOrigin::InstructionScratch { instruction, .. }
        | VirtualRegisterOrigin::StructuralObservation { instruction, .. }
        | VirtualRegisterOrigin::ScalarAbiAddress { instruction, .. }
        | VirtualRegisterOrigin::SpillAddress { instruction, .. }
        | VirtualRegisterOrigin::AbiTransport { instruction, .. }
        | VirtualRegisterOrigin::InstructionResult { instruction, .. } => Some(instruction),
        VirtualRegisterOrigin::ActivationOwner
        | VirtualRegisterOrigin::EntryParameter { .. }
        | VirtualRegisterOrigin::StructuralParameter { .. }
        | VirtualRegisterOrigin::BlockParameter { .. } => None,
    }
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
                IntegerValue::Unsigned(v) if v <= 31 => Some(v as u8),
                IntegerValue::Signed(v) if (0..=31).contains(&v) => Some(v as u8),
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
            inst.operands = make_operands(ccmp_imm_row, &[lhs]);
            inst.implicit_uses = ccmp_imm_row.implicit_uses.clone();
            inst.implicit_defs = ccmp_imm_row.implicit_defs.clone();
            inst.clobbers = ccmp_imm_row.clobbers.clone();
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
            inst.operands = make_operands(ccmp_reg_row, &ops);
            inst.implicit_uses = ccmp_reg_row.implicit_uses.clone();
            inst.implicit_defs = ccmp_reg_row.implicit_defs.clone();
            inst.clobbers = ccmp_reg_row.clobbers.clone();
        }
    }
}

fn rewrite_select_to_materialize_boolean(
    inst: &mut SelectedInstruction,
    mat_kind: SelectedInstructionKind,
    dst: VirtualRegisterId,
    mat_row: &RegisterInstructionConstraint,
) {
    inst.kind = mat_kind;
    inst.constraint = mat_row.key;
    inst.operands = make_operands(mat_row, &[dst]);
    inst.implicit_uses = mat_row.implicit_uses.clone();
    inst.implicit_defs = mat_row.implicit_defs.clone();
    inst.clobbers = mat_row.clobbers.clone();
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
    op: BoolCombineOp,
) -> Option<BoolCombineOp> {
    if chain_len == 1 {
        Some(op)
    } else if let Some(prev_op) = prev {
        match (prev_op, op) {
            (BoolCombineOp::Or, BoolCombineOp::Or) | (BoolCombineOp::And, BoolCombineOp::And) => {
                Some(op)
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
        .map(|r| r.id.0 as usize)
        .max()
        .unwrap_or(0);
    let mut uses = vec![0usize; max_id + 1];
    let mut def_counts = vec![0u8; max_id + 1];
    let mut block_entry_param_seen = StampSet::new();
    let bump_def = |defs: &mut Vec<u8>, v: VirtualRegisterId| {
        let idx = v.0 as usize;
        if idx >= defs.len() {
            defs.resize(idx + 1, 0);
        }
        defs[idx] = defs[idx].saturating_add(1);
    };
    let mut bump_use = |v: VirtualRegisterId| {
        let idx = v.0 as usize;
        if idx >= uses.len() {
            uses.resize(idx + 1, 0);
        }
        uses[idx] += 1;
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
            for op in &inst.operands {
                if !matches!(op.access, RegisterOperandAccess::Def) {
                    bump_use(op.virtual_register);
                }
                if matches!(
                    op.access,
                    RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                ) {
                    bump_def(&mut def_counts, op.virtual_register);
                }
            }
        }
        for op in &terminator_instruction(&block.terminator).operands {
            if !matches!(op.access, RegisterOperandAccess::Def) {
                bump_use(op.virtual_register);
            }
            if matches!(
                op.access,
                RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
            ) {
                bump_def(&mut def_counts, op.virtual_register);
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
    let is_multi_def = def_counts.into_iter().map(|c| c > 1).collect();
    (uses, is_multi_def)
}

// Fail closed on out-of-range vreg IDs so newly synthesized or unindexed vregs
// are never treated as single-def or dead.
#[inline]
fn is_multi_def_vreg(is_multi_def: &[bool], vreg: VirtualRegisterId) -> bool {
    is_multi_def.get(vreg.0 as usize).copied().unwrap_or(true)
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

fn dec_vreg_use(uses: &mut [usize], v: VirtualRegisterId) {
    if let Some(slot) = uses.get_mut(v.0 as usize) {
        *slot = slot.saturating_sub(1);
    }
}

fn other_origin_depends(
    origin_pairs: &[(SelectedInstructionId, VirtualRegisterId)],
    inst_id: SelectedInstructionId,
    allowed_vreg: Option<VirtualRegisterId>,
    use_counts: &[usize],
) -> bool {
    let start = origin_pairs.partition_point(|&(id, _)| id < inst_id);
    for &(id, reg) in &origin_pairs[start..] {
        if id != inst_id {
            break;
        }
        if Some(reg) != allowed_vreg && vreg_use_count(use_counts, reg) > 0 {
            return true;
        }
    }
    false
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
    if nzcv_units.is_empty() || mat_row.operands.len() != 1 {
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

    let mut origin_pairs: Vec<(SelectedInstructionId, VirtualRegisterId)> = function
        .virtual_registers
        .iter()
        .filter_map(|r| origin_instruction(r.origin).map(|id| (id, r.id)))
        .collect();
    if !origin_pairs.is_sorted() {
        origin_pairs.sort_unstable();
    }

    let (has_settlements, settled_blocks) = super::cleanup::collect_settled_blocks(function);
    let (mut use_counts, is_multi_def) = count_vreg_uses_and_multi_def(function);
    let flags_live_on_entry = compute_flags_live_on_entry(&function.blocks, nzcv_units);
    let mut rehomed_to_op0: Vec<SelectedInstructionId> = Vec::new();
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
                &origin_pairs,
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
                &origin_pairs,
                &is_multi_def,
                &use_counts,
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
            if let VirtualRegisterOrigin::InstructionScratch {
                instruction,
                operand,
            } = &mut reg.origin
                && rehomed_to_op0.binary_search(instruction).is_ok()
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
    origin_pairs: &[(SelectedInstructionId, VirtualRegisterId)],
    is_multi_def: &[bool],
    use_counts: &mut [usize],
    scratch: &mut CcmpBlockScratch,
    rehomed_to_op0: &mut Vec<SelectedInstructionId>,
) -> bool {
    scratch.const_01.clear();
    scratch.bool_chains.clear();
    let const_01 = &mut scratch.const_01;
    let bool_chains = &mut scratch.bool_chains;
    let chain_metas = &mut scratch.chain_metas;
    let mut flag_track = FlagTrack::default();

    for i in 0..block.instructions.len() {
        let inst = &block.instructions[i];

        if let SelectedInstructionKind::SelectI64 {
            condition: sel_cond,
        } = inst.kind
            && inst.operands.len() == 3
            && inst.operands[0].access == RegisterOperandAccess::Use
            && inst.operands[1].access == RegisterOperandAccess::Use
            && inst.operands[2].access == RegisterOperandAccess::Def
            && inst_reads_nzcv(inst, nzcv_units)
            && !inst_writes_nzcv(inst, nzcv_units)
            && is_simple_inst(inst, has_mem_accesses, mem_access_insts)
            && let Some(cmp2_idx) = flag_track.live_plain_compare
            && !nzcv_live_after(block, i, nzcv_units, flags_live_on_entry)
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

            if let Some((op, c2, inner_vreg, const_vreg)) = candidate
                && let Some(&chain1) = bool_chains.get(inner_vreg.0)
                && chain1.mat_idx < cmp2_idx
                && cmp2_idx < i
                && vreg_use_count(use_counts, inner_vreg) == 1
                && !is_multi_def_vreg(is_multi_def, inner_vreg)
                && !other_origin_depends(origin_pairs, inst.id, Some(dst_vreg), use_counts)
                && !other_origin_depends(
                    origin_pairs,
                    block.instructions[chain1.mat_idx].id,
                    Some(inner_vreg),
                    use_counts,
                )
                && !other_origin_depends(
                    origin_pairs,
                    block.instructions[cmp2_idx].id,
                    None,
                    use_counts,
                )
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
            {
                let gap_a_clean = ((chain1.last_idx + 1)..cmp2_idx).all(|k| {
                    k == chain1.mat_idx
                        || (!inst_reads_nzcv(&block.instructions[k], nzcv_units)
                            && !inst_writes_nzcv(&block.instructions[k], nzcv_units))
                });
                let gap_b_clean = ((cmp2_idx + 1)..i).all(|k| {
                    !inst_reads_nzcv(&block.instructions[k], nzcv_units)
                        && !inst_writes_nzcv(&block.instructions[k], nzcv_units)
                });

                if gap_a_clean && gap_b_clean {
                    // Case A: keep `chain1` first and turn `cmp2` into `ccmp`.
                    if let Some((form, eff_c2)) =
                        ccmp_form_for(&block.instructions[cmp2_idx], c2, true)
                        && let Some(mat_kind) = materialize_boolean_kind(eff_c2)
                    {
                        let (ccmp_cond, nzcv) = match op {
                            BoolCombineOp::Or => {
                                (chain1.meta.out_cond.invert(), eff_c2.aarch64_nzcv_true())
                            }
                            BoolCombineOp::And => {
                                (chain1.meta.out_cond, eff_c2.aarch64_nzcv_false())
                            }
                        };
                        let sel_id = block.instructions[i].id;
                        rewrite_compare_to_ccmp(
                            &mut block.instructions[cmp2_idx],
                            form,
                            ccmp_cond,
                            nzcv,
                            ccmp_reg_row,
                            ccmp_imm_row,
                        );
                        rewrite_select_to_materialize_boolean(
                            &mut block.instructions[i],
                            mat_kind,
                            dst_vreg,
                            mat_row,
                        );
                        let mat_prov =
                            std::mem::take(&mut block.instructions[chain1.mat_idx].provenance);
                        merge_provenance_data(&mut block.instructions[i].provenance, mat_prov);
                        block.instructions.remove(chain1.mat_idx);

                        dec_vreg_use(use_counts, inner_vreg);
                        dec_vreg_use(use_counts, const_vreg);
                        rehomed_to_op0.push(sel_id);

                        let new_meta = ChainMeta {
                            head_cond: chain1.meta.head_cond,
                            out_cond: eff_c2,
                            uniform_op: combine_uniform_op(
                                chain1.meta.chain_len,
                                chain1.meta.uniform_op,
                                op,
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
                    let uniform_ok =
                        chain1.meta.chain_len == 1 || chain1.meta.uniform_op == Some(op);
                    if uniform_ok
                        && let Some(mat_kind) = materialize_boolean_kind(chain1.meta.out_cond)
                        && is_simple_inst(
                            &block.instructions[head_idx],
                            has_mem_accesses,
                            mem_access_insts,
                        )
                        && !other_origin_depends(
                            origin_pairs,
                            block.instructions[head_idx].id,
                            None,
                            use_counts,
                        )
                        && let Some((head_form, _)) = ccmp_form_for(
                            &block.instructions[head_idx],
                            chain1.meta.head_cond,
                            false,
                        )
                    {
                        let cmp2_inputs_safe =
                            block.instructions[cmp2_idx].operands.iter().all(|use_op| {
                                (head_idx..cmp2_idx).all(|k| {
                                    block.instructions[k].operands.iter().all(|op_k| {
                                        !op_k.access.writes()
                                            || op_k.virtual_register != use_op.virtual_register
                                    })
                                })
                            });
                        let span_flags_clean = ((head_idx + 1)..cmp2_idx).all(|k| {
                            k == chain1.mat_idx
                                || (k <= chain1.last_idx && is_ccmp(block.instructions[k].kind))
                                || (!inst_reads_nzcv(&block.instructions[k], nzcv_units)
                                    && !inst_writes_nzcv(&block.instructions[k], nzcv_units))
                        });
                        if cmp2_inputs_safe && span_flags_clean {
                            let (ccmp_cond, nzcv) = match op {
                                BoolCombineOp::Or => {
                                    (c2.invert(), chain1.meta.head_cond.aarch64_nzcv_true())
                                }
                                BoolCombineOp::And => {
                                    (c2, chain1.meta.head_cond.aarch64_nzcv_false())
                                }
                            };
                            let sel_id = block.instructions[i].id;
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
                                &mut block.instructions[i],
                                mat_kind,
                                dst_vreg,
                                mat_row,
                            );
                            let mat_prov = std::mem::take(
                                &mut block.instructions[chain1.mat_idx + 1].provenance,
                            );
                            merge_provenance_data(&mut block.instructions[i].provenance, mat_prov);
                            block.instructions.remove(chain1.mat_idx + 1);

                            dec_vreg_use(use_counts, inner_vreg);
                            dec_vreg_use(use_counts, const_vreg);
                            rehomed_to_op0.push(sel_id);

                            let new_meta = ChainMeta {
                                head_cond: c2,
                                out_cond: chain1.meta.out_cond,
                                uniform_op: Some(op),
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
        let inst = &block.instructions[i];
        if inst_writes_nzcv(inst, nzcv_units) {
            if is_plain_compare(inst.kind) {
                flag_track = FlagTrack {
                    first_index: i,
                    last_index: i,
                    chain_len: 1,
                    live_plain_compare: Some(i),
                };
            } else if is_ccmp(inst.kind) && flag_track.chain_len > 0 {
                flag_track.last_index = i;
                flag_track.chain_len += 1;
                flag_track.live_plain_compare = None;
            } else {
                flag_track = FlagTrack::default();
            }
        }

        for op in &inst.operands {
            if op.access.writes() {
                const_01.remove(op.virtual_register.0);
                bool_chains.remove(op.virtual_register.0);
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
                            .filter(|m| m.chain_len == flag_track.chain_len)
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
                                    mat_idx: i,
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
    origin_pairs: &[(SelectedInstructionId, VirtualRegisterId)],
    is_multi_def: &[bool],
    use_counts: &[usize],
    delete: &mut Vec<bool>,
) {
    let len = block.instructions.len();
    delete.clear();
    delete.resize(len, false);
    let mut removed_any = false;

    for i in (0..len).rev() {
        let inst = &block.instructions[i];
        if !matches!(inst.kind, SelectedInstructionKind::MaterializeI64 { .. })
            || !is_simple_inst(inst, has_mem_accesses, mem_access_insts)
            || !inst.implicit_defs.is_empty()
            || !inst.clobbers.is_empty()
            || inst.operands.len() != 1
            || inst.operands[0].access != RegisterOperandAccess::Def
        {
            continue;
        }
        let def_vreg = inst.operands[0].virtual_register;
        if vreg_use_count(use_counts, def_vreg) != 0
            || is_multi_def_vreg(is_multi_def, def_vreg)
            || other_origin_depends(origin_pairs, inst.id, Some(def_vreg), use_counts)
        {
            continue;
        }
        let later_host = ((i + 1)..len).find(|&k| !delete[k]);
        if later_host.is_none() {
            let can_transfer_to_term =
                !matches!(
                    block.terminator,
                    SelectedTerminator::OperationInvokeNoNormal { .. }
                        | SelectedTerminator::OperationTrap { .. }
                ) && !terminator_successors(&block.terminator).iter().any(|s| {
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
        let dead_prov = std::mem::take(&mut block.instructions[i].provenance);
        if let Some(host_idx) = later_host {
            merge_provenance_data(&mut block.instructions[host_idx].provenance, dead_prov);
        } else {
            let term_prov =
                &mut selected_instructions::terminator_instruction_mut(&mut block.terminator)
                    .provenance;
            merge_provenance_data(term_prov, dead_prov);
        }
        delete[i] = true;
        removed_any = true;
    }

    if removed_any {
        let mut idx = 0usize;
        block.instructions.retain(|_| {
            let keep = !delete[idx];
            idx += 1;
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
            operands: vec![SelectedOperand {
                operand: 0,
                virtual_register: VirtualRegisterId(0),
                access: RegisterOperandAccess::Def,
                class: RegisterClassId(0),
                fixed_view: None,
                tied_to: None,
                early_clobber: false,
            }],
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: Vec::new(),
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
                operands: Vec::new(),
                implicit_uses: Vec::new(),
                implicit_defs: vec![nzcv],
                clobbers: Vec::new(),
                provenance: SelectedInstructionProvenance::default(),
            }],
            terminator: SelectedTerminator::Jump {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(2),
                    kind: SelectedInstructionKind::Jump,
                    constraint: RegisterConstraintKey::instruction(2),
                    operands: Vec::new(),
                    implicit_uses: Vec::new(),
                    implicit_defs: Vec::new(),
                    clobbers: Vec::new(),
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
                operands: Vec::new(),
                implicit_uses: if reads { vec![nzcv] } else { Vec::new() },
                implicit_defs: if reads { Vec::new() } else { vec![nzcv] },
                clobbers: Vec::new(),
                provenance: SelectedInstructionProvenance::default(),
            }],
            terminator: SelectedTerminator::Return {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(4),
                    kind: SelectedInstructionKind::ReturnUnit,
                    constraint: RegisterConstraintKey::instruction(4),
                    operands: Vec::new(),
                    implicit_uses: Vec::new(),
                    implicit_defs: Vec::new(),
                    clobbers: Vec::new(),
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
                    operations: Vec::new(),
                    edges: Vec::new(),
                },
                structural: None,
                local_storage_slots: vec![SelectedLocalStorageSlot {
                    id: LocalStorageSlotId::Spill {
                        register: VirtualRegisterId(1),
                    },
                    byte_size: 8,
                    alignment: 8,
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
                    operands: vec![SelectedOperand {
                        operand: 0,
                        virtual_register: VirtualRegisterId(4),
                        access: RegisterOperandAccess::Def,
                        class: RegisterClassId(0),
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    }],
                    implicit_uses: Vec::new(),
                    implicit_defs: Vec::new(),
                    clobbers: Vec::new(),
                    provenance: SelectedInstructionProvenance::default(),
                }],
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(7),
                        kind: SelectedInstructionKind::ReturnUnit,
                        constraint: RegisterConstraintKey::instruction(2),
                        operands: Vec::new(),
                        implicit_uses: Vec::new(),
                        implicit_defs: Vec::new(),
                        clobbers: Vec::new(),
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
}
