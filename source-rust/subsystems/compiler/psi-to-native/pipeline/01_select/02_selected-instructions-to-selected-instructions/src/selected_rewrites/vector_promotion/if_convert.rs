/*
  Diamond and triangle if-conversion to `SelectI64` (AArch64 `csel`).

  Converts simple side-effect-free scalar conditional branches whose arms
  reconverge at a common join block into straight-line evaluation + `SelectI64`:
  - Full diamond: `Header -> {Then, Else} -> Join`
  - Triangle: `Header -> {Then, Join}` (`Then -> Join`) or `Header -> {Join, Else}` (`Else -> Join`)

  Handles both SSA join-edge `bindings` and lowered shared-destination writes
  (where both arms define the same GPR64 `VirtualRegisterId`, e.g., via
  `CopyI64` or `MaterializeI64` after `fold_edge_transfer_chains`).

  Soundness invariants:
  - Only runs when the target supplies `keys.select_i64` (AArch64 `csel`).
  - Both arms may contain only pure, non-trapping, non-memory, non-call,
    non-dividing, non-flag-using/clobbering scalar GPR instructions with no
    proof obligations or memory-access metadata.
  - Never touches branches or edges carrying logical work settlements or
    structural bindings/cases.
  - For shared-destination writes in a full diamond, the set of multi-def
    destinations written by `Then` must equal the set written by `Else` (no
    speculative overwrite of a live variable on only one path). For a triangle,
    a multi-def destination is allowed only if it is already defined in `Header`
    (so its pre-branch value is guaranteed live for the unselected arm).
  - Preserves condition flags by placing arm instructions before a trailing
    flag-setting compare when present (and requiring arm instructions to leave
    flags untouched otherwise).
  - Merges provenance from removed branch/jump terminators onto the replacement
    `Jump` to `Join`.
  - When `Join` becomes single-predecessor after removing the arm block(s),
    rewrites its `BlockParameter`s to the selected values so
    `merge_single_predecessor_blocks` immediately fuses `Join` into `Header`
    (enabling multi-level chains like `clip3(x, lo, hi)` to collapse to
    consecutive `cmp` + `csel` instructions).
*/

use super::*;
use selected_instructions::{
    SelectI64Condition, SelectedCasePayloadTransport, SelectedStructuralTransport,
};

const MAX_PER_ARM_INSTS: usize = 6;
const MAX_PER_ARM_NON_COPY: usize = 3;
const MAX_TOTAL_NON_COPY: usize = 4;
const MAX_RETURN_PER_ARM_INSTS: usize = 16;
const MAX_RETURN_PER_ARM_NON_COPY: usize = 12;
const MAX_RETURN_TOTAL_NON_COPY: usize = 14;
const MAX_SELECTS_PER_DIAMOND: usize = 4;

fn is_if_convert_pure_kind(kind: &SelectedInstructionKind) -> bool {
    kind.is_if_convert_pure()
}

fn is_pure_flag_setter(inst: &SelectedInstruction) -> bool {
    inst.kind.is_pure_flag_setter()
        && inst
            .operands
            .iter()
            .all(|op| op.access == RegisterOperandAccess::Use)
}

fn is_pure_flag_consumer(kind: &SelectedInstructionKind) -> bool {
    matches!(
        kind,
        SelectedInstructionKind::SelectI64 { .. }
            | SelectedInstructionKind::MaterializeBooleanEqual
            | SelectedInstructionKind::MaterializeBooleanU64LessThan
            | SelectedInstructionKind::MaterializeBooleanI64LessThan
            | SelectedInstructionKind::MaterializeBooleanU64LessOrEqual
            | SelectedInstructionKind::MaterializeBooleanI64LessOrEqual
    )
}

fn is_unconditionally_total_imm_shift(kind: &SelectedInstructionKind) -> bool {
    matches!(
        kind,
        SelectedInstructionKind::ShiftLeftI64Immediate { shift }
            | SelectedInstructionKind::ShiftRightU64Immediate { shift }
            | SelectedInstructionKind::ShiftRightI64Immediate { shift }
            if *shift < 64
    )
}

fn successor_is_plain(succ: &selected_instructions::SelectedSuccessor) -> bool {
    succ.structural_case.as_ref().is_none_or(|case| {
        case.cleanup_actions.is_empty()
            && case
                .payloads
                .iter()
                .all(|p| matches!(p.transport, SelectedCasePayloadTransport::Unused))
    }) && succ
        .structural_bindings
        .iter()
        .all(|sb| matches!(sb.transport, SelectedStructuralTransport::Unused))
}

fn work_units(work: &[operation_evidence::provenance::WorkSettlement]) -> u64 {
    work.iter().map(|s| s.units).sum()
}

fn bindings_all_unused(bindings: &[SelectedValueBinding]) -> bool {
    bindings
        .iter()
        .all(|b| b.transport == SelectedValueTransport::Unused)
}

fn count_non_copy(insts: &[SelectedInstruction]) -> usize {
    insts
        .iter()
        .filter(|i| !matches!(i.kind, SelectedInstructionKind::CopyI64))
        .count()
}

#[allow(clippy::too_many_arguments)]
fn arm_instructions_are_safe_with_limits(
    insts: &[SelectedInstruction],
    mem_access_insts: &HashSet<SelectedInstructionId>,
    vreg_info: &HashMap<VirtualRegisterId, (RegisterClassId, ScalarType)>,
    gpr64_class: RegisterClassId,
    clobberable_flag_units: Option<&[register_model::RegisterUnitId]>,
    max_insts: usize,
    max_non_copy: usize,
    local_flags_defined: &mut bool,
) -> bool {
    if insts.len() > max_insts || count_non_copy(insts) > max_non_copy {
        return false;
    }
    for inst in insts {
        if mem_access_insts.contains(&inst.id)
            || (!inst.provenance.obligations.is_empty()
                && !is_unconditionally_total_imm_shift(&inst.kind))
        {
            return false;
        }
        if is_pure_flag_setter(inst) {
            let Some(flags) = clobberable_flag_units else {
                return false;
            };
            if !inst.implicit_uses.is_empty()
                || inst.implicit_defs.is_empty()
                || !inst.implicit_defs.iter().all(|u| flags.contains(u))
                || !inst.clobbers.iter().all(|u| flags.contains(u))
            {
                return false;
            }
            for op in &inst.operands {
                if op.fixed_view.is_some()
                    || op.tied_to.is_some()
                    || op.access != RegisterOperandAccess::Use
                    || vreg_info
                        .get(&op.virtual_register)
                        .is_none_or(|&(class, _)| class != gpr64_class)
                {
                    return false;
                }
            }
            *local_flags_defined = true;
            continue;
        }
        if is_pure_flag_consumer(&inst.kind) {
            let Some(flags) = clobberable_flag_units else {
                return false;
            };
            if !*local_flags_defined
                || inst.implicit_uses.is_empty()
                || !inst.implicit_uses.iter().all(|u| flags.contains(u))
                || !inst.implicit_defs.is_empty()
                || !inst.clobbers.iter().all(|u| flags.contains(u))
            {
                return false;
            }
            let mut def_count = 0usize;
            for op in &inst.operands {
                if op.fixed_view.is_some() || op.tied_to.is_some() {
                    return false;
                }
                match op.access {
                    RegisterOperandAccess::Def => {
                        def_count += 1;
                        if vreg_info
                            .get(&op.virtual_register)
                            .is_none_or(|&(class, _)| class != gpr64_class)
                        {
                            return false;
                        }
                    }
                    RegisterOperandAccess::Use => {
                        if vreg_info
                            .get(&op.virtual_register)
                            .is_none_or(|&(class, _)| class != gpr64_class)
                        {
                            return false;
                        }
                    }
                    RegisterOperandAccess::UseDef => return false,
                }
            }
            if def_count != 1 {
                return false;
            }
            if !inst.clobbers.is_empty() {
                *local_flags_defined = false;
            }
            continue;
        }
        if !is_if_convert_pure_kind(&inst.kind) {
            return false;
        }
        let clobbers_ok = inst.clobbers.is_empty()
            || clobberable_flag_units
                .is_some_and(|flags| inst.clobbers.iter().all(|unit| flags.contains(unit)));
        if !inst.implicit_uses.is_empty() || !inst.implicit_defs.is_empty() || !clobbers_ok {
            return false;
        }
        let mut def_count = 0usize;
        for op in &inst.operands {
            if op.fixed_view.is_some() || op.tied_to.is_some() {
                return false;
            }
            match op.access {
                RegisterOperandAccess::Def => {
                    def_count += 1;
                    if vreg_info
                        .get(&op.virtual_register)
                        .is_none_or(|&(class, _)| class != gpr64_class)
                    {
                        return false;
                    }
                }
                RegisterOperandAccess::Use => {}
                RegisterOperandAccess::UseDef => return false,
            }
        }
        if def_count != 1 {
            return false;
        }
        if !inst.clobbers.is_empty() {
            *local_flags_defined = false;
        }
    }
    true
}

fn arm_instructions_are_safe(
    insts: &[SelectedInstruction],
    mem_access_insts: &HashSet<SelectedInstructionId>,
    vreg_info: &HashMap<VirtualRegisterId, (RegisterClassId, ScalarType)>,
    gpr64_class: RegisterClassId,
    clobberable_flag_units: Option<&[register_model::RegisterUnitId]>,
) -> bool {
    let mut local_flags_defined = false;
    arm_instructions_are_safe_with_limits(
        insts,
        mem_access_insts,
        vreg_info,
        gpr64_class,
        clobberable_flag_units,
        MAX_PER_ARM_INSTS,
        MAX_PER_ARM_NON_COPY,
        &mut local_flags_defined,
    )
}

fn collect_arm_mdefs(
    insts: &[SelectedInstruction],
    multi_def_vregs: &HashSet<VirtualRegisterId>,
) -> BTreeSet<VirtualRegisterId> {
    let mut out = BTreeSet::new();
    for inst in insts {
        for op in &inst.operands {
            if op.access == RegisterOperandAccess::Def
                && multi_def_vregs.contains(&op.virtual_register)
            {
                out.insert(op.virtual_register);
            }
        }
    }
    out
}

fn origin_instruction(origin: VirtualRegisterOrigin) -> Option<SelectedInstructionId> {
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

fn rehome_origin_instruction(
    origin: &mut VirtualRegisterOrigin,
    new_instruction: SelectedInstructionId,
    new_operand: u16,
) {
    match origin {
        VirtualRegisterOrigin::InstructionScratch {
            instruction,
            operand,
        } => {
            *instruction = new_instruction;
            *operand = new_operand;
        }
        VirtualRegisterOrigin::StructuralObservation { instruction, .. }
        | VirtualRegisterOrigin::ScalarAbiAddress { instruction, .. }
        | VirtualRegisterOrigin::SpillAddress { instruction, .. }
        | VirtualRegisterOrigin::AbiTransport { instruction, .. }
        | VirtualRegisterOrigin::InstructionResult { instruction, .. } => {
            *instruction = new_instruction;
        }
        VirtualRegisterOrigin::ActivationOwner
        | VirtualRegisterOrigin::EntryParameter { .. }
        | VirtualRegisterOrigin::StructuralParameter { .. }
        | VirtualRegisterOrigin::BlockParameter { .. } => {}
    }
}

/// Rewrites an arm's instructions so that any definition of a shared multi-def
/// destination `d` in `shared_mdefs` writes into a fresh temporary vreg instead
/// (or elides a pure `CopyI64(src -> d)` directly to `src`), returning the
/// rewritten instructions and a map `d -> final_arm_vreg`.
#[allow(clippy::too_many_arguments)]
fn lower_arm_shared_defs(
    insts: Vec<SelectedInstruction>,
    shared_mdefs: &BTreeSet<VirtualRegisterId>,
    vreg_info: &HashMap<VirtualRegisterId, (RegisterClassId, ScalarType)>,
    origin_vregs_by_inst: &HashMap<SelectedInstructionId, Vec<VirtualRegisterId>>,
    gpr64_class: RegisterClassId,
    next_vreg_id: &mut u32,
    new_vregs: &mut Vec<VirtualRegister>,
    elided_inst_ids: &mut HashSet<SelectedInstructionId>,
    merged_prov: &mut SelectedInstructionProvenance,
) -> (
    Vec<SelectedInstruction>,
    HashMap<VirtualRegisterId, VirtualRegisterId>,
) {
    let mut remap: HashMap<VirtualRegisterId, VirtualRegisterId> = HashMap::new();
    let mut out = Vec::with_capacity(insts.len());

    for mut inst in insts {
        // Rewrite Uses through the arm's current local remap.
        for op in &mut inst.operands {
            if op.access == RegisterOperandAccess::Use
                && let Some(&mapped) = remap.get(&op.virtual_register)
            {
                op.virtual_register = mapped;
            }
        }
        let def_pos = inst
            .operands
            .iter()
            .position(|op| op.access == RegisterOperandAccess::Def);
        if let Some(dp) = def_pos {
            let def_vreg = inst.operands[dp].virtual_register;
            if shared_mdefs.contains(&def_vreg) {
                // Pure `CopyI64(src -> def_vreg)` just binds `def_vreg -> src` with 0 instructions,
                // provided `src != def_vreg` (so the caller is guaranteed to emit a surviving
                // defining instruction for `def_vreg`) and no other virtual register's origin
                // depends on this instruction id.
                let other_origin_depends = origin_vregs_by_inst
                    .get(&inst.id)
                    .is_some_and(|regs| regs.iter().any(|&r| r != def_vreg));
                if matches!(inst.kind, SelectedInstructionKind::CopyI64)
                    && inst.operands.len() == 2
                    && inst.operands[0].access == RegisterOperandAccess::Use
                    && inst.operands[0].virtual_register != def_vreg
                    && !other_origin_depends
                {
                    let src = inst.operands[0].virtual_register;
                    elided_inst_ids.insert(inst.id);
                    merge_provenance_data(merged_prov, inst.provenance);
                    remap.insert(def_vreg, src);
                    continue;
                }
                let fresh = VirtualRegisterId(*next_vreg_id);
                *next_vreg_id += 1;
                let scalar_type = vreg_info
                    .get(&def_vreg)
                    .map(|&(_, ty)| ty)
                    .expect("shared mdef vreg must exist");
                new_vregs.push(VirtualRegister {
                    id: fresh,
                    scalar_type,
                    class: gpr64_class,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: inst.id,
                        operand: inst.operands[dp].operand,
                    },
                    entry_fixed_view: None,
                    definition_site: None,
                });
                inst.operands[dp].virtual_register = fresh;
                // `inst` no longer defines `def_vreg`, so if `def_vreg`'s origin
                // pointed here, rehome it to the replacement `SelectI64`/`CopyI64`.
                elided_inst_ids.insert(inst.id);
                remap.insert(def_vreg, fresh);
            }
        }
        out.push(inst);
    }

    (out, remap)
}

fn merge_provenance_data(
    dst: &mut SelectedInstructionProvenance,
    src: SelectedInstructionProvenance,
) {
    let src = src.into_data();
    if src.is_empty() {
        return;
    }
    let mut dst_data = std::mem::take(dst).into_data();
    for op in src.operations {
        if !dst_data.operations.contains(&op) {
            dst_data.operations.push(op);
        }
    }
    for val in src.values {
        if !dst_data.values.contains(&val) {
            dst_data.values.push(val);
        }
    }
    for obl in src.obligations {
        if !dst_data.obligations.contains(&obl) {
            dst_data.obligations.push(obl);
        }
    }
    for work in src.work {
        if !dst_data.work.iter().any(|w| w.site == work.site) {
            dst_data.work.push(work);
        }
    }
    for edge in src.edges {
        if !dst_data.edges.contains(&edge) {
            dst_data.edges.push(edge);
        }
    }
    dst_data.edges.sort();
    dst_data.edges.dedup();
    *dst = SelectedInstructionProvenance::from_data(dst_data);
}

fn extract_conditional_branch(
    terminator: &SelectedTerminator,
) -> Option<(
    &SelectedInstruction,
    SelectI64Condition,
    &selected_instructions::SelectedSuccessor,
    &selected_instructions::SelectedSuccessor,
    Option<VirtualRegisterId>,
)> {
    match terminator {
        SelectedTerminator::ConditionalBranch {
            instruction,
            when_nonzero,
            when_zero,
        } if instruction.kind == SelectedInstructionKind::ConditionalBranchNonZero => Some((
            instruction,
            SelectI64Condition::NotEqual,
            when_nonzero,
            when_zero,
            None,
        )),
        SelectedTerminator::ConditionalBranch {
            instruction,
            when_nonzero,
            when_zero,
        } if instruction.kind == SelectedInstructionKind::BranchIfNonZeroI64
            && instruction.operands.len() == 1
            && instruction.operands[0].access == RegisterOperandAccess::Use
            && instruction.operands[0].fixed_view.is_none()
            && instruction.operands[0].tied_to.is_none() =>
        {
            Some((
                instruction,
                SelectI64Condition::NotEqual,
                when_nonzero,
                when_zero,
                Some(instruction.operands[0].virtual_register),
            ))
        }
        SelectedTerminator::ConditionalBranchZero {
            instruction,
            when_zero,
            when_nonzero,
        } if instruction.kind == SelectedInstructionKind::ConditionalBranchZero => Some((
            instruction,
            SelectI64Condition::Equal,
            when_zero,
            when_nonzero,
            None,
        )),
        SelectedTerminator::ConditionalBranchZero {
            instruction,
            when_zero,
            when_nonzero,
        } if instruction.kind == SelectedInstructionKind::BranchIfZeroI64
            && instruction.operands.len() == 1
            && instruction.operands[0].access == RegisterOperandAccess::Use
            && instruction.operands[0].fixed_view.is_none()
            && instruction.operands[0].tied_to.is_none() =>
        {
            Some((
                instruction,
                SelectI64Condition::Equal,
                when_zero,
                when_nonzero,
                Some(instruction.operands[0].virtual_register),
            ))
        }
        SelectedTerminator::ConditionalBranchU64LessThan {
            instruction,
            when_less,
            when_not_less,
        } => Some((
            instruction,
            SelectI64Condition::U64LessThan,
            when_less,
            when_not_less,
            None,
        )),
        SelectedTerminator::ConditionalBranchI64LessThan {
            instruction,
            when_less,
            when_not_less,
        } => Some((
            instruction,
            SelectI64Condition::I64LessThan,
            when_less,
            when_not_less,
            None,
        )),
        SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
            instruction,
            when_not_less,
            when_less,
        } => Some((
            instruction,
            SelectI64Condition::U64GreaterOrEqual,
            when_not_less,
            when_less,
            None,
        )),
        SelectedTerminator::ConditionalBranchI64GreaterOrEqual {
            instruction,
            when_not_less,
            when_less,
        } => Some((
            instruction,
            SelectI64Condition::I64GreaterOrEqual,
            when_not_less,
            when_less,
            None,
        )),
        _ => None,
    }
}

fn replace_vreg_uses(
    function: &mut SelectedFunction,
    subst: &HashMap<VirtualRegisterId, VirtualRegisterId>,
    next_value_id: &mut u64,
) {
    if subst.is_empty() {
        return;
    }
    let resolve = |mut v: VirtualRegisterId| -> VirtualRegisterId {
        for _ in 0..8 {
            if let Some(&next) = subst.get(&v) {
                v = next;
            } else {
                break;
            }
        }
        v
    };
    let mut sv_by_vreg: HashMap<VirtualRegisterId, ValueId> = HashMap::new();
    for r in &mut function.virtual_registers {
        match r.origin {
            VirtualRegisterOrigin::EntryParameter { source_value, .. }
            | VirtualRegisterOrigin::BlockParameter { source_value, .. }
            | VirtualRegisterOrigin::InstructionResult { source_value, .. } => {
                sv_by_vreg.insert(r.id, source_value);
            }
            VirtualRegisterOrigin::InstructionScratch { instruction, .. }
                if subst.values().any(|&v| resolve(v) == r.id) =>
            {
                let sv = alloc_value_id(next_value_id);
                r.origin = VirtualRegisterOrigin::InstructionResult {
                    instruction,
                    source_value: sv,
                };
                sv_by_vreg.insert(r.id, sv);
            }
            _ => {}
        }
    }
    let rewrite_succ = |succ: &mut selected_instructions::SelectedSuccessor| {
        for binding in &mut succ.bindings {
            if let SelectedValueTransport::Registers { argument, .. } = &mut binding.transport {
                let resolved = resolve(*argument);
                if resolved != *argument {
                    *argument = resolved;
                    if let Some(&sv) = sv_by_vreg.get(&resolved) {
                        binding.semantic.argument = sv;
                    }
                }
            }
        }
        for sb in &mut succ.structural_bindings {
            match &mut sb.transport {
                selected_instructions::SelectedStructuralTransport::Address {
                    base: selected_instructions::SelectedAddressBase::Register(r),
                    ..
                }
                | selected_instructions::SelectedStructuralTransport::ScalarReference {
                    base: selected_instructions::SelectedAddressBase::Register(r),
                    ..
                }
                | selected_instructions::SelectedStructuralTransport::WholeValue {
                    argument: r,
                    ..
                } => {
                    *r = resolve(*r);
                }
                _ => {}
            }
        }
        if let Some(case) = &mut succ.structural_case {
            if let selected_instructions::SelectedCaseDispatchSource::Borrowed { pointer, .. } =
                &mut case.source
            {
                *pointer = resolve(*pointer);
            }
            for payload in &mut case.payloads {
                if let selected_instructions::SelectedCasePayloadTransport::Registers {
                    argument,
                    ..
                } = &mut payload.transport
                {
                    *argument = resolve(*argument);
                }
            }
        }
    };
    for block in function.blocks.iter_mut() {
        for inst in &mut block.instructions {
            for op in &mut inst.operands {
                if !matches!(op.access, RegisterOperandAccess::Def) {
                    op.virtual_register = resolve(op.virtual_register);
                }
            }
        }
        match &mut block.terminator {
            SelectedTerminator::EliminateEmpty { instruction, .. }
            | SelectedTerminator::InvokeNoNormal { instruction, .. }
            | SelectedTerminator::OperationInvokeNoNormal { instruction, .. }
            | SelectedTerminator::OperationTrap { instruction, .. }
            | SelectedTerminator::Crash { instruction, .. }
            | SelectedTerminator::PrivilegeExit { instruction, .. }
            | SelectedTerminator::HostedExitProcess { instruction, .. }
            | SelectedTerminator::Return { instruction, .. }
            | SelectedTerminator::TailCall { instruction, .. } => {
                for op in &mut instruction.operands {
                    if !matches!(op.access, RegisterOperandAccess::Def) {
                        op.virtual_register = resolve(op.virtual_register);
                    }
                }
            }
            SelectedTerminator::Jump {
                instruction,
                successor,
            } => {
                for op in &mut instruction.operands {
                    if !matches!(op.access, RegisterOperandAccess::Def) {
                        op.virtual_register = resolve(op.virtual_register);
                    }
                }
                rewrite_succ(successor);
            }
            SelectedTerminator::ConditionalBranch {
                instruction,
                when_nonzero: s1,
                when_zero: s2,
            }
            | SelectedTerminator::ConditionalBranchZero {
                instruction,
                when_zero: s1,
                when_nonzero: s2,
            }
            | SelectedTerminator::ConditionalBranchU64LessThan {
                instruction,
                when_less: s1,
                when_not_less: s2,
            }
            | SelectedTerminator::ConditionalBranchI64LessThan {
                instruction,
                when_less: s1,
                when_not_less: s2,
            }
            | SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
                instruction,
                when_not_less: s1,
                when_less: s2,
            }
            | SelectedTerminator::ConditionalBranchI64GreaterOrEqual {
                instruction,
                when_not_less: s1,
                when_less: s2,
            } => {
                for op in &mut instruction.operands {
                    if !matches!(op.access, RegisterOperandAccess::Def) {
                        op.virtual_register = resolve(op.virtual_register);
                    }
                }
                rewrite_succ(s1);
                rewrite_succ(s2);
            }
        }
    }
}

const MAX_ARM_CHAIN_LEN: usize = 4;

/// Follows a linear chain of up to `MAX_ARM_CHAIN_LEN` single-predecessor
/// `Jump` blocks starting from `start_edge`, stopping at the first block that
/// cannot be absorbed into the arm (such as the `Join` block, which has
/// `pred_counts >= 2`). Returns the landed block index, the incoming
/// `SelectedSuccessor` edge into that landed block, and the ordered list of
/// absorbed arm blocks (which are exclusively reachable along this arm and
/// removed on conversion).
#[allow(clippy::too_many_arguments)]
fn follow_arm_chain<'a>(
    start_edge: &'a selected_instructions::SelectedSuccessor,
    header_idx: usize,
    entry_idx: usize,
    blocks: &'a selected_instructions::SelectedBlocks,
    index_by_id: &HashMap<SelectedBlockId, usize>,
    pred_counts: &[usize],
    block_has_params: &HashSet<SelectedBlockId>,
    removed: &[bool],
    touched: &[bool],
) -> Option<(
    usize,
    &'a selected_instructions::SelectedSuccessor,
    Vec<usize>,
)> {
    let mut cur_edge = start_edge;
    let mut cur_idx = *index_by_id.get(&cur_edge.block)?;
    let mut chain = Vec::new();
    for _ in 0..MAX_ARM_CHAIN_LEN {
        if cur_idx == entry_idx
            || cur_idx == header_idx
            || removed[cur_idx]
            || touched[cur_idx]
            || pred_counts[cur_idx] != 1
            || !bindings_all_unused(&cur_edge.bindings)
            || block_has_params.contains(&blocks[cur_idx].id)
            || chain.contains(&cur_idx)
        {
            break;
        }
        let SelectedTerminator::Jump {
            instruction,
            successor,
        } = &blocks[cur_idx].terminator
        else {
            break;
        };
        if !instruction.provenance.obligations.is_empty() || !successor_is_plain(successor) {
            break;
        }
        let Some(&next_idx) = index_by_id.get(&successor.block) else {
            break;
        };
        if next_idx == cur_idx {
            break;
        }
        chain.push(cur_idx);
        cur_edge = successor;
        cur_idx = next_idx;
    }
    Some((cur_idx, cur_edge, chain))
}

/// Runs one pass of diamond/triangle if-conversion to `SelectI64`.
/// Returns `true` if at least one conditional branch was converted.
pub(super) fn if_convert_diamonds(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    gpr64_class: RegisterClassId,
) -> bool {
    let Some(select_key) = keys.select_i64 else {
        return false;
    };
    let Some(select_row) = environment.constraint(select_key) else {
        return false;
    };
    let Some(jump_row) = environment.constraint(keys.jump) else {
        return false;
    };
    if select_row.operands.len() != 3 || select_row.operands[2].class != gpr64_class {
        return false;
    }
    let nzcv_units = select_row.implicit_uses.clone();
    let cmp0_row = environment.constraint(keys.compare_i64_zero).filter(|row| {
        row.operands.len() == 1
            && row.operands[0].class == gpr64_class
            && row.operands[0].fixed_view.is_none()
            && row.operands[0].tied_to.is_none()
            && nzcv_units.iter().all(|u| row.implicit_defs.contains(u))
    });
    let jump_implicit_uses = jump_row.implicit_uses.clone();
    let jump_implicit_defs = jump_row.implicit_defs.clone();
    let jump_clobbers = jump_row.clobbers.clone();
    if function.blocks.len() < 3 {
        return false;
    }

    let entry_idx = function.block_index(function.entry_block).unwrap_or(0);
    let index_by_id: HashMap<SelectedBlockId, usize> = function
        .blocks
        .iter()
        .enumerate()
        .map(|(i, b)| (b.id, i))
        .collect();
    let mut pred_counts = vec![0usize; function.blocks.len()];
    for block in function.blocks.iter() {
        for succ in terminator_successors(&block.terminator) {
            if let Some(&dst) = index_by_id.get(&succ.block) {
                pred_counts[dst] += 1;
            }
        }
    }

    let vreg_info: HashMap<VirtualRegisterId, (RegisterClassId, ScalarType)> = function
        .virtual_registers
        .iter()
        .map(|r| (r.id, (r.class, r.scalar_type)))
        .collect();
    let mut block_has_params: HashSet<SelectedBlockId> = HashSet::new();
    let mut origin_vregs_by_inst: HashMap<SelectedInstructionId, Vec<VirtualRegisterId>> =
        HashMap::new();
    for r in &function.virtual_registers {
        if let VirtualRegisterOrigin::BlockParameter { block, .. } = r.origin {
            block_has_params.insert(block);
        }
        if let Some(inst_id) = origin_instruction(r.origin) {
            origin_vregs_by_inst.entry(inst_id).or_default().push(r.id);
        }
    }
    let use_counts = cleanup::collect_vreg_use_counts(function);
    let mem_access_insts: HashSet<SelectedInstructionId> = function
        .memory_accesses
        .iter()
        .map(|a| a.instruction)
        .collect();
    let multi_def_vregs = collect_multi_def_vregs(function);

    let mut next_inst_id = function
        .blocks
        .iter()
        .flat_map(|b| {
            b.instructions
                .iter()
                .map(|i| i.id.0)
                .chain(std::iter::once(terminator_instruction(&b.terminator).id.0))
        })
        .max()
        .unwrap_or(0)
        .saturating_add(1);
    let mut next_vreg_id = function
        .virtual_registers
        .iter()
        .map(|v| v.id.0)
        .max()
        .unwrap_or(0)
        .saturating_add(1);
    let mut next_value_id = max_used_value_id(function).saturating_add(1);

    let mut removed = vec![false; function.blocks.len()];
    let mut touched = vec![false; function.blocks.len()];
    let mut param_subst: HashMap<VirtualRegisterId, VirtualRegisterId> = HashMap::new();
    let mut changed = false;

    for header_idx in 0..function.blocks.len() {
        if removed[header_idx] || touched[header_idx] {
            continue;
        }
        let Some((branch_inst, cond, taken, fallthrough, zero_cmp_vreg)) =
            extract_conditional_branch(&function.blocks[header_idx].terminator)
        else {
            continue;
        };
        let cond_flags_ok = match zero_cmp_vreg {
            None => nzcv_units
                .iter()
                .all(|u| branch_inst.implicit_uses.contains(u)),
            Some(cond_vreg) => {
                cmp0_row.is_some()
                    && vreg_info
                        .get(&cond_vreg)
                        .is_some_and(|&(class, _)| class == gpr64_class)
            }
        };
        if !cond_flags_ok
            || !branch_inst.provenance.obligations.is_empty()
            || !successor_is_plain(taken)
            || !successor_is_plain(fallthrough)
        {
            continue;
        }
        let Some((join_idx, then_join_succ, then_blocks)) = follow_arm_chain(
            taken,
            header_idx,
            entry_idx,
            &function.blocks,
            &index_by_id,
            &pred_counts,
            &block_has_params,
            &removed,
            &touched,
        ) else {
            continue;
        };
        let Some((else_join_idx, else_join_succ, else_blocks)) = follow_arm_chain(
            fallthrough,
            header_idx,
            entry_idx,
            &function.blocks,
            &index_by_id,
            &pred_counts,
            &block_has_params,
            &removed,
            &touched,
        ) else {
            continue;
        };
        if join_idx != else_join_idx {
            // Return-diamond if-conversion: both arms terminate in distinct
            // single-predecessor `Return` blocks with compatible GPR return
            // contracts (e.g., short-circuit boolean predicates `b == c1 || b == c2`).
            if join_idx == entry_idx
                || else_join_idx == entry_idx
                || join_idx == header_idx
                || else_join_idx == header_idx
                || removed[join_idx]
                || removed[else_join_idx]
                || touched[join_idx]
                || touched[else_join_idx]
                || pred_counts[join_idx] != 1
                || pred_counts[else_join_idx] != 1
                || then_blocks.contains(&join_idx)
                || then_blocks.contains(&else_join_idx)
                || else_blocks.contains(&join_idx)
                || else_blocks.contains(&else_join_idx)
                || then_blocks.iter().any(|b| else_blocks.contains(b))
                || block_has_params.contains(&function.blocks[join_idx].id)
                || block_has_params.contains(&function.blocks[else_join_idx].id)
                || !bindings_all_unused(&then_join_succ.bindings)
                || !bindings_all_unused(&else_join_succ.bindings)
            {
                continue;
            }
            let (
                SelectedTerminator::Return {
                    instruction: ret_t_ref,
                    psi_return_edge: ret_t_edge,
                },
                SelectedTerminator::Return {
                    instruction: ret_e_ref,
                    ..
                },
            ) = (
                &function.blocks[join_idx].terminator,
                &function.blocks[else_join_idx].terminator,
            )
            else {
                continue;
            };
            if ret_t_ref.kind != ret_e_ref.kind
                || ret_t_ref.constraint != ret_e_ref.constraint
                || ret_t_ref.implicit_uses != ret_e_ref.implicit_uses
                || ret_t_ref.implicit_defs != ret_e_ref.implicit_defs
                || ret_t_ref.clobbers != ret_e_ref.clobbers
                || ret_t_ref.operands.len() != ret_e_ref.operands.len()
                || ret_t_ref.operands.len() > 1
                || !ret_t_ref.provenance.obligations.is_empty()
                || !ret_e_ref.provenance.obligations.is_empty()
            {
                continue;
            }
            let ret_val_pair: Option<(VirtualRegisterId, VirtualRegisterId, ScalarType)> =
                if ret_t_ref.operands.len() == 1 {
                    let op_t = &ret_t_ref.operands[0];
                    let op_e = &ret_e_ref.operands[0];
                    if op_t.access != RegisterOperandAccess::Use
                        || op_e.access != RegisterOperandAccess::Use
                        || op_t.class != gpr64_class
                        || op_e.class != gpr64_class
                        || op_t.fixed_view != op_e.fixed_view
                        || op_t.tied_to.is_some()
                        || op_e.tied_to.is_some()
                    {
                        continue;
                    }
                    let Some(&(c_t, ty_t)) = vreg_info.get(&op_t.virtual_register) else {
                        continue;
                    };
                    let Some(&(c_e, ty_e)) = vreg_info.get(&op_e.virtual_register) else {
                        continue;
                    };
                    if c_t != gpr64_class || c_e != gpr64_class || ty_t != ty_e {
                        continue;
                    }
                    Some((op_t.virtual_register, op_e.virtual_register, ty_t))
                } else {
                    None
                };

            let mut full_then = then_blocks;
            full_then.push(join_idx);
            let mut full_else = else_blocks;
            full_else.push(else_join_idx);

            let then_inst_total: usize = full_then
                .iter()
                .map(|&idx| function.blocks[idx].instructions.len())
                .sum();
            let else_inst_total: usize = full_else
                .iter()
                .map(|&idx| function.blocks[idx].instructions.len())
                .sum();
            let then_nc: usize = full_then
                .iter()
                .map(|&idx| count_non_copy(&function.blocks[idx].instructions))
                .sum();
            let else_nc: usize = full_else
                .iter()
                .map(|&idx| count_non_copy(&function.blocks[idx].instructions))
                .sum();
            let budget_ok = then_inst_total <= MAX_RETURN_PER_ARM_INSTS
                && else_inst_total <= MAX_RETURN_PER_ARM_INSTS
                && then_nc <= MAX_RETURN_PER_ARM_NON_COPY
                && else_nc <= MAX_RETURN_PER_ARM_NON_COPY
                && (then_nc + else_nc <= MAX_TOTAL_NON_COPY
                    || (then_nc.min(else_nc) <= 2
                        && then_nc + else_nc <= MAX_RETURN_TOTAL_NON_COPY));
            if !budget_ok {
                continue;
            }

            let can_clobber_flags = zero_cmp_vreg.is_some()
                || function.blocks[header_idx]
                    .instructions
                    .last()
                    .is_some_and(|inst| {
                        is_pure_flag_setter(inst)
                            && nzcv_units.iter().all(|u| inst.implicit_defs.contains(u))
                    });
            let clobberable_flag_units = can_clobber_flags.then_some(nzcv_units.as_slice());

            let arm_chain_safe = |arm_blocks: &[usize]| -> bool {
                let mut local_flags = false;
                arm_blocks.iter().all(|&idx| {
                    arm_instructions_are_safe_with_limits(
                        &function.blocks[idx].instructions,
                        &mem_access_insts,
                        &vreg_info,
                        gpr64_class,
                        clobberable_flag_units,
                        MAX_RETURN_PER_ARM_INSTS,
                        MAX_RETURN_PER_ARM_NON_COPY,
                        &mut local_flags,
                    )
                })
            };
            if !arm_chain_safe(&full_then) || !arm_chain_safe(&full_else) {
                continue;
            }

            // Require single-def SSA inside return arms so no live multi-def
            // register or VirtualRegisterOrigin can be disturbed.
            let any_mdef = full_then.iter().chain(full_else.iter()).any(|&idx| {
                !collect_arm_mdefs(&function.blocks[idx].instructions, &multi_def_vregs).is_empty()
            });
            if any_mdef {
                continue;
            }

            let mut ret_inst = ret_t_ref.clone();
            let ret_edge = *ret_t_edge;
            let mut ret_e_data = ret_e_ref.provenance.clone().into_data();
            // Keep only the `then` path's work settlements (verified equal to `else`)
            // so total settled work is never doubled.
            ret_e_data.work.clear();
            let mut merged_prov = branch_inst.provenance.clone();
            for &idx in &full_then[..full_then.len() - 1] {
                if let SelectedTerminator::Jump {
                    instruction,
                    successor,
                } = &function.blocks[idx].terminator
                {
                    merge_provenance_data(&mut merged_prov, instruction.provenance.clone());
                    if !successor.work.is_empty() {
                        let mut data = std::mem::take(&mut merged_prov).into_data();
                        if let Some(edge) = successor.psi_edge
                            && !data.edges.contains(&edge)
                        {
                            data.edges.push(edge);
                        }
                        for w in &successor.work {
                            if !data.work.iter().any(|existing| existing.site == w.site) {
                                data.work.push(*w);
                            }
                        }
                        data.edges.sort();
                        data.edges.dedup();
                        merged_prov = SelectedInstructionProvenance::from_data(data);
                    }
                }
            }
            if !taken.work.is_empty() {
                let mut data = std::mem::take(&mut merged_prov).into_data();
                if let Some(edge) = taken.psi_edge
                    && !data.edges.contains(&edge)
                {
                    data.edges.push(edge);
                }
                for w in &taken.work {
                    if !data.work.iter().any(|existing| existing.site == w.site) {
                        data.work.push(*w);
                    }
                }
                data.edges.sort();
                data.edges.dedup();
                merged_prov = SelectedInstructionProvenance::from_data(data);
            }
            for &idx in &full_else[..full_else.len() - 1] {
                if let SelectedTerminator::Jump { instruction, .. } =
                    &function.blocks[idx].terminator
                {
                    let mut else_data = instruction.provenance.clone().into_data();
                    else_data.work.clear();
                    merge_provenance_data(
                        &mut merged_prov,
                        SelectedInstructionProvenance::from_data(else_data),
                    );
                }
            }
            merge_provenance_data(
                &mut merged_prov,
                SelectedInstructionProvenance::from_data(ret_e_data),
            );
            merge_provenance_data(&mut ret_inst.provenance, merged_prov);

            let mut moved_then = Vec::with_capacity(then_inst_total);
            for &idx in &full_then {
                moved_then.extend(std::mem::take(&mut function.blocks[idx].instructions));
            }
            let mut moved_else = Vec::with_capacity(else_inst_total);
            for &idx in &full_else {
                moved_else.extend(std::mem::take(&mut function.blocks[idx].instructions));
            }

            let mut select_insts = Vec::new();
            if let Some((true_arg, false_arg, scalar_type)) = ret_val_pair {
                if true_arg == false_arg {
                    ret_inst.operands[0].virtual_register = true_arg;
                } else {
                    let sel_inst_id = SelectedInstructionId(next_inst_id);
                    next_inst_id += 1;
                    let sel_vreg = VirtualRegisterId(next_vreg_id);
                    next_vreg_id += 1;
                    function.virtual_registers.push(VirtualRegister {
                        id: sel_vreg,
                        scalar_type,
                        class: gpr64_class,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: sel_inst_id,
                            operand: 2,
                        },
                        entry_fixed_view: None,
                        definition_site: None,
                    });
                    select_insts.push(SelectedInstruction {
                        id: sel_inst_id,
                        kind: SelectedInstructionKind::SelectI64 { condition: cond },
                        constraint: select_key,
                        operands: vec![
                            SelectedOperand {
                                operand: 0,
                                virtual_register: true_arg,
                                access: RegisterOperandAccess::Use,
                                class: gpr64_class,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                            SelectedOperand {
                                operand: 1,
                                virtual_register: false_arg,
                                access: RegisterOperandAccess::Use,
                                class: gpr64_class,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                            SelectedOperand {
                                operand: 2,
                                virtual_register: sel_vreg,
                                access: RegisterOperandAccess::Def,
                                class: gpr64_class,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                        ],
                        implicit_uses: nzcv_units.clone(),
                        implicit_defs: Vec::new(),
                        clobbers: Vec::new(),
                        provenance: SelectedInstructionProvenance::default(),
                    });
                    ret_inst.operands[0].virtual_register = sel_vreg;
                }
            }

            let header = &mut function.blocks[header_idx];
            if let Some(cond_vreg) = zero_cmp_vreg {
                header.instructions.extend(moved_then);
                header.instructions.extend(moved_else);
                if !select_insts.is_empty() {
                    let cmp0 = cmp0_row.expect("checked above");
                    let cmp_inst_id = SelectedInstructionId(next_inst_id);
                    next_inst_id += 1;
                    header.instructions.push(SelectedInstruction {
                        id: cmp_inst_id,
                        kind: SelectedInstructionKind::CompareI64Zero,
                        constraint: keys.compare_i64_zero,
                        operands: vec![SelectedOperand {
                            operand: 0,
                            virtual_register: cond_vreg,
                            access: RegisterOperandAccess::Use,
                            class: gpr64_class,
                            fixed_view: None,
                            tied_to: None,
                            early_clobber: false,
                        }],
                        implicit_uses: cmp0.implicit_uses.clone(),
                        implicit_defs: cmp0.implicit_defs.clone(),
                        clobbers: cmp0.clobbers.clone(),
                        provenance: SelectedInstructionProvenance::default(),
                    });
                }
                header.instructions.extend(select_insts);
            } else {
                let trailing_cmp = header
                    .instructions
                    .last()
                    .is_some_and(is_pure_flag_setter)
                    .then(|| header.instructions.pop().unwrap());
                header.instructions.extend(moved_then);
                header.instructions.extend(moved_else);
                if let Some(cmp_inst) = trailing_cmp {
                    header.instructions.push(cmp_inst);
                }
                header.instructions.extend(select_insts);
            }

            header.terminator = SelectedTerminator::Return {
                instruction: ret_inst,
                psi_return_edge: ret_edge,
            };
            for &idx in full_then.iter().chain(full_else.iter()) {
                removed[idx] = true;
                touched[idx] = true;
            }
            touched[header_idx] = true;
            changed = true;
            continue;
        }
        if join_idx == header_idx
            || removed[join_idx]
            || touched[join_idx]
            || (then_blocks.is_empty() && else_blocks.is_empty())
            || then_blocks.contains(&join_idx)
            || else_blocks.contains(&join_idx)
            || then_blocks.iter().any(|b| else_blocks.contains(b))
        {
            continue;
        }

        let join_id = function.blocks[join_idx].id;
        let join_psi_edge = then_join_succ
            .psi_edge
            .or(else_join_succ.psi_edge)
            .or(taken.psi_edge)
            .or(fallthrough.psi_edge);
        let join_edge_plan = match function.blocks[join_idx].origin {
            SelectedBlockOrigin::Source(_) if join_psi_edge.is_some() => {
                Some((SelectedSuccessorRole::Semantic, join_psi_edge))
            }
            SelectedBlockOrigin::EdgeTransfer {
                edge: owner,
                target,
            } if join_psi_edge == Some(owner)
                && target == then_join_succ.source_target
                && then_join_succ
                    .bindings
                    .iter()
                    .all(|b| b.transport == SelectedValueTransport::Unused)
                && else_join_succ
                    .bindings
                    .iter()
                    .all(|b| b.transport == SelectedValueTransport::Unused) =>
            {
                Some((SelectedSuccessorRole::Semantic, Some(owner)))
            }
            SelectedBlockOrigin::Operation { source, operation }
                if matches!(
                    function.blocks[header_idx].origin,
                    SelectedBlockOrigin::Source(_) | SelectedBlockOrigin::Operation { .. }
                ) && source == function.blocks[header_idx].source_block()
                    && source == then_join_succ.source_target
                    && then_join_succ.bindings.is_empty()
                    && else_join_succ.bindings.is_empty()
                    && then_join_succ.structural_bindings.is_empty()
                    && branch_inst.provenance.edges.is_empty()
                    && branch_inst.provenance.work.is_empty()
                    && then_blocks.iter().chain(else_blocks.iter()).all(|&idx| {
                        let term = terminator_instruction(&function.blocks[idx].terminator);
                        term.provenance.edges.is_empty()
                            && term.provenance.work.is_empty()
                            && function.blocks[idx].instructions.iter().all(|inst| {
                                !matches!(inst.kind, SelectedInstructionKind::CopyI64)
                                    || (inst.provenance.edges.is_empty()
                                        && inst.provenance.work.is_empty())
                            })
                    })
                    && (branch_inst.provenance.operations.contains(&operation)
                        || then_blocks.iter().chain(else_blocks.iter()).any(|&idx| {
                            terminator_instruction(&function.blocks[idx].terminator)
                                .provenance
                                .operations
                                .contains(&operation)
                        })) =>
            {
                Some((
                    SelectedSuccessorRole::OperationContinuation { operation },
                    None,
                ))
            }
            _ => None,
        };
        let Some((join_role, join_psi_edge)) = join_edge_plan else {
            continue;
        };

        let can_clobber_flags = zero_cmp_vreg.is_some()
            || function.blocks[header_idx]
                .instructions
                .last()
                .is_some_and(|inst| {
                    is_pure_flag_setter(inst)
                        && nzcv_units.iter().all(|u| inst.implicit_defs.contains(u))
                });
        let clobberable_flag_units = can_clobber_flags.then_some(nzcv_units.as_slice());

        // Check if both arms end with an identical-slot `Store64(Local(slot), off, val)`
        // that can be sunk past the join via `SelectI64(cond, t_val, e_val)`.
        let sunk_store64_ty: Option<ScalarType> = (|| {
            let &then_last = then_blocks.last()?;
            let &else_last = else_blocks.last()?;
            let st_t = function.blocks[then_last].instructions.last()?;
            let st_e = function.blocks[else_last].instructions.last()?;
            let (
                SelectedInstructionKind::Store64 {
                    slot: FrameStorageSlotId::Local(slot_t),
                    byte_offset: off_t,
                },
                SelectedInstructionKind::Store64 {
                    slot: FrameStorageSlotId::Local(slot_e),
                    byte_offset: off_e,
                },
            ) = (st_t.kind, st_e.kind)
            else {
                return None;
            };
            let scratch_ok = match (st_t.operands.len(), st_e.operands.len()) {
                (1, 1) => !origin_vregs_by_inst.contains_key(&st_e.id),
                (2, 2) => {
                    let s_t = &st_t.operands[1];
                    let s_e = &st_e.operands[1];
                    s_t.access == RegisterOperandAccess::Def
                        && s_e.access == RegisterOperandAccess::Def
                        && s_t.fixed_view.is_none()
                        && s_e.fixed_view.is_none()
                        && s_t.tied_to.is_none()
                        && s_e.tied_to.is_none()
                        && use_counts.get(s_t.virtual_register.0).copied().unwrap_or(0) == 0
                        && use_counts.get(s_e.virtual_register.0).copied().unwrap_or(0) == 0
                        && origin_vregs_by_inst
                            .get(&st_e.id)
                            .is_none_or(|regs| regs.iter().all(|&r| r == s_e.virtual_register))
                }
                _ => false,
            };
            if slot_t != slot_e
                || off_t != off_e
                || st_t.constraint != st_e.constraint
                || !scratch_ok
                || st_t.operands[0].access != RegisterOperandAccess::Use
                || st_e.operands[0].access != RegisterOperandAccess::Use
                || st_t.operands[0].fixed_view.is_some()
                || st_e.operands[0].fixed_view.is_some()
                || st_t.operands[0].tied_to.is_some()
                || st_e.operands[0].tied_to.is_some()
                || st_t.clobbers != st_e.clobbers
                || st_t.clobbers.iter().any(|u| !nzcv_units.contains(u))
                || !st_t.implicit_uses.is_empty()
                || !st_e.implicit_uses.is_empty()
                || !st_t.implicit_defs.is_empty()
                || !st_e.implicit_defs.is_empty()
                || !st_t.provenance.obligations.is_empty()
                || !st_e.provenance.obligations.is_empty()
            {
                return None;
            }
            let &(c_t, ty_t) = vreg_info.get(&st_t.operands[0].virtual_register)?;
            let &(c_e, ty_e) = vreg_info.get(&st_e.operands[0].virtual_register)?;
            if c_t != gpr64_class || c_e != gpr64_class || ty_t != ty_e {
                return None;
            }
            Some(ty_t)
        })();
        let has_sunk_store64 = sunk_store64_ty.is_some();
        let then_last_blk = then_blocks.last().copied();
        let else_last_blk = else_blocks.last().copied();
        let arm_slice = |idx: usize| -> &[SelectedInstruction] {
            let insts = &function.blocks[idx].instructions;
            if has_sunk_store64 && (Some(idx) == then_last_blk || Some(idx) == else_last_blk) {
                &insts[..insts.len() - 1]
            } else {
                insts.as_slice()
            }
        };

        let total_non_copy: usize = then_blocks
            .iter()
            .chain(else_blocks.iter())
            .map(|&idx| count_non_copy(arm_slice(idx)))
            .sum();
        if total_non_copy > MAX_TOTAL_NON_COPY
            || !then_blocks.iter().chain(else_blocks.iter()).all(|&idx| {
                arm_instructions_are_safe(
                    arm_slice(idx),
                    &mem_access_insts,
                    &vreg_info,
                    gpr64_class,
                    clobberable_flag_units,
                )
            })
        {
            continue;
        }

        // Check shared multi-def destinations across the two arms.
        let mut then_mdefs = BTreeSet::new();
        for &idx in &then_blocks {
            then_mdefs.extend(collect_arm_mdefs(arm_slice(idx), &multi_def_vregs));
        }
        let mut else_mdefs = BTreeSet::new();
        for &idx in &else_blocks {
            else_mdefs.extend(collect_arm_mdefs(arm_slice(idx), &multi_def_vregs));
        }
        let mut shared_mdefs = BTreeSet::new();
        shared_mdefs.extend(then_mdefs.iter().copied());
        shared_mdefs.extend(else_mdefs.iter().copied());
        let asymmetric_mdefs: Vec<VirtualRegisterId> = then_mdefs
            .symmetric_difference(&else_mdefs)
            .copied()
            .collect();
        if !asymmetric_mdefs.is_empty() {
            // Any multi-def written by only one arm must already be live before
            // the branch at `header_idx` so its pre-branch value is guaranteed
            // defined for the other path.
            let header_id = function.blocks[header_idx].id;
            let mut live_before_branch: HashSet<VirtualRegisterId> = function
                .virtual_registers
                .iter()
                .filter(|r| {
                    matches!(r.origin, VirtualRegisterOrigin::EntryParameter { .. })
                        || matches!(
                            r.origin,
                            VirtualRegisterOrigin::BlockParameter { block, .. }
                                if block == header_id || block == function.entry_block
                        )
                })
                .map(|r| r.id)
                .collect();
            for block_i in [header_idx, entry_idx] {
                for inst in &function.blocks[block_i].instructions {
                    for op in &inst.operands {
                        if op.access == RegisterOperandAccess::Def {
                            live_before_branch.insert(op.virtual_register);
                        }
                    }
                }
            }
            if !asymmetric_mdefs
                .iter()
                .all(|v| live_before_branch.contains(v))
            {
                continue;
            }
        }

        if then_join_succ.bindings.len() != else_join_succ.bindings.len() {
            continue;
        }

        let mut binding_selects: Vec<(
            usize,
            VirtualRegisterId,
            VirtualRegisterId,
            VirtualRegisterId,
            ScalarType,
        )> = Vec::new();
        let mut bindings_ok = true;
        for (bi, (tb, eb)) in then_join_succ
            .bindings
            .iter()
            .zip(else_join_succ.bindings.iter())
            .enumerate()
        {
            if tb.semantic.parameter != eb.semantic.parameter {
                bindings_ok = false;
                break;
            }
            match (tb.transport, eb.transport) {
                (SelectedValueTransport::Unused, SelectedValueTransport::Unused) => {}
                (
                    SelectedValueTransport::Registers {
                        argument: a_t,
                        parameter: p_t,
                    },
                    SelectedValueTransport::Registers {
                        argument: a_e,
                        parameter: p_e,
                    },
                ) if p_t == p_e => {
                    if a_t != a_e {
                        let Some(&(p_class, p_ty)) = vreg_info.get(&p_t) else {
                            bindings_ok = false;
                            break;
                        };
                        let t_ok = vreg_info.get(&a_t).is_some_and(|&(c, _)| c == gpr64_class);
                        let e_ok = vreg_info.get(&a_e).is_some_and(|&(c, _)| c == gpr64_class);
                        if p_class != gpr64_class || !t_ok || !e_ok {
                            bindings_ok = false;
                            break;
                        }
                        binding_selects.push((bi, p_t, a_t, a_e, p_ty));
                    }
                }
                _ => {
                    bindings_ok = false;
                    break;
                }
            }
        }
        if !bindings_ok
            || binding_selects.len() + shared_mdefs.len() + usize::from(has_sunk_store64)
                > MAX_SELECTS_PER_DIAMOND
        {
            continue;
        }

        // Preserve logical work settlements soundly: both paths must settle the
        // exact same total work units, and we carry one path's settlements onto
        // the replacement `Jump` to `Join`.
        let collect_path_work = |branch_edge: &selected_instructions::SelectedSuccessor,
                                 arm_blocks: &[usize]| {
            let mut work = branch_edge.work.clone();
            for &idx in arm_blocks {
                if let SelectedTerminator::Jump { successor, .. } = &function.blocks[idx].terminator
                {
                    work.extend(successor.work.iter().cloned());
                }
            }
            work
        };
        let then_path_work = collect_path_work(taken, &then_blocks);
        let else_path_work = collect_path_work(fallthrough, &else_blocks);
        if work_units(&then_path_work) != work_units(&else_path_work)
            || (matches!(
                join_role,
                SelectedSuccessorRole::OperationContinuation { .. }
            ) && !then_path_work.is_empty())
        {
            continue;
        }

        // All checks passed! Perform the rewrite.
        // The header had a `ConditionalBranch`, so its origin is `Source`, `CaseDispatch`, or
        // `Operation` (never `EdgeTransfer`). `join_role` is `Semantic` for `Source`/`EdgeTransfer`
        // joins and `OperationContinuation { operation }` for `Operation` joins, matching
        // `liveness::edge_values::validate_transports`.
        let mut new_bindings = then_join_succ.bindings.clone();
        let join_source_target = then_join_succ.source_target;
        let join_structural_bindings = then_join_succ.structural_bindings.clone();

        let branch_id = branch_inst.id;
        let mut merged_prov = branch_inst.provenance.clone();
        for &idx in then_blocks.iter().chain(else_blocks.iter()) {
            let SelectedTerminator::Jump { instruction, .. } = &function.blocks[idx].terminator
            else {
                unreachable!()
            };
            merge_provenance_data(&mut merged_prov, instruction.provenance.clone());
        }

        let mut raw_then = Vec::new();
        for &idx in &then_blocks {
            raw_then.extend(std::mem::take(&mut function.blocks[idx].instructions));
        }
        let mut raw_else = Vec::new();
        for &idx in &else_blocks {
            raw_else.extend(std::mem::take(&mut function.blocks[idx].instructions));
        }
        let sunk_stores = if has_sunk_store64 {
            Some((
                raw_then.pop().expect("checked non-empty then Store64"),
                raw_else.pop().expect("checked non-empty else Store64"),
            ))
        } else {
            None
        };

        let mut new_vregs = Vec::new();
        let mut elided_inst_ids: HashSet<SelectedInstructionId> = HashSet::new();
        let (moved_then, then_remap) = lower_arm_shared_defs(
            raw_then,
            &shared_mdefs,
            &vreg_info,
            &origin_vregs_by_inst,
            gpr64_class,
            &mut next_vreg_id,
            &mut new_vregs,
            &mut elided_inst_ids,
            &mut merged_prov,
        );
        let (moved_else, else_remap) = lower_arm_shared_defs(
            raw_else,
            &shared_mdefs,
            &vreg_info,
            &origin_vregs_by_inst,
            gpr64_class,
            &mut next_vreg_id,
            &mut new_vregs,
            &mut elided_inst_ids,
            &mut merged_prov,
        );

        let mut select_insts = Vec::with_capacity(binding_selects.len() + shared_mdefs.len());
        let mut rehomed_origins: HashMap<VirtualRegisterId, (SelectedInstructionId, u16)> =
            HashMap::new();

        // 1. Emit `SelectI64` for shared multi-def destinations (writing directly to `dst`).
        for &dst in &shared_mdefs {
            let true_arg = then_remap.get(&dst).copied().unwrap_or(dst);
            let false_arg = else_remap.get(&dst).copied().unwrap_or(dst);
            if true_arg == false_arg {
                // Both arms produce the identical value; if it's already in `dst`, nothing to do.
                if true_arg != dst {
                    let sel_inst_id = SelectedInstructionId(next_inst_id);
                    next_inst_id += 1;
                    rehomed_origins.insert(dst, (sel_inst_id, 1));
                    select_insts.push(SelectedInstruction {
                        id: sel_inst_id,
                        kind: SelectedInstructionKind::CopyI64,
                        constraint: keys.copy_i64,
                        operands: vec![
                            SelectedOperand {
                                operand: 0,
                                virtual_register: true_arg,
                                access: RegisterOperandAccess::Use,
                                class: gpr64_class,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                            SelectedOperand {
                                operand: 1,
                                virtual_register: dst,
                                access: RegisterOperandAccess::Def,
                                class: gpr64_class,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                        ],
                        implicit_uses: Vec::new(),
                        implicit_defs: Vec::new(),
                        clobbers: Vec::new(),
                        provenance: SelectedInstructionProvenance::default(),
                    });
                }
                continue;
            }
            let sel_inst_id = SelectedInstructionId(next_inst_id);
            next_inst_id += 1;
            rehomed_origins.insert(dst, (sel_inst_id, 2));
            select_insts.push(SelectedInstruction {
                id: sel_inst_id,
                kind: SelectedInstructionKind::SelectI64 { condition: cond },
                constraint: select_key,
                operands: vec![
                    SelectedOperand {
                        operand: 0,
                        virtual_register: true_arg,
                        access: RegisterOperandAccess::Use,
                        class: gpr64_class,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    },
                    SelectedOperand {
                        operand: 1,
                        virtual_register: false_arg,
                        access: RegisterOperandAccess::Use,
                        class: gpr64_class,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    },
                    SelectedOperand {
                        operand: 2,
                        virtual_register: dst,
                        access: RegisterOperandAccess::Def,
                        class: gpr64_class,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    },
                ],
                implicit_uses: nzcv_units.clone(),
                implicit_defs: Vec::new(),
                clobbers: Vec::new(),
                provenance: SelectedInstructionProvenance::default(),
            });
        }

        // 2. Emit `SelectI64` for join-edge `BlockParameter` bindings.
        for (bi, param, raw_true_arg, raw_false_arg, scalar_type) in binding_selects {
            let true_arg = then_remap
                .get(&raw_true_arg)
                .copied()
                .unwrap_or(raw_true_arg);
            let false_arg = else_remap
                .get(&raw_false_arg)
                .copied()
                .unwrap_or(raw_false_arg);
            if true_arg == false_arg {
                let existing_sv = function
                    .virtual_registers
                    .iter()
                    .chain(new_vregs.iter())
                    .find(|r| r.id == true_arg && r.scalar_type == scalar_type)
                    .and_then(|r| match r.origin {
                        VirtualRegisterOrigin::EntryParameter { source_value, .. }
                        | VirtualRegisterOrigin::BlockParameter { source_value, .. }
                        | VirtualRegisterOrigin::InstructionResult { source_value, .. } => {
                            Some(source_value)
                        }
                        _ => None,
                    });
                if let Some(sv) = existing_sv {
                    new_bindings[bi].semantic.argument = sv;
                    new_bindings[bi].transport = SelectedValueTransport::Registers {
                        argument: true_arg,
                        parameter: param,
                    };
                } else {
                    let copy_inst_id = SelectedInstructionId(next_inst_id);
                    next_inst_id += 1;
                    let sel_vreg = VirtualRegisterId(next_vreg_id);
                    next_vreg_id += 1;
                    let sv = alloc_value_id(&mut next_value_id);
                    new_vregs.push(VirtualRegister {
                        id: sel_vreg,
                        scalar_type,
                        class: gpr64_class,
                        origin: VirtualRegisterOrigin::InstructionResult {
                            instruction: copy_inst_id,
                            source_value: sv,
                        },
                        entry_fixed_view: None,
                        definition_site: None,
                    });
                    select_insts.push(SelectedInstruction {
                        id: copy_inst_id,
                        kind: SelectedInstructionKind::CopyI64,
                        constraint: keys.copy_i64,
                        operands: vec![
                            SelectedOperand {
                                operand: 0,
                                virtual_register: true_arg,
                                access: RegisterOperandAccess::Use,
                                class: gpr64_class,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                            SelectedOperand {
                                operand: 1,
                                virtual_register: sel_vreg,
                                access: RegisterOperandAccess::Def,
                                class: gpr64_class,
                                fixed_view: None,
                                tied_to: None,
                                early_clobber: false,
                            },
                        ],
                        implicit_uses: Vec::new(),
                        implicit_defs: Vec::new(),
                        clobbers: Vec::new(),
                        provenance: SelectedInstructionProvenance::default(),
                    });
                    new_bindings[bi].semantic.argument = sv;
                    new_bindings[bi].transport = SelectedValueTransport::Registers {
                        argument: sel_vreg,
                        parameter: param,
                    };
                }
                continue;
            }
            let sel_inst_id = SelectedInstructionId(next_inst_id);
            next_inst_id += 1;
            let sel_vreg = VirtualRegisterId(next_vreg_id);
            next_vreg_id += 1;
            let sv = alloc_value_id(&mut next_value_id);
            new_vregs.push(VirtualRegister {
                id: sel_vreg,
                scalar_type,
                class: gpr64_class,
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: sel_inst_id,
                    source_value: sv,
                },
                entry_fixed_view: None,
                definition_site: None,
            });
            select_insts.push(SelectedInstruction {
                id: sel_inst_id,
                kind: SelectedInstructionKind::SelectI64 { condition: cond },
                constraint: select_key,
                operands: vec![
                    SelectedOperand {
                        operand: 0,
                        virtual_register: true_arg,
                        access: RegisterOperandAccess::Use,
                        class: gpr64_class,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    },
                    SelectedOperand {
                        operand: 1,
                        virtual_register: false_arg,
                        access: RegisterOperandAccess::Use,
                        class: gpr64_class,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    },
                    SelectedOperand {
                        operand: 2,
                        virtual_register: sel_vreg,
                        access: RegisterOperandAccess::Def,
                        class: gpr64_class,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    },
                ],
                implicit_uses: nzcv_units.clone(),
                implicit_defs: Vec::new(),
                clobbers: Vec::new(),
                provenance: SelectedInstructionProvenance::default(),
            });
            new_bindings[bi].semantic.argument = sv;
            new_bindings[bi].transport = SelectedValueTransport::Registers {
                argument: sel_vreg,
                parameter: param,
            };
        }

        // 3. Emit `SelectI64` + single sunk `Store64` for identical-slot local stores.
        if let (Some((mut then_store, else_store)), Some(scalar_type)) =
            (sunk_stores, sunk_store64_ty)
        {
            let raw_t = then_store.operands[0].virtual_register;
            let raw_e = else_store.operands[0].virtual_register;
            let true_arg = then_remap.get(&raw_t).copied().unwrap_or(raw_t);
            let false_arg = else_remap.get(&raw_e).copied().unwrap_or(raw_e);
            let stored_vreg = if true_arg == false_arg {
                true_arg
            } else {
                let sel_inst_id = SelectedInstructionId(next_inst_id);
                next_inst_id += 1;
                let sel_vreg = VirtualRegisterId(next_vreg_id);
                next_vreg_id += 1;
                new_vregs.push(VirtualRegister {
                    id: sel_vreg,
                    scalar_type,
                    class: gpr64_class,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: sel_inst_id,
                        operand: 2,
                    },
                    entry_fixed_view: None,
                    definition_site: None,
                });
                select_insts.push(SelectedInstruction {
                    id: sel_inst_id,
                    kind: SelectedInstructionKind::SelectI64 { condition: cond },
                    constraint: select_key,
                    operands: vec![
                        SelectedOperand {
                            operand: 0,
                            virtual_register: true_arg,
                            access: RegisterOperandAccess::Use,
                            class: gpr64_class,
                            fixed_view: None,
                            tied_to: None,
                            early_clobber: false,
                        },
                        SelectedOperand {
                            operand: 1,
                            virtual_register: false_arg,
                            access: RegisterOperandAccess::Use,
                            class: gpr64_class,
                            fixed_view: None,
                            tied_to: None,
                            early_clobber: false,
                        },
                        SelectedOperand {
                            operand: 2,
                            virtual_register: sel_vreg,
                            access: RegisterOperandAccess::Def,
                            class: gpr64_class,
                            fixed_view: None,
                            tied_to: None,
                            early_clobber: false,
                        },
                    ],
                    implicit_uses: nzcv_units.clone(),
                    implicit_defs: Vec::new(),
                    clobbers: Vec::new(),
                    provenance: SelectedInstructionProvenance::default(),
                });
                sel_vreg
            };
            then_store.operands[0].virtual_register = stored_vreg;
            merge_provenance_data(&mut then_store.provenance, else_store.provenance);
            select_insts.push(then_store);
        }

        // If `join_idx` had only the two diamond edges entering it (pred_counts == 2),
        // it now has a single predecessor (`header_idx`): eliminate its BlockParameters
        // so `merge_single_predecessor_blocks` immediately fuses `join_idx` into `header_idx`.
        let join_now_single_pred = pred_counts[join_idx] == 2;
        if join_now_single_pred && join_idx != entry_idx {
            let can_supply_edge_sv = |arg: VirtualRegisterId| -> bool {
                function
                    .virtual_registers
                    .iter()
                    .chain(new_vregs.iter())
                    .find(|r| r.id == arg)
                    .is_some_and(|r| {
                        matches!(
                            r.origin,
                            VirtualRegisterOrigin::EntryParameter { .. }
                                | VirtualRegisterOrigin::BlockParameter { .. }
                                | VirtualRegisterOrigin::InstructionResult { .. }
                                | VirtualRegisterOrigin::InstructionScratch { .. }
                        )
                    })
            };
            let all_subst_safe = new_bindings.iter().all(|b| match b.transport {
                SelectedValueTransport::Unused => true,
                SelectedValueTransport::Registers {
                    argument,
                    parameter,
                } => !multi_def_vregs.contains(&parameter) && can_supply_edge_sv(argument),
            });
            if all_subst_safe {
                for b in &mut new_bindings {
                    if let SelectedValueTransport::Registers {
                        argument,
                        parameter,
                    } = b.transport
                    {
                        param_subst.insert(parameter, argument);
                        b.transport = SelectedValueTransport::Unused;
                    }
                }
            }
        }

        if !elided_inst_ids.is_empty() {
            for reg in &mut function.virtual_registers {
                if origin_instruction(reg.origin).is_some_and(|id| elided_inst_ids.contains(&id))
                    && let Some(&(new_inst_id, new_operand)) = rehomed_origins.get(&reg.id)
                {
                    rehome_origin_instruction(&mut reg.origin, new_inst_id, new_operand);
                }
            }
        }
        function.virtual_registers.extend(new_vregs);

        let header = &mut function.blocks[header_idx];
        if let Some(cond_vreg) = zero_cmp_vreg {
            header.instructions.extend(moved_then);
            header.instructions.extend(moved_else);
            if select_insts
                .iter()
                .any(|inst| matches!(inst.kind, SelectedInstructionKind::SelectI64 { .. }))
            {
                let cmp0 = cmp0_row.expect("checked above");
                let cmp_inst_id = SelectedInstructionId(next_inst_id);
                next_inst_id += 1;
                header.instructions.push(SelectedInstruction {
                    id: cmp_inst_id,
                    kind: SelectedInstructionKind::CompareI64Zero,
                    constraint: keys.compare_i64_zero,
                    operands: vec![SelectedOperand {
                        operand: 0,
                        virtual_register: cond_vreg,
                        access: RegisterOperandAccess::Use,
                        class: gpr64_class,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    }],
                    implicit_uses: cmp0.implicit_uses.clone(),
                    implicit_defs: cmp0.implicit_defs.clone(),
                    clobbers: cmp0.clobbers.clone(),
                    provenance: SelectedInstructionProvenance::default(),
                });
            }
            header.instructions.extend(select_insts);
        } else {
            let trailing_cmp = header
                .instructions
                .last()
                .is_some_and(is_pure_flag_setter)
                .then(|| header.instructions.pop().unwrap());
            header.instructions.extend(moved_then);
            header.instructions.extend(moved_else);
            if let Some(cmp_inst) = trailing_cmp {
                header.instructions.push(cmp_inst);
            }
            header.instructions.extend(select_insts);
        }

        header.terminator = SelectedTerminator::Jump {
            instruction: SelectedInstruction {
                id: branch_id,
                kind: SelectedInstructionKind::Jump,
                constraint: keys.jump,
                operands: Vec::new(),
                implicit_uses: jump_implicit_uses.clone(),
                implicit_defs: jump_implicit_defs.clone(),
                clobbers: jump_clobbers.clone(),
                provenance: merged_prov,
            },
            successor: selected_instructions::SelectedSuccessor {
                role: join_role,
                psi_edge: join_psi_edge,
                block: join_id,
                source_target: join_source_target,
                bindings: new_bindings,
                structural_bindings: join_structural_bindings,
                structural_case: None,
                work: then_path_work,
            },
        };

        for &idx in then_blocks.iter().chain(else_blocks.iter()) {
            removed[idx] = true;
            touched[idx] = true;
        }
        touched[header_idx] = true;
        touched[join_idx] = true;
        pred_counts[join_idx] = pred_counts[join_idx].saturating_sub(1);
        changed = true;
    }

    if !changed {
        return false;
    }

    if !param_subst.is_empty() {
        replace_vreg_uses(function, &param_subst, &mut next_value_id);
        function
            .virtual_registers
            .retain(|r| !param_subst.contains_key(&r.id));
    }

    if removed.iter().any(|&r| r) {
        let kept: Vec<SelectedBlock> = function
            .blocks
            .iter()
            .enumerate()
            .filter(|&(i, _)| !removed[i])
            .map(|(_, b)| b.clone())
            .collect();
        function.blocks = SelectedBlocks::from(kept);
    }

    true
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum LiveCompare {
    Pair(VirtualRegisterId, VirtualRegisterId),
    Immediate(VirtualRegisterId, IntegerValue),
    Zero(VirtualRegisterId),
}

impl LiveCompare {
    fn uses_vreg(self, vreg: VirtualRegisterId) -> bool {
        match self {
            Self::Pair(lhs, rhs) => lhs == vreg || rhs == vreg,
            Self::Immediate(lhs, _) | Self::Zero(lhs) => lhs == vreg,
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

fn extract_zero_compare_operand(inst: &SelectedInstruction) -> Option<VirtualRegisterId> {
    match extract_live_compare(inst)? {
        LiveCompare::Zero(v) => Some(v),
        LiveCompare::Immediate(v, IntegerValue::Unsigned(0) | IntegerValue::Signed(0)) => Some(v),
        _ => None,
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

fn count_function_vreg_uses(function: &SelectedFunction) -> HashMap<VirtualRegisterId, usize> {
    let mut uses: HashMap<VirtualRegisterId, usize> = HashMap::new();
    let count_succ = |uses: &mut HashMap<VirtualRegisterId, usize>,
                      succ: &selected_instructions::SelectedSuccessor| {
        for b in &succ.bindings {
            if let SelectedValueTransport::Registers { argument, .. } = b.transport {
                *uses.entry(argument).or_insert(0) += 1;
            }
        }
        for sb in &succ.structural_bindings {
            match sb.transport {
                SelectedStructuralTransport::WholeValue { argument, .. } => {
                    *uses.entry(argument).or_insert(0) += 1;
                }
                SelectedStructuralTransport::ScalarReference {
                    base: selected_instructions::SelectedAddressBase::Register(argument),
                    ..
                }
                | SelectedStructuralTransport::Address {
                    base: selected_instructions::SelectedAddressBase::Register(argument),
                    ..
                } => {
                    *uses.entry(argument).or_insert(0) += 1;
                }
                _ => {}
            }
        }
        if let Some(case) = &succ.structural_case {
            if let selected_instructions::SelectedCaseDispatchSource::Borrowed { pointer, .. } =
                case.source
            {
                *uses.entry(pointer).or_insert(0) += 1;
            }
            for p in &case.payloads {
                if let SelectedCasePayloadTransport::Registers { argument, .. } = p.transport {
                    *uses.entry(argument).or_insert(0) += 1;
                }
            }
        }
    };
    for block in function.blocks.iter() {
        for inst in &block.instructions {
            for op in &inst.operands {
                if !matches!(op.access, RegisterOperandAccess::Def) {
                    *uses.entry(op.virtual_register).or_insert(0) += 1;
                }
            }
        }
        for op in &terminator_instruction(&block.terminator).operands {
            if !matches!(op.access, RegisterOperandAccess::Def) {
                *uses.entry(op.virtual_register).or_insert(0) += 1;
            }
        }
        for succ in terminator_successors(&block.terminator) {
            count_succ(&mut uses, succ);
        }
    }
    uses
}

/// Folds `MaterializeBoolean*` / boolean `SelectI64` + `CompareI64Zero` /
/// `CompareI64Immediate(0)` + `SelectI64` sharing live NZCV flags, and elides
/// duplicate consecutive compares with identical live operands.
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

    let mem_access_insts: HashSet<SelectedInstructionId> = function
        .memory_accesses
        .iter()
        .map(|a| a.instruction)
        .collect();
    let mut origin_vregs_by_inst: HashMap<SelectedInstructionId, Vec<VirtualRegisterId>> =
        HashMap::new();
    for r in &function.virtual_registers {
        if let Some(inst_id) = origin_instruction(r.origin) {
            origin_vregs_by_inst.entry(inst_id).or_default().push(r.id);
        }
    }
    let multi_def_vregs = collect_multi_def_vregs(function);
    let mut use_counts = count_function_vreg_uses(function);
    let mut changed = false;

    for block in function.blocks.iter_mut() {
        let len = block.instructions.len();
        if len < 2 {
            continue;
        }
        let term_reads_nzcv =
            inst_reads_nzcv(terminator_instruction(&block.terminator), nzcv_units);
        let mut const_01: HashMap<VirtualRegisterId, u8> = HashMap::new();
        let mut bool_producers: HashMap<VirtualRegisterId, SelectI64Condition> = HashMap::new();
        let mut live_cmp: Option<(usize, LiveCompare)> = None;
        let mut delete = vec![false; len];
        let mut block_changed = false;

        for i in 0..len {
            if delete[i] {
                continue;
            }
            // 1. Fold `CompareI64Zero(b)` / `CompareI64Immediate(0)(b)` when `b`
            //    was materialized from the currently live NZCV flags and every
            //    flag consumer before the next flag write is `SelectI64(NE|EQ)`.
            if !mem_access_insts.contains(&block.instructions[i].id)
                && let Some(cond_vreg) = extract_zero_compare_operand(&block.instructions[i])
                && let Some(&orig_cond) = bool_producers.get(&cond_vreg)
            {
                let mut select_targets: Vec<(usize, SelectI64Condition)> = Vec::new();
                let mut can_fold = true;
                let mut hit_flag_write = false;
                for (j, cand) in block.instructions.iter().enumerate().skip(i + 1) {
                    if inst_reads_nzcv(cand, nzcv_units) {
                        match cand.kind {
                            SelectedInstructionKind::SelectI64 {
                                condition: SelectI64Condition::NotEqual,
                            } => select_targets.push((j, orig_cond)),
                            SelectedInstructionKind::SelectI64 {
                                condition: SelectI64Condition::Equal,
                            } => select_targets.push((j, orig_cond.invert())),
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
                            (Some(orig_cond), Some((when_nonzero, when_zero)))
                        }
                        SelectedTerminator::ConditionalBranchZero {
                            instruction,
                            when_zero,
                            when_nonzero,
                        } if instruction.kind == SelectedInstructionKind::ConditionalBranchZero
                            && instruction.operands.is_empty() =>
                        {
                            (Some(orig_cond.invert()), Some((when_zero, when_nonzero)))
                        }
                        _ => (None, None),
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
                    match candidate_cond {
                        Some(c @ (SelectI64Condition::NotEqual | SelectI64Condition::Equal))
                            if !has_op_cont =>
                        {
                            term_new_cond = Some(c);
                        }
                        Some(
                            c @ (SelectI64Condition::U64LessThan
                            | SelectI64Condition::I64LessThan
                            | SelectI64Condition::U64GreaterOrEqual
                            | SelectI64Condition::I64GreaterOrEqual),
                        ) if !has_op_cont && !has_case_dispatch_cont => {
                            term_new_cond = Some(c);
                        }
                        _ => {
                            can_fold = false;
                        }
                    }
                }
                if can_fold && (!select_targets.is_empty() || term_new_cond.is_some()) {
                    for &(j, new_cond) in &select_targets {
                        block.instructions[j].kind = SelectedInstructionKind::SelectI64 {
                            condition: new_cond,
                        };
                    }
                    let folded_prov = std::mem::take(&mut block.instructions[i].provenance);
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
                            _ => unreachable!("checked above"),
                        };
                        if select_targets.is_empty() {
                            merge_provenance_data(&mut term_inst.provenance, folded_prov);
                        } else {
                            merge_provenance_data(
                                &mut block.instructions[select_targets[0].0].provenance,
                                folded_prov,
                            );
                        }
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
                            _ => unreachable!("filtered above"),
                        };
                    } else {
                        merge_provenance_data(
                            &mut block.instructions[select_targets[0].0].provenance,
                            folded_prov,
                        );
                    }
                    delete[i] = true;
                    if let Some(c) = use_counts.get_mut(&cond_vreg) {
                        *c = c.saturating_sub(1);
                    }
                    block_changed = true;
                    continue;
                }
            }

            // 2. Elide duplicate consecutive compare with identical live operands.
            if !mem_access_insts.contains(&block.instructions[i].id)
                && let Some(cur_cmp) = extract_live_compare(&block.instructions[i])
                && let Some((prev_idx, prev_cmp)) = live_cmp
                && prev_cmp == cur_cmp
            {
                let dup_prov = std::mem::take(&mut block.instructions[i].provenance);
                merge_provenance_data(&mut block.instructions[prev_idx].provenance, dup_prov);
                delete[i] = true;
                for op in &block.instructions[i].operands {
                    if let Some(c) = use_counts.get_mut(&op.virtual_register) {
                        *c = c.saturating_sub(1);
                    }
                }
                block_changed = true;
                continue;
            }

            // 3. Advance flag / boolean / constant state across `block.instructions[i]`.
            let inst = &block.instructions[i];
            if inst_writes_nzcv(inst, nzcv_units) {
                bool_producers.clear();
                live_cmp = extract_live_compare(inst).map(|c| (i, c));
            }
            for op in &inst.operands {
                if !matches!(op.access, RegisterOperandAccess::Use) {
                    const_01.remove(&op.virtual_register);
                    bool_producers.remove(&op.virtual_register);
                    if live_cmp.is_some_and(|(_, c)| c.uses_vreg(op.virtual_register)) {
                        live_cmp = None;
                    }
                }
            }
            let no_fixed = inst
                .operands
                .iter()
                .all(|op| op.fixed_view.is_none() && op.tied_to.is_none());
            if no_fixed && !mem_access_insts.contains(&inst.id) {
                match inst.kind {
                    SelectedInstructionKind::MaterializeI64 { value }
                        if inst.operands.len() == 1
                            && inst.operands[0].access == RegisterOperandAccess::Def =>
                    {
                        match value {
                            IntegerValue::Unsigned(0) | IntegerValue::Signed(0) => {
                                const_01.insert(inst.operands[0].virtual_register, 0);
                            }
                            IntegerValue::Unsigned(1) | IntegerValue::Signed(1) => {
                                const_01.insert(inst.operands[0].virtual_register, 1);
                            }
                            _ => {}
                        }
                    }
                    kind if SelectI64Condition::from_materialize_boolean(kind).is_some()
                        && inst.operands.len() == 1
                        && inst.operands[0].access == RegisterOperandAccess::Def
                        && inst_reads_nzcv(inst, nzcv_units) =>
                    {
                        if let Some(cond) = SelectI64Condition::from_materialize_boolean(kind) {
                            bool_producers.insert(inst.operands[0].virtual_register, cond);
                        }
                    }
                    SelectedInstructionKind::SelectI64 { condition }
                        if inst.operands.len() == 3
                            && inst.operands[0].access == RegisterOperandAccess::Use
                            && inst.operands[1].access == RegisterOperandAccess::Use
                            && inst.operands[2].access == RegisterOperandAccess::Def
                            && inst_reads_nzcv(inst, nzcv_units) =>
                    {
                        let t = const_01.get(&inst.operands[0].virtual_register).copied();
                        let f = const_01.get(&inst.operands[1].virtual_register).copied();
                        match (t, f) {
                            (Some(1), Some(0)) => {
                                bool_producers.insert(inst.operands[2].virtual_register, condition);
                            }
                            (Some(0), Some(1)) => {
                                bool_producers
                                    .insert(inst.operands[2].virtual_register, condition.invert());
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
                        if let Some(&cond) = bool_producers.get(&src) {
                            bool_producers.insert(dst, cond);
                        }
                        if let Some(&c) = const_01.get(&src) {
                            const_01.insert(dst, c);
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
                    || mem_access_insts.contains(&inst.id)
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
                let other_origin_depends = origin_vregs_by_inst.get(&inst.id).is_some_and(|regs| {
                    regs.iter().any(|&r| {
                        r != def_op.virtual_register && use_counts.get(&r).copied().unwrap_or(0) > 0
                    })
                });
                if defs.next().is_some()
                    || other_origin_depends
                    || multi_def_vregs.contains(&def_op.virtual_register)
                    || use_counts
                        .get(&def_op.virtual_register)
                        .copied()
                        .unwrap_or(0)
                        != 0
                {
                    continue;
                }
                let later_host = (i + 1..len).find(|&k| !delete[k]);
                if later_host.is_none() {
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
                    if op.access == RegisterOperandAccess::Use
                        && let Some(c) = use_counts.get_mut(&op.virtual_register)
                    {
                        *c = c.saturating_sub(1);
                    }
                }
                let dead_prov = std::mem::take(&mut block.instructions[i].provenance);
                if let Some(host_idx) = later_host {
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
