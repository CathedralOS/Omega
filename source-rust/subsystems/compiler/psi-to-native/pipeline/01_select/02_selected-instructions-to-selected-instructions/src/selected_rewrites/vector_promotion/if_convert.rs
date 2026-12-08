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
use selected_instructions::{SelectI64Condition, SelectedStructuralTransport};

const MAX_PER_ARM_INSTS: usize = 6;
const MAX_PER_ARM_NON_COPY: usize = 3;
const MAX_TOTAL_NON_COPY: usize = 4;
const MAX_SELECTS_PER_DIAMOND: usize = 4;

fn is_if_convert_pure_kind(kind: &SelectedInstructionKind) -> bool {
    matches!(
        kind,
        SelectedInstructionKind::MaterializeI64 { .. }
            | SelectedInstructionKind::CopyI64
            | SelectedInstructionKind::ExactAddI64 { .. }
            | SelectedInstructionKind::WrappingAddI64
            | SelectedInstructionKind::ExactAddI64Immediate { .. }
            | SelectedInstructionKind::ExactSubtractI64 { .. }
            | SelectedInstructionKind::WrappingSubtractI64
            | SelectedInstructionKind::ExactSubtractI64Immediate { .. }
            | SelectedInstructionKind::ExactMultiplyI64 { .. }
            | SelectedInstructionKind::WrappingMultiplyI64
            | SelectedInstructionKind::BitwiseAndI64
            | SelectedInstructionKind::BitwiseAndI64Mask { .. }
            | SelectedInstructionKind::BitwiseOrI64
            | SelectedInstructionKind::BitwiseXorI64
            | SelectedInstructionKind::BitwiseNotI64
            | SelectedInstructionKind::WrappingShiftLeftI64
            | SelectedInstructionKind::WrappingShiftRightI64
            | SelectedInstructionKind::WrappingShiftRightU64
            | SelectedInstructionKind::ExactShiftLeftI64 { .. }
            | SelectedInstructionKind::ExactShiftRightI64 { .. }
            | SelectedInstructionKind::ExactShiftRightU64 { .. }
            | SelectedInstructionKind::ShiftLeftI64Immediate { .. }
            | SelectedInstructionKind::ShiftRightU64Immediate { .. }
            | SelectedInstructionKind::ShiftRightI64Immediate { .. }
            | SelectedInstructionKind::ZeroExtendU8
            | SelectedInstructionKind::ZeroExtendU16
            | SelectedInstructionKind::ZeroExtendU32
            | SelectedInstructionKind::SignExtendI8
            | SelectedInstructionKind::SignExtendI16
            | SelectedInstructionKind::SignExtendI32
            | SelectedInstructionKind::ExtendIntegerWord(_)
            | SelectedInstructionKind::LeadingZerosU64
            | SelectedInstructionKind::LeadingZerosU32
            | SelectedInstructionKind::TrailingZerosU64
            | SelectedInstructionKind::TrailingZerosU32
            | SelectedInstructionKind::SwapBytesU64
            | SelectedInstructionKind::SwapBytesU32
            | SelectedInstructionKind::AddressOffset { .. }
    )
}

fn is_pure_flag_setter(inst: &SelectedInstruction) -> bool {
    matches!(
        inst.kind,
        SelectedInstructionKind::CompareI64
            | SelectedInstructionKind::CompareI64Immediate { .. }
            | SelectedInstructionKind::CompareI64Zero
            | SelectedInstructionKind::ScalarFloatCompareFlags { .. }
    ) && inst
        .operands
        .iter()
        .all(|op| op.access == RegisterOperandAccess::Use)
}

fn successor_is_plain(succ: &selected_instructions::SelectedSuccessor) -> bool {
    succ.structural_case.is_none()
        && succ.work.is_empty()
        && succ
            .structural_bindings
            .iter()
            .all(|sb| matches!(sb.transport, SelectedStructuralTransport::Unused))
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

fn arm_instructions_are_safe(
    insts: &[SelectedInstruction],
    mem_access_insts: &HashSet<SelectedInstructionId>,
    vreg_info: &HashMap<VirtualRegisterId, (RegisterClassId, ScalarType)>,
    gpr64_class: RegisterClassId,
) -> bool {
    if insts.len() > MAX_PER_ARM_INSTS || count_non_copy(insts) > MAX_PER_ARM_NON_COPY {
        return false;
    }
    for inst in insts {
        if !is_if_convert_pure_kind(&inst.kind) {
            return false;
        }
        if !inst.implicit_uses.is_empty()
            || !inst.implicit_defs.is_empty()
            || !inst.clobbers.is_empty()
        {
            return false;
        }
        if mem_access_insts.contains(&inst.id) {
            return false;
        }
        if !inst.provenance.obligations.is_empty() || !inst.provenance.work.is_empty() {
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
    }
    true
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

/// Rewrites an arm's instructions so that any definition of a shared multi-def
/// destination `d` in `shared_mdefs` writes into a fresh temporary vreg instead
/// (or elides a pure `CopyI64(src -> d)` directly to `src`), returning the
/// rewritten instructions and a map `d -> final_arm_vreg`.
fn lower_arm_shared_defs(
    insts: Vec<SelectedInstruction>,
    shared_mdefs: &BTreeSet<VirtualRegisterId>,
    vreg_info: &HashMap<VirtualRegisterId, (RegisterClassId, ScalarType)>,
    gpr64_class: RegisterClassId,
    next_vreg_id: &mut u32,
    new_vregs: &mut Vec<VirtualRegister>,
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
                // Pure `CopyI64(src -> def_vreg)` just binds `def_vreg -> src` with 0 instructions!
                if matches!(inst.kind, SelectedInstructionKind::CopyI64)
                    && inst.operands.len() == 2
                    && inst.operands[0].access == RegisterOperandAccess::Use
                    && inst.provenance.is_empty()
                {
                    let src = inst.operands[0].virtual_register;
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
        )),
        SelectedTerminator::ConditionalBranchZero {
            instruction,
            when_zero,
            when_nonzero,
        } if instruction.kind == SelectedInstructionKind::ConditionalBranchZero => Some((
            instruction,
            SelectI64Condition::Equal,
            when_zero,
            when_nonzero,
        )),
        SelectedTerminator::ConditionalBranchU64LessThan {
            instruction,
            when_less,
            when_not_less,
        } => Some((
            instruction,
            SelectI64Condition::U64LessThan,
            when_less,
            when_not_less,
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
        )),
        _ => None,
    }
}

fn replace_vreg_uses(
    function: &mut SelectedFunction,
    subst: &HashMap<VirtualRegisterId, VirtualRegisterId>,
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
    let rewrite_succ = |succ: &mut selected_instructions::SelectedSuccessor| {
        for binding in &mut succ.bindings {
            if let SelectedValueTransport::Registers { argument, .. } = &mut binding.transport {
                *argument = resolve(*argument);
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
    for r in &function.virtual_registers {
        if let VirtualRegisterOrigin::BlockParameter { block, .. } = r.origin {
            block_has_params.insert(block);
        }
    }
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

    let mut removed = vec![false; function.blocks.len()];
    let mut touched = vec![false; function.blocks.len()];
    let mut param_subst: HashMap<VirtualRegisterId, VirtualRegisterId> = HashMap::new();
    let mut changed = false;

    for header_idx in 0..function.blocks.len() {
        if removed[header_idx] || touched[header_idx] {
            continue;
        }
        let Some((branch_inst, cond, taken, fallthrough)) =
            extract_conditional_branch(&function.blocks[header_idx].terminator)
        else {
            continue;
        };
        if !nzcv_units
            .iter()
            .all(|u| branch_inst.implicit_uses.contains(u))
            || !branch_inst.provenance.work.is_empty()
            || !branch_inst.provenance.obligations.is_empty()
            || !successor_is_plain(taken)
            || !successor_is_plain(fallthrough)
        {
            continue;
        }
        let (Some(&taken_idx), Some(&fall_idx)) = (
            index_by_id.get(&taken.block),
            index_by_id.get(&fallthrough.block),
        ) else {
            continue;
        };
        if taken_idx == fall_idx
            || taken_idx == header_idx
            || fall_idx == header_idx
            || removed[taken_idx]
            || removed[fall_idx]
        {
            continue;
        }

        let taken_is_single_jump = taken_idx != entry_idx
            && pred_counts[taken_idx] == 1
            && bindings_all_unused(&taken.bindings)
            && !block_has_params.contains(&taken.block)
            && matches!(
                &function.blocks[taken_idx].terminator,
                SelectedTerminator::Jump { instruction, successor }
                    if instruction.provenance.work.is_empty()
                        && instruction.provenance.obligations.is_empty()
                        && successor_is_plain(successor)
            );
        let fall_is_single_jump = fall_idx != entry_idx
            && pred_counts[fall_idx] == 1
            && bindings_all_unused(&fallthrough.bindings)
            && !block_has_params.contains(&fallthrough.block)
            && matches!(
                &function.blocks[fall_idx].terminator,
                SelectedTerminator::Jump { instruction, successor }
                    if instruction.provenance.work.is_empty()
                        && instruction.provenance.obligations.is_empty()
                        && successor_is_plain(successor)
            );

        let (then_arm, else_arm, join_id) = if taken_is_single_jump && fall_is_single_jump {
            let SelectedTerminator::Jump {
                successor: then_succ,
                ..
            } = &function.blocks[taken_idx].terminator
            else {
                unreachable!()
            };
            let SelectedTerminator::Jump {
                successor: else_succ,
                ..
            } = &function.blocks[fall_idx].terminator
            else {
                unreachable!()
            };
            if then_succ.block == else_succ.block {
                (Some(taken_idx), Some(fall_idx), then_succ.block)
            } else if else_succ.block == taken.block {
                (None, Some(fall_idx), taken.block)
            } else if then_succ.block == fallthrough.block {
                (Some(taken_idx), None, fallthrough.block)
            } else {
                continue;
            }
        } else if fall_is_single_jump {
            let SelectedTerminator::Jump {
                successor: else_succ,
                ..
            } = &function.blocks[fall_idx].terminator
            else {
                unreachable!()
            };
            if else_succ.block == taken.block {
                (None, Some(fall_idx), taken.block)
            } else {
                continue;
            }
        } else if taken_is_single_jump {
            let SelectedTerminator::Jump {
                successor: then_succ,
                ..
            } = &function.blocks[taken_idx].terminator
            else {
                unreachable!()
            };
            if then_succ.block == fallthrough.block {
                (Some(taken_idx), None, fallthrough.block)
            } else {
                continue;
            }
        } else {
            continue;
        };

        let Some(&join_idx) = index_by_id.get(&join_id) else {
            continue;
        };
        if join_idx == header_idx
            || removed[join_idx]
            || touched[join_idx]
            || then_arm == Some(join_idx)
            || else_arm == Some(join_idx)
        {
            continue;
        }

        let then_insts = then_arm
            .map(|idx| function.blocks[idx].instructions.as_slice())
            .unwrap_or(&[]);
        let else_insts = else_arm
            .map(|idx| function.blocks[idx].instructions.as_slice())
            .unwrap_or(&[]);
        if count_non_copy(then_insts) + count_non_copy(else_insts) > MAX_TOTAL_NON_COPY
            || !arm_instructions_are_safe(then_insts, &mem_access_insts, &vreg_info, gpr64_class)
            || !arm_instructions_are_safe(else_insts, &mem_access_insts, &vreg_info, gpr64_class)
        {
            continue;
        }

        // Check shared multi-def destinations across the two arms.
        let then_mdefs = collect_arm_mdefs(then_insts, &multi_def_vregs);
        let else_mdefs = collect_arm_mdefs(else_insts, &multi_def_vregs);
        let shared_mdefs: BTreeSet<VirtualRegisterId> = if then_arm.is_some() && else_arm.is_some()
        {
            // Full diamond: every multi-def written by one arm must be written by the other.
            if then_mdefs != else_mdefs {
                continue;
            }
            then_mdefs
        } else {
            // Triangle: any multi-def written by the single arm must already be defined
            // in `header_idx` so its pre-branch value is guaranteed live for the other path.
            let active_mdefs = if then_arm.is_some() {
                then_mdefs
            } else {
                else_mdefs
            };
            if !active_mdefs.is_empty() {
                let header_defs: HashSet<VirtualRegisterId> = function.blocks[header_idx]
                    .instructions
                    .iter()
                    .flat_map(|i| i.operands.iter())
                    .filter(|o| o.access == RegisterOperandAccess::Def)
                    .map(|o| o.virtual_register)
                    .collect();
                if !active_mdefs.iter().all(|v| header_defs.contains(v)) {
                    continue;
                }
            }
            active_mdefs
        };

        let then_join_succ = match then_arm {
            Some(idx) => {
                let SelectedTerminator::Jump { successor, .. } = &function.blocks[idx].terminator
                else {
                    unreachable!()
                };
                successor
            }
            None => taken,
        };
        let else_join_succ = match else_arm {
            Some(idx) => {
                let SelectedTerminator::Jump { successor, .. } = &function.blocks[idx].terminator
                else {
                    unreachable!()
                };
                successor
            }
            None => fallthrough,
        };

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
        if !bindings_ok || binding_selects.len() + shared_mdefs.len() > MAX_SELECTS_PER_DIAMOND {
            continue;
        }

        // All checks passed! Perform the rewrite.
        let mut new_bindings = then_join_succ.bindings.clone();
        let join_role = then_join_succ.role;
        let join_psi_edge = then_join_succ.psi_edge.or(else_join_succ.psi_edge);
        let join_source_target = then_join_succ.source_target;
        let join_structural_bindings = then_join_succ.structural_bindings.clone();

        let branch_id = branch_inst.id;
        let mut merged_prov = branch_inst.provenance.clone();
        if let Some(idx) = then_arm {
            let SelectedTerminator::Jump { instruction, .. } = &function.blocks[idx].terminator
            else {
                unreachable!()
            };
            merge_provenance_data(&mut merged_prov, instruction.provenance.clone());
        }
        if let Some(idx) = else_arm {
            let SelectedTerminator::Jump { instruction, .. } = &function.blocks[idx].terminator
            else {
                unreachable!()
            };
            merge_provenance_data(&mut merged_prov, instruction.provenance.clone());
        }

        let raw_then = then_arm
            .map(|idx| std::mem::take(&mut function.blocks[idx].instructions))
            .unwrap_or_default();
        let raw_else = else_arm
            .map(|idx| std::mem::take(&mut function.blocks[idx].instructions))
            .unwrap_or_default();

        let mut new_vregs = Vec::new();
        let (moved_then, then_remap) = lower_arm_shared_defs(
            raw_then,
            &shared_mdefs,
            &vreg_info,
            gpr64_class,
            &mut next_vreg_id,
            &mut new_vregs,
        );
        let (moved_else, else_remap) = lower_arm_shared_defs(
            raw_else,
            &shared_mdefs,
            &vreg_info,
            gpr64_class,
            &mut next_vreg_id,
            &mut new_vregs,
        );

        let mut select_insts = Vec::with_capacity(binding_selects.len() + shared_mdefs.len());

        // 1. Emit `SelectI64` for shared multi-def destinations (writing directly to `dst`).
        for &dst in &shared_mdefs {
            let true_arg = then_remap.get(&dst).copied().unwrap_or(dst);
            let false_arg = else_remap.get(&dst).copied().unwrap_or(dst);
            if true_arg == false_arg {
                // Both arms produce the identical value; if it's already in `dst`, nothing to do.
                if true_arg != dst {
                    let sel_inst_id = SelectedInstructionId(next_inst_id);
                    next_inst_id += 1;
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
                new_bindings[bi].transport = SelectedValueTransport::Registers {
                    argument: true_arg,
                    parameter: param,
                };
                continue;
            }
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
            new_bindings[bi].transport = SelectedValueTransport::Registers {
                argument: sel_vreg,
                parameter: param,
            };
        }

        // If `join_idx` had only the two diamond edges entering it (pred_counts == 2),
        // it now has a single predecessor (`header_idx`): eliminate its BlockParameters
        // so `merge_single_predecessor_blocks` immediately fuses `join_idx` into `header_idx`.
        let join_now_single_pred = pred_counts[join_idx] == 2;
        if join_now_single_pred && join_idx != entry_idx {
            let all_subst_safe = new_bindings.iter().all(|b| match b.transport {
                SelectedValueTransport::Unused => true,
                SelectedValueTransport::Registers { parameter, .. } => {
                    !multi_def_vregs.contains(&parameter)
                }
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

        function.virtual_registers.extend(new_vregs);

        let header = &mut function.blocks[header_idx];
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
                work: Vec::new(),
            },
        };

        if let Some(idx) = then_arm {
            removed[idx] = true;
        }
        if let Some(idx) = else_arm {
            removed[idx] = true;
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
        replace_vreg_uses(function, &param_subst);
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
