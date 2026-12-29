// Tail duplication of empty returns and fallthrough block ordering for `jump_contraction`.

use super::*;

/// Tail-duplicate empty `ReturnUnit` / `ReturnScalar` blocks into `Jump`-terminated
/// predecessors in frameless leaf functions. Because a frameless leaf function has an
/// empty epilogue, replacing `b ret_block` with `ret` adds zero code bytes while
/// eliminating an unconditional taken branch on every early return (e.g., short-circuit
/// boolean predicates such as `is_whitespace`).
pub(super) fn tail_duplicate_empty_returns(
    function: &mut SelectedFunction,
    has_mem_access: &[bool],
    removed: &mut [bool],
    next_inst_id: &mut u32,
) -> bool {
    use register_model::RegisterOperandAccess;

    if !function.local_storage_slots.is_empty()
        || !function.outgoing_arguments.is_empty()
        || !function.calls.is_empty()
        || !function.normalized_foreign_calls.is_empty()
        || !function.boundary_settlements.is_empty()
    {
        return false;
    }
    let has_non_leaf_control = function
        .blocks
        .iter()
        .enumerate()
        .any(|(block_pos, block)| {
            !removed[block_pos]
                && matches!(
                    block.terminator,
                    SelectedTerminator::OperationInvokeNoNormal { .. }
                        | SelectedTerminator::TailCall { .. }
                )
        });
    if has_non_leaf_control {
        return false;
    }

    // Fast pre-check: avoid allocating `id_to_pos` and scanning all instructions
    // for virtual register uses unless at least one non-entry block is a
    // candidate empty or single-copy `ReturnUnit`/`ReturnScalar` block AND at
    // least one live block ends in a plain `Jump`.
    let mut has_return_block_candidate = false;
    let mut has_return_scalar_candidate = false;
    let mut has_plain_jump = false;
    for (block_pos, block) in function.blocks.iter().enumerate() {
        if removed[block_pos] {
            continue;
        }
        match &block.terminator {
            SelectedTerminator::Jump { instruction, .. }
                if jump_instruction_is_plain(instruction, has_mem_access) =>
            {
                has_plain_jump = true;
            }
            SelectedTerminator::Return { instruction, .. }
                if block.id != function.entry_block
                    && block.instructions.len() <= 1
                    && matches!(
                        instruction.kind,
                        SelectedInstructionKind::ReturnUnit | SelectedInstructionKind::ReturnScalar
                    )
                    && instruction.clobbers.is_empty()
                    && !has_mem_access
                        .get(instruction.id.0 as usize)
                        .copied()
                        .unwrap_or(false) =>
            {
                has_return_block_candidate = true;
                if instruction.kind == SelectedInstructionKind::ReturnScalar {
                    has_return_scalar_candidate = true;
                }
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
        if has_return_scalar_candidate && has_plain_jump {
            break;
        }
    }
    if !has_return_block_candidate || !has_plain_jump {
        return false;
    }

    let max_block_id = function
        .blocks
        .iter()
        .map(|block| block.id.0 as usize)
        .max()
        .unwrap_or(0);
    let mut id_to_pos = vec![usize::MAX; max_block_id + 1];
    for (block_pos, block) in function.blocks.iter().enumerate() {
        if !removed[block_pos] {
            id_to_pos[block.id.0 as usize] = block_pos;
        }
    }

    #[derive(Clone, Copy, PartialEq, Eq)]
    enum FixedViewState {
        None,
        Single(register_model::RegisterViewId),
        Conflict,
    }
    let record_fixed_view = |states: &mut [FixedViewState],
                             reg: VirtualRegisterId,
                             view: register_model::RegisterViewId| {
        let Some(slot) = states.get_mut(reg.0 as usize) else {
            return;
        };
        *slot = match *slot {
            FixedViewState::None => FixedViewState::Single(view),
            FixedViewState::Single(existing) if existing == view => FixedViewState::Single(view),
            FixedViewState::Single(_) | FixedViewState::Conflict => FixedViewState::Conflict,
        };
    };

    // Only scan virtual-register use/def/fixed-view counts when at least one
    // `ReturnScalar` candidate exists; `ReturnUnit` tail duplication never reads them.
    let (vreg_uses, vreg_defs, vreg_fixed_view) = if has_return_scalar_candidate {
        let vreg_count = function.virtual_registers.len();
        let mut uses = vec![0u32; vreg_count];
        let mut defs = vec![0u32; vreg_count];
        let mut fixed_views = vec![FixedViewState::None; vreg_count];
        for vreg in &function.virtual_registers {
            let reg_index = vreg.id.0 as usize;
            if let Some(view) = vreg.entry_fixed_view {
                record_fixed_view(&mut fixed_views, vreg.id, view);
            }
            if (vreg.origin.is_entry_defined() || vreg.entry_fixed_view.is_some())
                && reg_index < vreg_count
            {
                defs[reg_index] = defs[reg_index].saturating_add(1);
            }
            if let VirtualRegisterOrigin::SpillAddress { register, .. } = vreg.origin {
                if let Some(slot) = uses.get_mut(register.0 as usize) {
                    *slot = slot.saturating_add(2);
                }
                if let Some(slot) = uses.get_mut(reg_index) {
                    *slot = slot.saturating_add(2);
                }
            }
        }
        for (block_pos, block) in function.blocks.iter().enumerate() {
            if removed[block_pos] {
                continue;
            }
            for inst in block
                .instructions
                .iter()
                .chain(std::iter::once(terminator_instruction(&block.terminator)))
            {
                for operand in &inst.operands {
                    if let Some(view) = operand.fixed_view {
                        record_fixed_view(&mut fixed_views, operand.virtual_register, view);
                    }
                    if matches!(
                        operand.access,
                        RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                    ) && let Some(slot) = defs.get_mut(operand.virtual_register.0 as usize)
                    {
                        *slot = slot.saturating_add(1);
                    }
                    if matches!(
                        operand.access,
                        RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
                    ) && let Some(slot) = uses.get_mut(operand.virtual_register.0 as usize)
                    {
                        *slot = slot.saturating_add(1);
                    }
                }
            }
            for succ in crate::instruction_selection::selection::transport::TerminatorSuccessors::from_terminator(&block.terminator) {
                for binding in &succ.bindings {
                    if let SelectedValueTransport::Registers {
                        argument,
                        parameter,
                    } = binding.transport
                    {
                        if let Some(slot) = uses.get_mut(argument.0 as usize) {
                            *slot = slot.saturating_add(1);
                        }
                        if let Some(slot) = defs.get_mut(parameter.0 as usize) {
                            *slot = slot.saturating_add(1);
                        }
                    }
                }
                for binding in &succ.structural_bindings {
                    match binding.transport {
                        selected_instructions::SelectedStructuralTransport::Address {
                            base: selected_instructions::SelectedAddressBase::Register(reg),
                            ..
                        }
                        | selected_instructions::SelectedStructuralTransport::ScalarReference {
                            base: selected_instructions::SelectedAddressBase::Register(reg),
                            ..
                        }
                        | selected_instructions::SelectedStructuralTransport::WholeValue {
                            argument: reg,
                            ..
                        } => {
                            if let Some(slot) = uses.get_mut(reg.0 as usize) {
                                *slot = slot.saturating_add(2);
                            }
                        }
                        selected_instructions::SelectedStructuralTransport::Address {
                            base: selected_instructions::SelectedAddressBase::Local(_),
                            ..
                        }
                        | selected_instructions::SelectedStructuralTransport::ScalarReference {
                            base: selected_instructions::SelectedAddressBase::Local(_),
                            ..
                        }
                        | selected_instructions::SelectedStructuralTransport::Unused => {}
                    }
                }
                if let Some(case) = &succ.structural_case {
                    if let selected_instructions::SelectedCaseDispatchSource::Borrowed {
                        pointer,
                        ..
                    } = case.source
                        && let Some(slot) = uses.get_mut(pointer.0 as usize)
                    {
                        *slot = slot.saturating_add(2);
                    }
                    for payload in &case.payloads {
                        match payload.transport {
                            selected_instructions::SelectedCasePayloadTransport::Registers {
                                argument,
                                parameter,
                            } => {
                                if let Some(slot) = uses.get_mut(argument.0 as usize) {
                                    *slot = slot.saturating_add(2);
                                }
                                if let Some(slot) = defs.get_mut(parameter.0 as usize) {
                                    *slot = slot.saturating_add(1);
                                }
                            }
                            selected_instructions::SelectedCasePayloadTransport::Unmaterialized {
                                parameter,
                            } => {
                                if let Some(slot) = defs.get_mut(parameter.0 as usize) {
                                    *slot = slot.saturating_add(1);
                                }
                            }
                            selected_instructions::SelectedCasePayloadTransport::Unused => {}
                        }
                    }
                }
            }
        }
        (uses, defs, fixed_views)
    } else {
        (Vec::new(), Vec::new(), Vec::new())
    };

    let return_operand_compatible = |function: &SelectedFunction,
                                     reg: VirtualRegisterId,
                                     ret_view: Option<register_model::RegisterViewId>|
     -> bool {
        let Some(ret_view) = ret_view else {
            return true;
        };
        let reg_index = reg.0 as usize;
        let Some(meta) = function.virtual_registers.get(reg_index) else {
            return false;
        };
        if matches!(
            meta.origin,
            VirtualRegisterOrigin::InstructionScratch { .. }
                | VirtualRegisterOrigin::ActivationOwner
        ) {
            return false;
        }
        if meta.entry_fixed_view.is_some_and(|view| view != ret_view) {
            return false;
        }
        let state = vreg_fixed_view
            .get(reg_index)
            .copied()
            .unwrap_or(FixedViewState::None);
        if state == FixedViewState::Conflict {
            return false;
        }
        if let FixedViewState::Single(view) = state {
            return view == ret_view;
        }
        true
    };

    let origin_index = if has_return_scalar_candidate {
        selected_instructions::compaction::OriginInstructionIndex::from_function(function)
    } else {
        selected_instructions::compaction::OriginInstructionIndex::default()
    };

    // Identify `ReturnUnit` / `ReturnScalar` blocks with empty body (or a single
    // value-forwarding `CopyI64`/`CopyFloat64` feeding `ReturnScalar`) eligible for
    // duplication.
    struct ReturnCandidate {
        pos: usize,
        ret_inst: SelectedInstruction,
        /// Source virtual register read before any single-copy forwarding.
        source_vreg: Option<VirtualRegisterId>,
        copy_prov: Option<SelectedInstructionProvenance>,
        psi_return_edge: semantic_vocabulary::EdgeId,
    }
    let mut candidates: Vec<ReturnCandidate> = Vec::new();
    for (block_pos, block) in function.blocks.iter().enumerate() {
        if removed[block_pos] || block.id == function.entry_block {
            continue;
        }
        let SelectedTerminator::Return {
            instruction,
            psi_return_edge,
        } = &block.terminator
        else {
            continue;
        };
        if !instruction.clobbers.is_empty()
            || has_mem_access
                .get(instruction.id.0 as usize)
                .copied()
                .unwrap_or(false)
        {
            continue;
        }
        match (instruction.kind, block.instructions.as_slice()) {
            (SelectedInstructionKind::ReturnUnit, []) if instruction.operands.is_empty() => {
                candidates.push(ReturnCandidate {
                    pos: block_pos,
                    ret_inst: instruction.clone(),
                    source_vreg: None,
                    copy_prov: None,
                    psi_return_edge: *psi_return_edge,
                });
            }
            (SelectedInstructionKind::ReturnScalar, []) if instruction.operands.len() == 1 => {
                candidates.push(ReturnCandidate {
                    pos: block_pos,
                    ret_inst: instruction.clone(),
                    source_vreg: Some(instruction.operands[0].virtual_register),
                    copy_prov: None,
                    psi_return_edge: *psi_return_edge,
                });
            }
            (SelectedInstructionKind::ReturnScalar, [copy])
                if instruction.operands.len() == 1
                    && matches!(
                        copy.kind,
                        SelectedInstructionKind::CopyI64 | SelectedInstructionKind::CopyFloat64
                    )
                    && copy.operands.len() == 2
                    && copy.operands[0].access == RegisterOperandAccess::Use
                    && copy.operands[1].access == RegisterOperandAccess::Def
                    && copy.operands[0].fixed_view.is_none()
                    && copy.operands[1].fixed_view.is_none()
                    && copy.operands[0].tied_to.is_none()
                    && copy.operands[1].tied_to.is_none()
                    && !copy.operands[0].early_clobber
                    && !copy.operands[1].early_clobber
                    && copy.operands[1].virtual_register
                        == instruction.operands[0].virtual_register
                    && copy.clobbers.is_empty()
                    && copy.implicit_uses.is_empty()
                    && copy.implicit_defs.is_empty()
                    && !has_mem_access
                        .get(copy.id.0 as usize)
                        .copied()
                        .unwrap_or(false)
                    && !origin_index.has_other(copy.id, copy.operands[1].virtual_register)
                    && vreg_uses
                        .get(copy.operands[1].virtual_register.0 as usize)
                        .copied()
                        .unwrap_or(0)
                        == 1
                    && vreg_defs
                        .get(copy.operands[1].virtual_register.0 as usize)
                        .copied()
                        .unwrap_or(0)
                        == 1
                    && let Some(src_meta) = function
                        .virtual_registers
                        .get(copy.operands[0].virtual_register.0 as usize)
                    && let Some(dst_meta) = function
                        .virtual_registers
                        .get(copy.operands[1].virtual_register.0 as usize)
                    && src_meta.class == dst_meta.class
                    && src_meta.scalar_type == dst_meta.scalar_type
                    && dst_meta.entry_fixed_view.is_none() =>
            {
                candidates.push(ReturnCandidate {
                    pos: block_pos,
                    ret_inst: instruction.clone(),
                    source_vreg: Some(copy.operands[0].virtual_register),
                    copy_prov: Some(copy.provenance.clone()),
                    psi_return_edge: *psi_return_edge,
                });
            }
            (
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
                | selected_instructions::selected_instruction_family!(integer_arithmetic),
                _,
            ) => {}
        }
    }
    if candidates.is_empty() {
        return false;
    }

    let mut changed = false;
    for a_pos in 0..function.blocks.len() {
        if removed[a_pos] {
            continue;
        }
        let SelectedTerminator::Jump {
            instruction: a_jump,
            successor: a_succ,
        } = &function.blocks[a_pos].terminator
        else {
            continue;
        };
        if !jump_instruction_is_plain(a_jump, has_mem_access)
            || has_live_structural_bindings(a_succ)
            || a_succ.structural_case.is_some()
        {
            continue;
        }
        let r_pos = id_to_pos
            .get(a_succ.block.0 as usize)
            .copied()
            .unwrap_or(usize::MAX);
        if r_pos == usize::MAX || r_pos == a_pos {
            continue;
        }
        let Ok(candidate_index) =
            candidates.binary_search_by_key(&r_pos, |candidate| candidate.pos)
        else {
            continue;
        };
        let candidate = &candidates[candidate_index];
        let r_id = function.blocks[r_pos].id;

        // Resolve the returned operand (if `ReturnScalar`) across `a_succ.bindings`.
        let resolved_operand = match candidate.source_vreg {
            None => {
                if has_live_value_bindings(a_succ) {
                    continue;
                }
                None
            }
            Some(ret_vreg) => {
                let Some(ret_reg_meta) = function.virtual_registers.get(ret_vreg.0 as usize) else {
                    continue;
                };
                let is_r_param = matches!(
                    ret_reg_meta.origin,
                    VirtualRegisterOrigin::BlockParameter { block, .. } if block == r_id
                );
                if is_r_param {
                    let mut live =
                        a_succ
                            .bindings
                            .iter()
                            .filter_map(|binding| match binding.transport {
                                SelectedValueTransport::Registers {
                                    argument,
                                    parameter,
                                } => Some((argument, parameter)),
                                SelectedValueTransport::Unused => None,
                            });
                    let Some((argument, parameter)) = live.next() else {
                        continue;
                    };
                    if live.next().is_some() || parameter != ret_vreg {
                        continue;
                    }
                    let Some(arg_meta) = function.virtual_registers.get(argument.0 as usize) else {
                        continue;
                    };
                    if arg_meta.class != ret_reg_meta.class
                        || arg_meta.scalar_type != ret_reg_meta.scalar_type
                        || !return_operand_compatible(
                            function,
                            argument,
                            candidate.ret_inst.operands[0].fixed_view,
                        )
                    {
                        continue;
                    }
                    Some(argument)
                } else {
                    if has_live_value_bindings(a_succ)
                        || (candidate.copy_prov.is_some()
                            && !return_operand_compatible(
                                function,
                                ret_vreg,
                                candidate.ret_inst.operands[0].fixed_view,
                            ))
                    {
                        continue;
                    }
                    Some(ret_vreg)
                }
            }
        };

        let mut ret_clone = candidate.ret_inst.clone();
        let mut combined = a_jump.provenance.clone();
        if let Some(edge) = a_succ.psi_edge {
            combined.edges.push(edge);
        }
        merge_work_settlements(&mut combined.work, a_succ.work.iter().copied());
        merge_provenance(&mut ret_clone.provenance, &combined);
        if let Some(copy_prov) = &candidate.copy_prov {
            merge_provenance(&mut ret_clone.provenance, copy_prov);
        }
        if !ret_clone.provenance.work_settles_only_claimed_sites() {
            continue;
        }
        ret_clone.id = SelectedInstructionId(*next_inst_id);
        *next_inst_id = next_inst_id.saturating_add(1);

        if let Some(mut arg_vreg) = resolved_operand {
            // Collapse trailing single-use forwarding copies (`EdgeTransfer`
            // snapshot + transfer `CopyI64`/`CopyFloat64`) directly into
            // `ReturnScalar(src)` so identical constant-return blocks expose a
            // clean `[MaterializeI64 -> v, ReturnScalar(v)]` shape.
            while let Some(last) = function.blocks[a_pos].instructions.last()
                && matches!(
                    last.kind,
                    SelectedInstructionKind::CopyI64 | SelectedInstructionKind::CopyFloat64
                )
                && last.operands.len() == 2
                && last.operands[0].access == RegisterOperandAccess::Use
                && last.operands[1].access == RegisterOperandAccess::Def
                && last.operands[0].fixed_view.is_none()
                && last.operands[1].fixed_view.is_none()
                && last.operands[0].tied_to.is_none()
                && last.operands[1].tied_to.is_none()
                && !last.operands[0].early_clobber
                && !last.operands[1].early_clobber
                && last.operands[1].virtual_register == arg_vreg
                && last.operands[0].virtual_register != arg_vreg
                && last.clobbers.is_empty()
                && last.implicit_uses.is_empty()
                && last.implicit_defs.is_empty()
                && !has_mem_access
                    .get(last.id.0 as usize)
                    .copied()
                    .unwrap_or(false)
                && !origin_index.has_other(last.id, arg_vreg)
                && vreg_uses.get(arg_vreg.0 as usize).copied().unwrap_or(0) == 1
                && vreg_defs.get(arg_vreg.0 as usize).copied().unwrap_or(0) == 1
                && let Some(dst_meta) = function.virtual_registers.get(arg_vreg.0 as usize)
                && dst_meta.entry_fixed_view.is_none()
                && !matches!(
                    dst_meta.origin,
                    VirtualRegisterOrigin::BlockParameter { .. }
                        | VirtualRegisterOrigin::SpillAddress { .. }
                        | VirtualRegisterOrigin::EntryParameter { .. }
                        | VirtualRegisterOrigin::StructuralParameter { .. }
                        | VirtualRegisterOrigin::ActivationOwner
                )
                && let src_vreg = last.operands[0].virtual_register
                && let Some(src_meta) = function.virtual_registers.get(src_vreg.0 as usize)
                && src_meta.class == dst_meta.class
                && src_meta.scalar_type == dst_meta.scalar_type
                && return_operand_compatible(function, src_vreg, ret_clone.operands[0].fixed_view)
            {
                let mut next_prov = ret_clone.provenance.clone();
                merge_provenance(&mut next_prov, &last.provenance);
                if !next_prov.work_settles_only_claimed_sites() {
                    break;
                }
                let _ = function.blocks[a_pos].instructions.pop().unwrap();
                ret_clone.provenance = next_prov;
                arg_vreg = src_vreg;
            }
            ret_clone.operands[0].virtual_register = arg_vreg;
        }

        function.blocks[a_pos].terminator = SelectedTerminator::Return {
            instruction: ret_clone,
            psi_return_edge: candidate.psi_return_edge,
        };
        changed = true;
    }

    if !changed {
        return false;
    }

    // Remove any candidate return block whose incoming edges all vanished.
    let mut still_referenced = vec![false; function.blocks.len()];
    for (block_pos, block) in function.blocks.iter().enumerate() {
        if removed[block_pos] {
            continue;
        }
        for succ in crate::instruction_selection::selection::transport::TerminatorSuccessors::from_terminator(&block.terminator) {
            let dest_pos = id_to_pos
                .get(succ.block.0 as usize)
                .copied()
                .unwrap_or(usize::MAX);
            if dest_pos != usize::MAX {
                still_referenced[dest_pos] = true;
            }
        }
    }
    let mut dead_return_blocks: Vec<SelectedBlockId> = Vec::new();
    for candidate in candidates {
        if !still_referenced[candidate.pos] {
            removed[candidate.pos] = true;
            dead_return_blocks.push(function.blocks[candidate.pos].id);
        }
    }
    if !dead_return_blocks.is_empty() {
        if dead_return_blocks.len() > 1 && !dead_return_blocks.is_sorted() {
            dead_return_blocks.sort_unstable();
        }
        for vreg in &mut function.virtual_registers {
            if let VirtualRegisterOrigin::BlockParameter { block, .. } = vreg.origin
                && dead_return_blocks.binary_search(&block).is_ok()
            {
                vreg.origin = VirtualRegisterOrigin::ActivationOwner;
            }
        }
    }
    true
}

/// Place conditional-fallthrough chains in `function.blocks` order so an
/// unconditional `Jump` targeting an unplaced chain root (especially a
/// single-predecessor `EdgeTransfer` block that `edge_transfers::prepare`
/// appends at the end of the function) sits immediately before its target.
///
/// Stage 12 `ordinary::derive_order` visits roots in `function.blocks` index
/// order and emits each conditional-fallthrough chain contiguously, and
/// `geometry::resolve_baseline_branches` elides any unconditional `Jump` whose
/// destination begins at the jump's own byte offset to zero bytes. Placing a
/// chain immediately before its unconditional jump target therefore turns
/// double-hop `A -> b E -> mov -> b B` transfers into inline `mov; b B` (or
/// zero-jump straight-line fallthrough when `B` is also unplaced) without
/// disturbing `EdgeTransfer` ownership or spill-recovery invariants.
pub(super) fn order_blocks_for_fallthrough(
    function: &mut SelectedFunction,
    scratch: &mut super::FallthroughOrderScratch,
) -> bool {
    const NONE_POS: u32 = u32::MAX;
    let count = function.blocks.len();
    if count <= 1 || count >= NONE_POS as usize {
        return false;
    }
    let max_block_id = function
        .blocks
        .iter()
        .map(|block| block.id.0 as usize)
        .max()
        .unwrap_or(0);
    scratch.id_to_pos.reset();
    scratch.id_to_pos.resize(max_block_id + 1, NONE_POS);
    let id_to_pos = &mut *scratch.id_to_pos;
    for (block_pos, block) in function.blocks.iter().enumerate() {
        let slot = &mut id_to_pos[block.id.0 as usize];
        if *slot != NONE_POS {
            return false;
        }
        *slot = block_pos as u32;
    }
    let entry_pos_u32 = id_to_pos
        .get(function.entry_block.0 as usize)
        .copied()
        .unwrap_or(NONE_POS);
    if entry_pos_u32 == NONE_POS {
        return false;
    }
    let entry_pos = entry_pos_u32 as usize;

    scratch.ft_next.reset();
    scratch.ft_next.resize(count, NONE_POS);
    let ft_next = &mut *scratch.ft_next;
    scratch.ft_prev.reset();
    scratch.ft_prev.resize(count, NONE_POS);
    let ft_prev = &mut *scratch.ft_prev;
    for (block_pos, block) in function.blocks.iter().enumerate() {
        if !is_conditional_branch(&block.terminator) {
            continue;
        }
        let successors = crate::instruction_selection::selection::transport::TerminatorSuccessors::from_terminator(&block.terminator);
        let Some(ft) = successors.get(1) else {
            return false;
        };
        let dst_u32 = id_to_pos
            .get(ft.block.0 as usize)
            .copied()
            .unwrap_or(NONE_POS);
        if dst_u32 == NONE_POS
            || dst_u32 as usize == block_pos
            || dst_u32 == entry_pos_u32
            || ft_prev[dst_u32 as usize] != NONE_POS
        {
            return false;
        }
        ft_next[block_pos] = dst_u32;
        ft_prev[dst_u32 as usize] = block_pos as u32;
    }
    if ft_prev[entry_pos] != NONE_POS {
        return false;
    }

    // Decompose into atomic conditional-fallthrough chains and verify every
    // block belongs to an acyclic chain (matching Stage 12 `derive_order`).
    let visited = scratch.visited.zeroed(count);
    scratch.chain_tail.reset();
    scratch.chain_tail.resize(count, NONE_POS);
    let chain_tail = &mut *scratch.chain_tail;
    let mut visited_count = 0usize;
    for root in 0..count {
        if ft_prev[root] != NONE_POS {
            continue;
        }
        let mut current = root;
        loop {
            if visited[current] {
                return false;
            }
            visited[current] = true;
            visited_count += 1;
            let next = ft_next[current];
            if next != NONE_POS {
                current = next as usize;
            } else {
                chain_tail[root] = current as u32;
                break;
            }
        }
    }
    if visited_count != count {
        return false;
    }

    // Record each chain's preferred next root when its tail ends in an
    // unconditional `Jump` to another chain root.
    scratch.jump_next_root.reset();
    scratch.jump_next_root.resize(count, NONE_POS);
    let jump_next_root = &mut *scratch.jump_next_root;
    let remaining_jump_preds = scratch.remaining_jump_preds.zeroed(count);
    for root in 0..count {
        if ft_prev[root] != NONE_POS {
            continue;
        }
        let tail = chain_tail[root] as usize;
        if let SelectedTerminator::Jump { successor, .. } = &function.blocks[tail].terminator {
            let target_u32 = id_to_pos
                .get(successor.block.0 as usize)
                .copied()
                .unwrap_or(NONE_POS);
            if target_u32 != NONE_POS
                && target_u32 != entry_pos_u32
                && target_u32 as usize != root
                && ft_prev[target_u32 as usize] == NONE_POS
            {
                jump_next_root[root] = target_u32;
                let target = target_u32 as usize;
                remaining_jump_preds[target] = remaining_jump_preds[target].saturating_add(1);
            }
        }
    }

    scratch.order.reset();
    let order = &mut scratch.order;
    let root_placed = scratch.root_placed.zeroed(count);
    // Whenever `emit_chain` decrements `remaining_jump_preds[next_root]`, it
    // immediately places `next_root` if unplaced, so no unplaced root behind
    // `min_ready_root_hint` can ever transition to `remaining_jump_preds == 0`.
    let mut min_ready_root_hint = 0usize;
    let mut min_unplaced_root_hint = 0usize;
    let emit_chain = |start_root: usize,
                      order: &mut crate::graph_scratch::Slab<usize>,
                      root_placed: &mut [bool],
                      remaining_jump_preds: &mut [u32]| {
        let mut cur_root = start_root;
        loop {
            root_placed[cur_root] = true;
            let mut cursor = cur_root as u32;
            while cursor != NONE_POS {
                let block_pos = cursor as usize;
                order.push(block_pos);
                cursor = ft_next[block_pos];
            }
            let next_root_u32 = jump_next_root[cur_root];
            if next_root_u32 != NONE_POS {
                let next_root = next_root_u32 as usize;
                remaining_jump_preds[next_root] = remaining_jump_preds[next_root].saturating_sub(1);
                if !root_placed[next_root] {
                    cur_root = next_root;
                    continue;
                }
            }
            break;
        }
    };

    emit_chain(entry_pos, order, root_placed, remaining_jump_preds);
    while order.len() < count {
        // Prefer an unplaced root with no unplaced predecessor chain jumping
        // to it (so an `EdgeTransfer` block stays paired after its source).
        let next_root = if let Some(ready) = (min_ready_root_hint..count).find(|&root_index| {
            ft_prev[root_index] == NONE_POS
                && !root_placed[root_index]
                && remaining_jump_preds[root_index] == 0
        }) {
            min_ready_root_hint = ready + 1;
            Some(ready)
        } else {
            let fallback = (min_unplaced_root_hint..count)
                .find(|&root_index| ft_prev[root_index] == NONE_POS && !root_placed[root_index]);
            if let Some(root_index) = fallback {
                min_unplaced_root_hint = root_index + 1;
            }
            fallback
        };
        let Some(next_root) = next_root else {
            return false;
        };
        emit_chain(next_root, order, root_placed, remaining_jump_preds);
    }

    if order
        .iter()
        .enumerate()
        .all(|(new_pos, &old_pos)| new_pos == old_pos)
    {
        return false;
    }

    // Apply `order` in-place via cycle decomposition (`new[i] = old[order[i]]`).
    let done = scratch.done.zeroed(count);
    let mut rows: Vec<&mut selected_instructions::SelectedBlock> =
        function.blocks.iter_mut().collect();
    for start in 0..count {
        if done[start] || order[start] == start {
            done[start] = true;
            continue;
        }
        let mut current = start;
        done[current] = true;
        loop {
            let next = order[current];
            if next == start {
                break;
            }
            let (low_pos, high_pos) = if current < next {
                (current, next)
            } else {
                (next, current)
            };
            let (left, right) = rows.split_at_mut(high_pos);
            std::mem::swap(&mut *left[low_pos], &mut *right[0]);
            done[next] = true;
            current = next;
        }
    }
    true
}
