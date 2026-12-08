use super::{
    CfgDominators, InstructionAccessIndex, RegisterUsage, append_merged_provenance,
    apply_substitutions, collect_edge_transported_registers, flush_merged_terminator_provenance,
    is_entry_fixed, is_non_writing_instruction, is_plain_store_with_explicit_writes,
    remove_deleted_instructions, resolve_substitution, same_register_class_and_type,
    terminator_accepts_merged_provenance, terminator_is_pure_transfer,
};
use register_model::RegisterOperandAccess;
use selected_instructions::{
    FrameStorageSlotId, LocalStorageSlotId, SelectedAddressBase, SelectedBoundarySettlementPayload,
    SelectedCaseDispatchSource, SelectedCasePayloadTransport, SelectedFunction,
    SelectedInstructionKind, SelectedMemoryAccessRole, SelectedStructuralTransport,
    SelectedTerminator, SelectedValueTransport, VirtualRegisterId, VirtualRegisterOrigin,
    terminator_instruction, terminator_successors,
};
use semantic_vocabulary::{IeeeFloatFormat, IntegerSign, IntegerValue, ScalarType};

#[derive(Clone, Copy)]
struct TrackedLocalValue {
    slot: LocalStorageSlotId,
    offset: u32,
    size: u32,
    register: VirtualRegisterId,
    /// `true` when `register` was produced by an exact-width `Load{8,16,32,64}`,
    /// so its upper carrier bits already match a same-width reload even for
    /// signed narrow integer types.
    from_exact_load: bool,
}

fn load_byte_size_and_offset(kind: SelectedInstructionKind) -> Option<(u32, u32)> {
    match kind {
        SelectedInstructionKind::Load8 { byte_offset } => Some((1, byte_offset)),
        SelectedInstructionKind::Load16 { byte_offset } => Some((2, byte_offset)),
        SelectedInstructionKind::Load32 { byte_offset } => Some((4, byte_offset)),
        SelectedInstructionKind::Load64 { byte_offset } => Some((8, byte_offset)),
        _ => None,
    }
}

fn zero_extended_width_for_constant(value: IntegerValue) -> u8 {
    let unsigned = match value {
        IntegerValue::Unsigned(v) => v,
        IntegerValue::Signed(v) if v >= 0 => v as u128,
        IntegerValue::Signed(_) => return 8,
    };
    if unsigned <= u128::from(u8::MAX) {
        1
    } else if unsigned <= u128::from(u16::MAX) {
        2
    } else if unsigned <= u128::from(u32::MAX) {
        4
    } else {
        8
    }
}

fn compute_known_zero_extended_bytes(
    function: &SelectedFunction,
    usage: &RegisterUsage,
) -> Vec<u8> {
    let vreg_count = function.virtual_registers.len();
    let mut width: Vec<u8> = function
        .virtual_registers
        .iter()
        .map(|vreg| match vreg.scalar_type {
            ScalarType::Boolean => 1,
            ScalarType::Integer(int) if int.sign() == IntegerSign::Unsigned => match int.bits() {
                Some(8) => 1,
                Some(16) => 2,
                Some(32) => 4,
                _ => 8,
            },
            ScalarType::IeeeFloat(IeeeFloatFormat::Binary32) => 4,
            _ => 8,
        })
        .collect();
    let mut copy_edges: Vec<(VirtualRegisterId, VirtualRegisterId)> = Vec::new();
    for block in &function.blocks {
        for inst in &block.instructions {
            match inst.kind {
                SelectedInstructionKind::MaterializeI64 { value }
                    if inst.operands.len() == 1
                        && inst.operands[0].access == RegisterOperandAccess::Def
                        && inst.operands[0].fixed_view.is_none()
                        && inst.implicit_defs.is_empty() =>
                {
                    let dst = inst.operands[0].virtual_register;
                    if usage.is_ssa_value(dst) && (dst.0 as usize) < vreg_count {
                        let w = zero_extended_width_for_constant(value);
                        width[dst.0 as usize] = width[dst.0 as usize].min(w);
                    }
                }
                SelectedInstructionKind::Load8 { .. }
                | SelectedInstructionKind::Load16 { .. }
                | SelectedInstructionKind::Load32 { .. }
                    if inst.operands.len() == 2
                        && inst.operands[1].access == RegisterOperandAccess::Def
                        && inst.operands[1].fixed_view.is_none()
                        && inst.implicit_defs.is_empty() =>
                {
                    let dst = inst.operands[1].virtual_register;
                    if usage.is_ssa_value(dst) && (dst.0 as usize) < vreg_count {
                        let w = match inst.kind {
                            SelectedInstructionKind::Load8 { .. } => 1,
                            SelectedInstructionKind::Load16 { .. } => 2,
                            _ => 4,
                        };
                        width[dst.0 as usize] = width[dst.0 as usize].min(w);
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
                        && inst.clobbers.is_empty()
                        && inst.implicit_defs.is_empty()
                        && inst.implicit_uses.is_empty() =>
                {
                    let src = inst.operands[0].virtual_register;
                    let dst = inst.operands[1].virtual_register;
                    if usage.is_ssa_value(dst) {
                        copy_edges.push((src, dst));
                    }
                }
                _ => {}
            }
        }
    }
    loop {
        let mut changed = false;
        for &(src, dst) in &copy_edges {
            if let (Some(&src_w), Some(dst_w)) =
                (width.get(src.0 as usize), width.get(dst.0 as usize))
                && src_w < *dst_w
            {
                width[dst.0 as usize] = src_w;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    width
}

fn can_take_return_fixed_use(function: &SelectedFunction, reg: VirtualRegisterId) -> bool {
    let Some(vreg) = function.virtual_registers.get(reg.0 as usize) else {
        return false;
    };
    !matches!(
        vreg.origin,
        VirtualRegisterOrigin::InstructionScratch { .. } | VirtualRegisterOrigin::ActivationOwner
    )
}

/// Counts fixed-view uses of each register inside `SelectedTerminator::Return`
/// and marks registers that have any fixed-view operand outside `Return`.
fn analyze_fixed_uses(function: &SelectedFunction) -> (Vec<bool>, Vec<u32>) {
    let n = function.virtual_registers.len();
    let mut non_return_fixed = vec![false; n];
    let mut return_fixed_uses = vec![0u32; n];
    for block in &function.blocks {
        for inst in &block.instructions {
            for op in &inst.operands {
                if op.fixed_view.is_some()
                    && let Some(slot) = non_return_fixed.get_mut(op.virtual_register.0 as usize)
                {
                    *slot = true;
                }
            }
        }
        let is_return = matches!(block.terminator, SelectedTerminator::Return { .. });
        for op in &terminator_instruction(&block.terminator).operands {
            if op.fixed_view.is_some() {
                let idx = op.virtual_register.0 as usize;
                if idx < n {
                    if is_return && op.access == RegisterOperandAccess::Use {
                        return_fixed_uses[idx] = return_fixed_uses[idx].saturating_add(1);
                    } else {
                        non_return_fixed[idx] = true;
                    }
                }
            }
        }
    }
    (non_return_fixed, return_fixed_uses)
}

fn invalidate_range(
    stored: &mut Vec<TrackedLocalValue>,
    slot: LocalStorageSlotId,
    offset: u32,
    size: u32,
) {
    let end = offset.saturating_add(size);
    stored.retain(|entry| {
        !(entry.slot == slot
            && entry.offset < end
            && offset < entry.offset.saturating_add(entry.size))
    });
}

/// Forward local-slot stores (`Store64` and 1/2/4/8-byte `Store` writes through
/// a local-slot `FrameAddress` / `AddressOffset`) and repeated exact-width local
/// loads into later `Load8`/`Load16`/`Load32`/`Load64` reads of the same
/// `(slot, offset, width)` within the same block or across single-predecessor
/// pure control-flow edges when no intervening call, opaque write, or
/// overlapping store can alter that slot.
pub(super) fn forward_local_slot_loads(function: &mut SelectedFunction) -> bool {
    let vreg_count = function.virtual_registers.len();
    if vreg_count == 0 {
        return false;
    }
    let mut has_local_addr = false;
    let mut has_local_load = false;
    for block in &function.blocks {
        for inst in &block.instructions {
            match inst.kind {
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(_),
                    ..
                } => has_local_addr = true,
                SelectedInstructionKind::Load8 { .. }
                | SelectedInstructionKind::Load16 { .. }
                | SelectedInstructionKind::Load32 { .. }
                | SelectedInstructionKind::Load64 { .. } => has_local_load = true,
                _ => {}
            }
            if has_local_addr && has_local_load {
                break;
            }
        }
        if has_local_addr && has_local_load {
            break;
        }
    }
    if !has_local_addr || !has_local_load {
        return false;
    }

    let inst_accesses = InstructionAccessIndex::new(function);
    let usage = RegisterUsage::new(function);
    let edge_transported = collect_edge_transported_registers(function);
    let known_zero_ext_bytes = compute_known_zero_extended_bytes(function, &usage);
    let (non_return_fixed, return_fixed_uses) = analyze_fixed_uses(function);
    let mut fixed_use_assigned: Vec<bool> = (0..vreg_count)
        .map(|i| usage.has_fixed_operand(VirtualRegisterId(i as u32)))
        .collect();

    // Map every SSA `FrameAddress { slot: Local(slot), byte_offset }` (and SSA
    // `CopyI64` / `AddressOffset` derivations of it) to `(slot, byte_offset)`,
    // and track SSA pointers derived from entry `StructuralParameter`s (which
    // point to caller-owned storage and cannot alias any function-local slot).
    let mut local_addr: Vec<Option<(LocalStorageSlotId, u32)>> = vec![None; vreg_count];
    let mut param_ptr: Vec<bool> = vec![false; vreg_count];
    for vreg in &function.virtual_registers {
        if matches!(
            vreg.origin,
            VirtualRegisterOrigin::StructuralParameter { .. }
        ) && usage.is_ssa_value(vreg.id)
            && (vreg.id.0 as usize) < vreg_count
        {
            param_ptr[vreg.id.0 as usize] = true;
        }
    }
    let mut addr_edges: Vec<(VirtualRegisterId, VirtualRegisterId, u32)> = Vec::new();
    let mut param_edges: Vec<(VirtualRegisterId, VirtualRegisterId)> = Vec::new();
    for block in &function.blocks {
        for inst in &block.instructions {
            match inst.kind {
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset,
                } if inst.operands.len() == 1
                    && inst.operands[0].access == RegisterOperandAccess::Def
                    && inst.operands[0].fixed_view.is_none()
                    && inst.implicit_defs.is_empty() =>
                {
                    let dst = inst.operands[0].virtual_register;
                    if usage.is_ssa_value(dst) && (dst.0 as usize) < vreg_count {
                        local_addr[dst.0 as usize] = Some((slot, byte_offset));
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
                        && inst.clobbers.is_empty()
                        && inst.implicit_defs.is_empty()
                        && inst.implicit_uses.is_empty() =>
                {
                    let src = inst.operands[0].virtual_register;
                    let dst = inst.operands[1].virtual_register;
                    if usage.is_ssa_value(dst) {
                        addr_edges.push((src, dst, 0));
                        param_edges.push((src, dst));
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
                        && inst.clobbers.is_empty()
                        && inst.implicit_defs.is_empty()
                        && inst.implicit_uses.is_empty() =>
                {
                    let src = inst.operands[0].virtual_register;
                    let dst = inst.operands[1].virtual_register;
                    if usage.is_ssa_value(dst) {
                        addr_edges.push((src, dst, byte_offset));
                        param_edges.push((src, dst));
                    }
                }
                SelectedInstructionKind::ByteViewAddress
                | SelectedInstructionKind::AddShiftedLeftI64 { .. }
                | SelectedInstructionKind::ShiftedAluI64 {
                    op: selected_instructions::ShiftedAluOp::Add,
                    ..
                } if inst.operands.len() == 3
                    && inst.operands[0].access == RegisterOperandAccess::Use
                    && inst.operands[2].access == RegisterOperandAccess::Def
                    && inst.operands[0].fixed_view.is_none()
                    && inst.operands[2].fixed_view.is_none()
                    && inst.operands[0].tied_to.is_none()
                    && inst.operands[2].tied_to.is_none()
                    && inst.clobbers.is_empty()
                    && inst.implicit_defs.is_empty()
                    && inst.implicit_uses.is_empty() =>
                {
                    let src = inst.operands[0].virtual_register;
                    let dst = inst.operands[2].virtual_register;
                    if usage.is_ssa_value(dst) {
                        param_edges.push((src, dst));
                    }
                }
                SelectedInstructionKind::MultiplyAddI64
                    if inst.operands.len() == 4
                        && inst.operands[2].access == RegisterOperandAccess::Use
                        && inst.operands[3].access == RegisterOperandAccess::Def
                        && inst.operands[2].fixed_view.is_none()
                        && inst.operands[3].fixed_view.is_none()
                        && inst.operands[2].tied_to.is_none()
                        && inst.operands[3].tied_to.is_none()
                        && inst.clobbers.is_empty()
                        && inst.implicit_defs.is_empty()
                        && inst.implicit_uses.is_empty() =>
                {
                    let src = inst.operands[2].virtual_register;
                    let dst = inst.operands[3].virtual_register;
                    if usage.is_ssa_value(dst) {
                        param_edges.push((src, dst));
                    }
                }
                _ => {}
            }
        }
    }
    loop {
        let mut changed = false;
        for &(src, dst, delta) in &addr_edges {
            let dst_idx = dst.0 as usize;
            if dst_idx < vreg_count
                && local_addr[dst_idx].is_none()
                && let Some((slot, off)) = local_addr.get(src.0 as usize).copied().flatten()
                && let Some(new_off) = off.checked_add(delta)
            {
                local_addr[dst_idx] = Some((slot, new_off));
                changed = true;
            }
        }
        for &(src, dst) in &param_edges {
            let dst_idx = dst.0 as usize;
            if dst_idx < vreg_count
                && !param_ptr[dst_idx]
                && param_ptr.get(src.0 as usize).copied().unwrap_or(false)
            {
                param_ptr[dst_idx] = true;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    let cfg = CfgDominators::compute(function);
    let max_block_id = function
        .blocks
        .iter()
        .map(|b| b.id.0 as usize + 1)
        .max()
        .unwrap_or(0);
    let mut id_to_idx = vec![usize::MAX; max_block_id];
    for (idx, block) in function.blocks.iter().enumerate() {
        id_to_idx[block.id.0 as usize] = idx;
    }
    let mut edge_pred_counts = vec![0u32; function.blocks.len()];
    for block in &function.blocks {
        for succ in terminator_successors(&block.terminator) {
            let s_idx = id_to_idx
                .get(succ.block.0 as usize)
                .copied()
                .unwrap_or(usize::MAX);
            if s_idx < edge_pred_counts.len() {
                edge_pred_counts[s_idx] = edge_pred_counts[s_idx].saturating_add(1);
            }
        }
    }

    let max_inst_id = function
        .blocks
        .iter()
        .flat_map(|b| b.instructions.iter())
        .map(|i| i.id.0 as usize + 1)
        .max()
        .unwrap_or(0);
    let mut substitutions: Vec<Option<VirtualRegisterId>> = vec![None; vreg_count];
    let mut deleted = vec![false; max_inst_id];
    let mut merged_term_prov: Vec<
        Option<selected_instructions::SelectedInstructionProvenanceData>,
    > = vec![None; function.blocks.len()];
    let mut any_forwarded = false;

    struct ForwardCtx<'a> {
        function: &'a SelectedFunction,
        inst_accesses: &'a InstructionAccessIndex,
        usage: &'a RegisterUsage,
        edge_transported: &'a [bool],
        known_zero_ext_bytes: &'a [u8],
        non_return_fixed: &'a [bool],
        return_fixed_uses: &'a [u32],
        fixed_use_assigned: &'a mut [bool],
        local_addr: &'a [Option<(LocalStorageSlotId, u32)>],
        param_ptr: &'a [bool],
        cfg: &'a CfgDominators,
        edge_pred_counts: &'a [u32],
        substitutions: &'a mut [Option<VirtualRegisterId>],
        deleted: &'a mut [bool],
        merged_term_prov:
            &'a mut [Option<selected_instructions::SelectedInstructionProvenanceData>],
        any_forwarded: &'a mut bool,
    }

    fn scan_block(block_idx: usize, stored: &mut Vec<TrackedLocalValue>, ctx: &mut ForwardCtx<'_>) {
        let block = &ctx.function.blocks[block_idx];
        let term_accepts_prov = terminator_accepts_merged_provenance(&block.terminator);
        for inst in &block.instructions {
            match inst.kind {
                SelectedInstructionKind::Store64 {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset,
                } => {
                    invalidate_range(stored, slot, byte_offset, 8);
                    if !inst.operands.is_empty()
                        && inst.operands[0].access == RegisterOperandAccess::Use
                        && inst.operands[0].fixed_view.is_none()
                        && inst.operands[0].tied_to.is_none()
                        && inst.implicit_defs.is_empty()
                    {
                        let val = resolve_substitution(
                            inst.operands[0].virtual_register,
                            ctx.substitutions,
                        );
                        if (ctx.usage.is_ssa_value(val) || ctx.usage.is_edge_only_parameter(val))
                            && !is_entry_fixed(ctx.function, val)
                            && !ctx.usage.has_tied_use(val)
                            && !ctx.usage.has_fixed_operand(val)
                        {
                            stored.push(TrackedLocalValue {
                                slot,
                                offset: byte_offset,
                                size: 8,
                                register: val,
                                from_exact_load: false,
                            });
                        }
                    }
                    continue;
                }
                SelectedInstructionKind::Store {
                    byte_offset,
                    byte_size,
                } if inst.operands.len() == 2
                    && inst.operands[0].access == RegisterOperandAccess::Use
                    && inst.operands[1].access == RegisterOperandAccess::Use
                    && inst.clobbers.is_empty()
                    && inst.implicit_defs.is_empty() =>
                {
                    let ptr =
                        resolve_substitution(inst.operands[0].virtual_register, ctx.substitutions);
                    if let Some((slot, addr_off)) =
                        ctx.local_addr.get(ptr.0 as usize).copied().flatten()
                        && let Some(total_off) = addr_off.checked_add(byte_offset)
                    {
                        let size = u32::from(byte_size);
                        invalidate_range(stored, slot, total_off, size);
                        if matches!(byte_size, 1 | 2 | 4 | 8)
                            && inst.operands[1].fixed_view.is_none()
                            && inst.operands[1].tied_to.is_none()
                        {
                            let val = resolve_substitution(
                                inst.operands[1].virtual_register,
                                ctx.substitutions,
                            );
                            if (ctx.usage.is_ssa_value(val)
                                || ctx.usage.is_edge_only_parameter(val))
                                && !is_entry_fixed(ctx.function, val)
                                && !ctx.usage.has_tied_use(val)
                                && !ctx.usage.has_fixed_operand(val)
                            {
                                stored.push(TrackedLocalValue {
                                    slot,
                                    offset: total_off,
                                    size,
                                    register: val,
                                    from_exact_load: false,
                                });
                            }
                        }
                        continue;
                    }
                }
                _ => {}
            }

            if let Some((load_size, load_off)) = load_byte_size_and_offset(inst.kind)
                && inst.operands.len() == 2
                && inst.operands[0].access == RegisterOperandAccess::Use
                && inst.operands[1].access == RegisterOperandAccess::Def
                && inst.operands[0].fixed_view.is_none()
                && inst.operands[1].fixed_view.is_none()
                && inst.operands[0].tied_to.is_none()
                && inst.operands[1].tied_to.is_none()
                && inst.clobbers.is_empty()
                && inst.implicit_defs.is_empty()
                && inst.implicit_uses.is_empty()
            {
                let base =
                    resolve_substitution(inst.operands[0].virtual_register, ctx.substitutions);
                let dst = inst.operands[1].virtual_register;
                if let Some((slot, addr_off)) =
                    ctx.local_addr.get(base.0 as usize).copied().flatten()
                    && let Some(total_off) = addr_off.checked_add(load_off)
                {
                    let dst_return_fixed_uses = ctx
                        .return_fixed_uses
                        .get(dst.0 as usize)
                        .copied()
                        .unwrap_or(0);
                    let dst_only_unfixed_or_single_return_fixed = !ctx
                        .non_return_fixed
                        .get(dst.0 as usize)
                        .copied()
                        .unwrap_or(true)
                        && dst_return_fixed_uses <= 1;
                    let can_forward = inst.provenance.edges.is_empty()
                        && (term_accepts_prov
                            || (inst.provenance.work.is_empty()
                                && inst.provenance.obligations.is_empty()))
                        && ctx.usage.is_ssa_value(dst)
                        && !is_entry_fixed(ctx.function, dst)
                        && !ctx.usage.has_tied_use(dst)
                        && dst_only_unfixed_or_single_return_fixed
                        && !ctx
                            .edge_transported
                            .get(dst.0 as usize)
                            .copied()
                            .unwrap_or(true);
                    let needs_return_fixed = dst_return_fixed_uses > 0;
                    if can_forward
                        && let Some(entry) = stored.iter().copied().find(|entry| {
                            entry.slot == slot
                                && entry.offset == total_off
                                && entry.size == load_size
                                && same_register_class_and_type(ctx.function, entry.register, dst)
                                && (entry.from_exact_load
                                    || load_size == 8
                                    || u32::from(
                                        ctx.known_zero_ext_bytes
                                            .get(entry.register.0 as usize)
                                            .copied()
                                            .unwrap_or(8),
                                    ) <= load_size)
                                && (!needs_return_fixed
                                    || (can_take_return_fixed_use(ctx.function, entry.register)
                                        && !ctx
                                            .fixed_use_assigned
                                            .get(entry.register.0 as usize)
                                            .copied()
                                            .unwrap_or(true)))
                        })
                    {
                        if needs_return_fixed
                            && let Some(flag) =
                                ctx.fixed_use_assigned.get_mut(entry.register.0 as usize)
                        {
                            *flag = true;
                        }
                        ctx.substitutions[dst.0 as usize] = Some(entry.register);
                        ctx.deleted[inst.id.0 as usize] = true;
                        *ctx.any_forwarded = true;
                        if term_accepts_prov {
                            append_merged_provenance(&mut ctx.merged_term_prov[block_idx], inst);
                        }
                        continue;
                    }
                    // Record unforwarded local loads so later identical reads in
                    // the same block or single-predecessor children reuse `dst`.
                    stored.retain(|entry| entry.register != dst);
                    if ctx.usage.is_ssa_value(dst)
                        && !is_entry_fixed(ctx.function, dst)
                        && !ctx.usage.has_tied_use(dst)
                        && !ctx.usage.has_fixed_operand(dst)
                    {
                        stored.retain(|entry| {
                            !(entry.slot == slot
                                && entry.offset == total_off
                                && entry.size == load_size)
                        });
                        stored.push(TrackedLocalValue {
                            slot,
                            offset: total_off,
                            size: load_size,
                            register: dst,
                            from_exact_load: true,
                        });
                    }
                    continue;
                }
            }

            if stored.is_empty() {
                continue;
            }
            for op in &inst.operands {
                if matches!(
                    op.access,
                    RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                ) {
                    stored.retain(|entry| entry.register != op.virtual_register);
                }
            }
            if is_non_writing_instruction(inst.kind) {
                continue;
            }
            if matches!(
                inst.kind,
                SelectedInstructionKind::Store { .. }
                    | SelectedInstructionKind::StoreEncodedScalar
                    | SelectedInstructionKind::StorePacked { .. }
                    | SelectedInstructionKind::PackedStore32 { .. }
                    | SelectedInstructionKind::PackedStore64 { .. }
                    | SelectedInstructionKind::PackedStore128 { .. }
                    | SelectedInstructionKind::PackedStore256 { .. }
            ) && inst.clobbers.is_empty()
                && inst.implicit_defs.is_empty()
                && let Some(ptr_op) = inst.operands.first()
                && ptr_op.access == RegisterOperandAccess::Use
            {
                let ptr = resolve_substitution(ptr_op.virtual_register, ctx.substitutions);
                if ctx.param_ptr.get(ptr.0 as usize).copied().unwrap_or(false) {
                    continue;
                }
            }
            let indices = ctx.inst_accesses.of(inst.id);
            if !is_plain_store_with_explicit_writes(
                inst.kind,
                &ctx.function.memory_accesses,
                indices,
            ) {
                stored.clear();
                continue;
            }
            for &idx in indices {
                match ctx.function.memory_accesses[idx].role {
                    SelectedMemoryAccessRole::WriteByteSequence { .. }
                    | SelectedMemoryAccessRole::WriteElementView { .. }
                    | SelectedMemoryAccessRole::WriteIndexedPrimitive { .. }
                    | SelectedMemoryAccessRole::WriteIndexedStructural { .. }
                    | SelectedMemoryAccessRole::WriteOutgoing { .. }
                    | SelectedMemoryAccessRole::ReadPlace
                    | SelectedMemoryAccessRole::ReadByteSequence { .. }
                    | SelectedMemoryAccessRole::ReadByteSpan { .. }
                    | SelectedMemoryAccessRole::ReadElementView { .. }
                    | SelectedMemoryAccessRole::ReadIndexedPrimitive { .. }
                    | SelectedMemoryAccessRole::AddressLocal { .. }
                    | SelectedMemoryAccessRole::AddressOutgoing { .. } => {}
                    SelectedMemoryAccessRole::WriteLocal { slot } => {
                        stored.retain(|entry| entry.slot != slot);
                    }
                    _ => {
                        stored.clear();
                        break;
                    }
                }
            }
        }
    }

    fn walk_dom_tree(
        block_idx: usize,
        mut stored: Vec<TrackedLocalValue>,
        ctx: &mut ForwardCtx<'_>,
        visited: &mut [bool],
    ) {
        visited[block_idx] = true;
        scan_block(block_idx, &mut stored, ctx);
        if ctx.cfg.dom_children[block_idx].is_empty() {
            return;
        }
        let block = &ctx.function.blocks[block_idx];
        let term = terminator_instruction(&block.terminator);
        let can_propagate = !stored.is_empty()
            && terminator_is_pure_transfer(&block.terminator)
            && term.clobbers.is_empty()
            && term.implicit_defs.is_empty()
            && ctx.inst_accesses.of(term.id).is_empty();
        if can_propagate {
            for op in &term.operands {
                if matches!(
                    op.access,
                    RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                ) {
                    stored.retain(|entry| entry.register != op.virtual_register);
                }
            }
        }
        let succs = if can_propagate && !stored.is_empty() {
            terminator_successors(&block.terminator)
        } else {
            Vec::new()
        };
        let entry_idx = ctx.cfg.entry_idx;
        let children = ctx.cfg.dom_children[block_idx].clone();
        for child_idx in children {
            let child_block_id = ctx.function.blocks[child_idx].id;
            let child_stored = if can_propagate
                && !stored.is_empty()
                && Some(child_idx) != entry_idx
                && ctx.edge_pred_counts[child_idx] == 1
                && let Some(succ) = succs.iter().find(|s| s.block == child_block_id)
            {
                let mut next = stored.clone();
                for binding in &succ.bindings {
                    if let SelectedValueTransport::Registers { parameter, .. } = binding.transport {
                        next.retain(|entry| entry.register != parameter);
                    }
                }
                if let Some(case) = &succ.structural_case {
                    for payload in &case.payloads {
                        match payload.transport {
                            SelectedCasePayloadTransport::Registers { parameter, .. }
                            | SelectedCasePayloadTransport::Unmaterialized { parameter } => {
                                next.retain(|entry| entry.register != parameter);
                            }
                            _ => {}
                        }
                    }
                }
                next
            } else {
                Vec::new()
            };
            walk_dom_tree(child_idx, child_stored, ctx, visited);
        }
    }

    let mut ctx = ForwardCtx {
        function,
        inst_accesses: &inst_accesses,
        usage: &usage,
        edge_transported: &edge_transported,
        known_zero_ext_bytes: &known_zero_ext_bytes,
        non_return_fixed: &non_return_fixed,
        return_fixed_uses: &return_fixed_uses,
        fixed_use_assigned: &mut fixed_use_assigned,
        local_addr: &local_addr,
        param_ptr: &param_ptr,
        cfg: &cfg,
        edge_pred_counts: &edge_pred_counts,
        substitutions: &mut substitutions,
        deleted: &mut deleted,
        merged_term_prov: &mut merged_term_prov,
        any_forwarded: &mut any_forwarded,
    };

    let mut visited = vec![false; function.blocks.len()];
    if let Some(entry_idx) = cfg.entry_idx {
        walk_dom_tree(entry_idx, Vec::new(), &mut ctx, &mut visited);
    }
    for (block_idx, &was_visited) in visited.iter().enumerate() {
        if !was_visited {
            let mut stored = Vec::new();
            scan_block(block_idx, &mut stored, &mut ctx);
        }
    }

    if !any_forwarded {
        return false;
    }

    // Resolve transitive substitution chains before rewriting uses.
    for i in 0..vreg_count {
        if let Some(target) = substitutions[i] {
            substitutions[i] = Some(resolve_substitution(target, &substitutions));
        }
    }
    apply_substitutions(function, &substitutions);
    flush_merged_terminator_provenance(function, merged_term_prov);
    remove_deleted_instructions(function, &deleted);
    true
}

fn is_range_covered(
    written: &[(LocalStorageSlotId, u32, u32)],
    slot: LocalStorageSlotId,
    start: u32,
    end: u32,
) -> bool {
    let width = end.saturating_sub(start);
    if width == 0 || width > 8 {
        return false;
    }
    let target_mask: u8 = if width == 8 {
        u8::MAX
    } else {
        (1u8 << width) - 1
    };
    let mut covered_mask: u8 = 0;
    for &(s, w_start, w_end) in written {
        if s != slot || w_end <= start || w_start >= end {
            continue;
        }
        let lo = w_start.max(start) - start;
        let hi = w_end.min(end) - start;
        for bit in lo..hi {
            covered_mask |= 1u8 << bit;
        }
        if covered_mask == target_mask {
            return true;
        }
    }
    false
}

/// Eliminate dead stores (`Store64` and 1/2/4/8-byte `Store`) to strictly
/// non-escaping `LocalStorageSlotId::Structural` slots when either:
/// 1. No load anywhere in the function overlaps the stored byte range (such as
///    local aggregate fields whose reads were forwarded into registers), or
/// 2. Later stores in the same block overwrite every byte of the stored range
///    before any overlapping load executes.
///
/// Also cleans up pure SSA `MaterializeI64` / `CopyI64` / `AddressOffset`
/// instructions that lose their last use as a result (leaving `FrameAddress`
/// and `AddressLocal` evidence rows intact for Stage 07/09).
pub(super) fn eliminate_dead_local_slot_stores(function: &mut SelectedFunction) -> bool {
    let vreg_count = function.virtual_registers.len();
    if vreg_count == 0 {
        return false;
    }
    let mut candidate_slots: Vec<LocalStorageSlotId> = Vec::new();
    for block in &function.blocks {
        for inst in &block.instructions {
            let slot = match inst.kind {
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot @ LocalStorageSlotId::Structural { .. }),
                    ..
                }
                | SelectedInstructionKind::Store64 {
                    slot: FrameStorageSlotId::Local(slot @ LocalStorageSlotId::Structural { .. }),
                    ..
                } => Some(slot),
                _ => None,
            };
            if let Some(slot) = slot
                && !candidate_slots.contains(&slot)
            {
                candidate_slots.push(slot);
            }
        }
    }
    if candidate_slots.is_empty() {
        return false;
    }

    let inst_accesses = InstructionAccessIndex::new(function);
    let usage = RegisterUsage::new(function);
    let edge_transported = collect_edge_transported_registers(function);

    let mut escaped = vec![false; candidate_slots.len()];
    let slot_index = |slots: &[LocalStorageSlotId], slot: LocalStorageSlotId| -> Option<usize> {
        slots.iter().position(|&s| s == slot)
    };
    let mark_escaped =
        |escaped: &mut [bool], slots: &[LocalStorageSlotId], slot: LocalStorageSlotId| {
            if let Some(idx) = slot_index(slots, slot) {
                escaped[idx] = true;
            }
        };

    // Slots named in boundary settlements (e.g. HostedReadByte) are observable.
    for settlement in &function.boundary_settlements {
        if let SelectedBoundarySettlementPayload::HostedReadByte {
            operation, result, ..
        } = &settlement.settlement
        {
            mark_escaped(
                &mut escaped,
                &candidate_slots,
                LocalStorageSlotId::Structural {
                    operation: *operation,
                    place: result.place,
                },
            );
        }
    }

    // Propagate SSA `FrameAddress(Local(slot), off)` through `CopyI64` and
    // `AddressOffset` chains; any malformed/non-SSA/overflowing derivation
    // marks its slot escaped.
    let mut local_addr: Vec<Option<(usize, u32)>> = vec![None; vreg_count];
    let mut addr_edges: Vec<(VirtualRegisterId, VirtualRegisterId, u32)> = Vec::new();
    for block in &function.blocks {
        for inst in &block.instructions {
            match inst.kind {
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset,
                } => {
                    if let Some(s_idx) = slot_index(&candidate_slots, slot) {
                        if inst.operands.len() == 1
                            && inst.operands[0].access == RegisterOperandAccess::Def
                            && inst.operands[0].fixed_view.is_none()
                            && inst.operands[0].tied_to.is_none()
                            && inst.implicit_defs.is_empty()
                        {
                            let dst = inst.operands[0].virtual_register;
                            if usage.is_ssa_value(dst)
                                && !is_entry_fixed(function, dst)
                                && (dst.0 as usize) < vreg_count
                            {
                                local_addr[dst.0 as usize] = Some((s_idx, byte_offset));
                            } else {
                                escaped[s_idx] = true;
                            }
                        } else {
                            escaped[s_idx] = true;
                        }
                    }
                }
                SelectedInstructionKind::Store64 {
                    slot: FrameStorageSlotId::Local(_),
                    ..
                } => {}
                SelectedInstructionKind::HostedReadByte { slot }
                | SelectedInstructionKind::HostedWriteByteI32 { slot }
                | SelectedInstructionKind::SaveFloatingControl { slot }
                | SelectedInstructionKind::RestoreFloatingControl { slot } => {
                    mark_escaped(&mut escaped, &candidate_slots, slot);
                }
                SelectedInstructionKind::CopyI64
                    if inst.operands.len() == 2
                        && inst.operands[0].access == RegisterOperandAccess::Use
                        && inst.operands[1].access == RegisterOperandAccess::Def
                        && inst.operands[0].fixed_view.is_none()
                        && inst.operands[1].fixed_view.is_none()
                        && inst.operands[0].tied_to.is_none()
                        && inst.operands[1].tied_to.is_none()
                        && inst.clobbers.is_empty()
                        && inst.implicit_defs.is_empty()
                        && inst.implicit_uses.is_empty() =>
                {
                    addr_edges.push((
                        inst.operands[0].virtual_register,
                        inst.operands[1].virtual_register,
                        0,
                    ));
                }
                SelectedInstructionKind::AddressOffset { byte_offset }
                    if inst.operands.len() == 2
                        && inst.operands[0].access == RegisterOperandAccess::Use
                        && inst.operands[1].access == RegisterOperandAccess::Def
                        && inst.operands[0].fixed_view.is_none()
                        && inst.operands[1].fixed_view.is_none()
                        && inst.operands[0].tied_to.is_none()
                        && inst.operands[1].tied_to.is_none()
                        && inst.clobbers.is_empty()
                        && inst.implicit_defs.is_empty()
                        && inst.implicit_uses.is_empty() =>
                {
                    addr_edges.push((
                        inst.operands[0].virtual_register,
                        inst.operands[1].virtual_register,
                        byte_offset,
                    ));
                }
                _ => {}
            }
        }
    }
    loop {
        let mut changed = false;
        for &(src, dst, delta) in &addr_edges {
            if let Some((s_idx, base_off)) = local_addr.get(src.0 as usize).copied().flatten() {
                let dst_idx = dst.0 as usize;
                if !usage.is_ssa_value(dst)
                    || is_entry_fixed(function, dst)
                    || dst_idx >= vreg_count
                {
                    escaped[s_idx] = true;
                    continue;
                }
                let Some(total_off) = base_off.checked_add(delta) else {
                    escaped[s_idx] = true;
                    continue;
                };
                if local_addr[dst_idx].is_none() {
                    local_addr[dst_idx] = Some((s_idx, total_off));
                    changed = true;
                } else if local_addr[dst_idx] != Some((s_idx, total_off)) {
                    escaped[s_idx] = true;
                    if let Some((other_idx, _)) = local_addr[dst_idx] {
                        escaped[other_idx] = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }

    // Any spill-address metadata pointing to a derived local address escapes it.
    for vreg in &function.virtual_registers {
        if let VirtualRegisterOrigin::SpillAddress { register, .. } = vreg.origin {
            if let Some((s_idx, _)) = local_addr.get(register.0 as usize).copied().flatten() {
                escaped[s_idx] = true;
            }
            if let Some((s_idx, _)) = local_addr.get(vreg.id.0 as usize).copied().flatten() {
                escaped[s_idx] = true;
            }
        }
    }

    // Inspect every use of every `local_addr` register and every terminator
    // structural binding/case to determine which slots stay strictly non-escaping,
    // and collect all read ranges `(start, end)` per slot.
    let max_inst_id = function
        .blocks
        .iter()
        .flat_map(|b| b.instructions.iter())
        .map(|i| i.id.0 as usize + 1)
        .max()
        .unwrap_or(0);
    let mut recognized_slot_inst = vec![false; max_inst_id];
    let mut slot_reads: Vec<Vec<(u32, u32)>> = vec![Vec::new(); candidate_slots.len()];

    for block in &function.blocks {
        for inst in &block.instructions {
            match inst.kind {
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot),
                    ..
                }
                | SelectedInstructionKind::Store64 {
                    slot: FrameStorageSlotId::Local(slot),
                    ..
                } if slot_index(&candidate_slots, slot).is_some() => {
                    recognized_slot_inst[inst.id.0 as usize] = true;
                    // For Store64, make sure we are not storing a local address itself.
                    if matches!(inst.kind, SelectedInstructionKind::Store64 { .. }) {
                        for op in &inst.operands {
                            if op.access != RegisterOperandAccess::Def
                                && let Some((s_idx, _)) = local_addr
                                    .get(op.virtual_register.0 as usize)
                                    .copied()
                                    .flatten()
                            {
                                escaped[s_idx] = true;
                            }
                        }
                    }
                    continue;
                }
                SelectedInstructionKind::CopyI64
                | SelectedInstructionKind::AddressOffset { .. }
                    if inst.operands.len() == 2
                        && inst.operands[0].access == RegisterOperandAccess::Use
                        && inst.operands[1].access == RegisterOperandAccess::Def
                        && inst.operands[0].fixed_view.is_none()
                        && inst.operands[1].fixed_view.is_none()
                        && inst.operands[0].tied_to.is_none()
                        && inst.operands[1].tied_to.is_none()
                        && inst.clobbers.is_empty()
                        && inst.implicit_defs.is_empty()
                        && inst.implicit_uses.is_empty() =>
                {
                    continue;
                }
                SelectedInstructionKind::Store {
                    byte_offset,
                    byte_size,
                } if matches!(byte_size, 1 | 2 | 4 | 8)
                    && inst.operands.len() == 2
                    && inst.operands[0].access == RegisterOperandAccess::Use
                    && inst.operands[1].access == RegisterOperandAccess::Use
                    && inst.operands[0].fixed_view.is_none()
                    && inst.operands[0].tied_to.is_none()
                    && inst.clobbers.is_empty()
                    && inst.implicit_defs.is_empty() =>
                {
                    // Operand 1 (value stored) must never leak a local address!
                    if let Some((val_slot, _)) = local_addr
                        .get(inst.operands[1].virtual_register.0 as usize)
                        .copied()
                        .flatten()
                    {
                        escaped[val_slot] = true;
                    }
                    if let Some((s_idx, addr_off)) = local_addr
                        .get(inst.operands[0].virtual_register.0 as usize)
                        .copied()
                        .flatten()
                    {
                        if addr_off
                            .checked_add(byte_offset)
                            .and_then(|o| o.checked_add(u32::from(byte_size)))
                            .is_some()
                        {
                            recognized_slot_inst[inst.id.0 as usize] = true;
                        } else {
                            escaped[s_idx] = true;
                        }
                    }
                    continue;
                }
                _ => {}
            }

            if let Some((load_size, load_off)) = load_byte_size_and_offset(inst.kind)
                && inst.operands.len() == 2
                && inst.operands[0].access == RegisterOperandAccess::Use
                && inst.operands[1].access == RegisterOperandAccess::Def
                && inst.operands[0].fixed_view.is_none()
                && inst.operands[0].tied_to.is_none()
                && inst.clobbers.is_empty()
                && inst.implicit_defs.is_empty()
            {
                if let Some((s_idx, addr_off)) = local_addr
                    .get(inst.operands[0].virtual_register.0 as usize)
                    .copied()
                    .flatten()
                {
                    if let Some(total_off) = addr_off.checked_add(load_off)
                        && let Some(end) = total_off.checked_add(load_size)
                    {
                        recognized_slot_inst[inst.id.0 as usize] = true;
                        slot_reads[s_idx].push((total_off, end));
                    } else {
                        escaped[s_idx] = true;
                    }
                }
                continue;
            }

            // Any other instruction touching a `local_addr` register escapes its slot.
            for op in &inst.operands {
                if let Some((s_idx, _)) = local_addr
                    .get(op.virtual_register.0 as usize)
                    .copied()
                    .flatten()
                {
                    escaped[s_idx] = true;
                }
            }
        }

        // Terminator operands and successor edges escape any local slot or address they touch.
        for op in &terminator_instruction(&block.terminator).operands {
            if let Some((s_idx, _)) = local_addr
                .get(op.virtual_register.0 as usize)
                .copied()
                .flatten()
            {
                escaped[s_idx] = true;
            }
        }
        for succ in terminator_successors(&block.terminator) {
            for binding in &succ.bindings {
                if let SelectedValueTransport::Registers {
                    argument,
                    parameter,
                } = binding.transport
                {
                    for reg in [argument, parameter] {
                        if let Some((s_idx, _)) = local_addr.get(reg.0 as usize).copied().flatten()
                        {
                            escaped[s_idx] = true;
                        }
                    }
                }
            }
            for binding in &succ.structural_bindings {
                match binding.transport {
                    SelectedStructuralTransport::Unused => {}
                    SelectedStructuralTransport::WholeValue {
                        argument,
                        destination,
                        ..
                    } => {
                        if let Some((s_idx, _)) =
                            local_addr.get(argument.0 as usize).copied().flatten()
                        {
                            escaped[s_idx] = true;
                        }
                        mark_escaped(&mut escaped, &candidate_slots, destination);
                    }
                    SelectedStructuralTransport::Address {
                        base, destination, ..
                    }
                    | SelectedStructuralTransport::ScalarReference {
                        base, destination, ..
                    } => {
                        match base {
                            SelectedAddressBase::Register(reg) => {
                                if let Some((s_idx, _)) =
                                    local_addr.get(reg.0 as usize).copied().flatten()
                                {
                                    escaped[s_idx] = true;
                                }
                            }
                            SelectedAddressBase::Local(slot) => {
                                mark_escaped(&mut escaped, &candidate_slots, slot);
                            }
                        }
                        mark_escaped(&mut escaped, &candidate_slots, destination);
                    }
                }
            }
            if let Some(case) = &succ.structural_case {
                match case.source {
                    SelectedCaseDispatchSource::Local { slot } => {
                        mark_escaped(&mut escaped, &candidate_slots, slot);
                    }
                    SelectedCaseDispatchSource::Borrowed { pointer, .. } => {
                        if let Some((s_idx, _)) =
                            local_addr.get(pointer.0 as usize).copied().flatten()
                        {
                            escaped[s_idx] = true;
                        }
                    }
                }
                for payload in &case.payloads {
                    if let SelectedCasePayloadTransport::Registers {
                        argument,
                        parameter,
                    } = payload.transport
                    {
                        for reg in [argument, parameter] {
                            if let Some((s_idx, _)) =
                                local_addr.get(reg.0 as usize).copied().flatten()
                            {
                                escaped[s_idx] = true;
                            }
                        }
                    }
                }
            }
        }
    }

    // Any unrecognized memory access referencing a candidate slot escapes it.
    for access in &function.memory_accesses {
        let slot = match access.role {
            SelectedMemoryAccessRole::ReadLocal { slot }
            | SelectedMemoryAccessRole::WriteLocal { slot } => Some(slot),
            _ => None,
        };
        if let Some(slot) = slot
            && let Some(s_idx) = slot_index(&candidate_slots, slot)
            && !recognized_slot_inst
                .get(access.instruction.0 as usize)
                .copied()
                .unwrap_or(false)
        {
            escaped[s_idx] = true;
        }
    }

    if escaped.iter().all(|&e| e) {
        return false;
    }

    let mut deleted = vec![false; max_inst_id];
    let mut merged_term_prov: Vec<
        Option<selected_instructions::SelectedInstructionProvenanceData>,
    > = vec![None; function.blocks.len()];
    let mut any_deleted = false;

    for (block_idx, block) in function.blocks.iter().enumerate() {
        let term_accepts_prov = terminator_accepts_merged_provenance(&block.terminator);
        let mut written_after: Vec<(LocalStorageSlotId, u32, u32)> = Vec::new();
        for inst in block.instructions.iter().rev() {
            if let Some((load_size, load_off)) = load_byte_size_and_offset(inst.kind)
                && inst.operands.len() == 2
                && let Some((s_idx, addr_off)) = local_addr
                    .get(inst.operands[0].virtual_register.0 as usize)
                    .copied()
                    .flatten()
                && !escaped[s_idx]
                && let Some(total_off) = addr_off.checked_add(load_off)
            {
                let slot = candidate_slots[s_idx];
                let load_end = total_off.saturating_add(load_size);
                written_after.retain(|&(s, w_start, w_end)| {
                    !(s == slot && w_start < load_end && total_off < w_end)
                });
                continue;
            }

            let store_target = match inst.kind {
                SelectedInstructionKind::Store64 {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset,
                } => slot_index(&candidate_slots, slot)
                    .filter(|&s_idx| !escaped[s_idx])
                    .and_then(|s_idx| {
                        byte_offset
                            .checked_add(8)
                            .map(|end| (s_idx, byte_offset, end))
                    }),
                SelectedInstructionKind::Store {
                    byte_offset,
                    byte_size,
                } if matches!(byte_size, 1 | 2 | 4 | 8) && inst.operands.len() == 2 => local_addr
                    .get(inst.operands[0].virtual_register.0 as usize)
                    .copied()
                    .flatten()
                    .filter(|&(s_idx, _)| !escaped[s_idx])
                    .and_then(|(s_idx, addr_off)| {
                        let start = addr_off.checked_add(byte_offset)?;
                        let end = start.checked_add(u32::from(byte_size))?;
                        Some((s_idx, start, end))
                    }),
                _ => None,
            };

            let Some((s_idx, start, end)) = store_target else {
                continue;
            };
            let slot = candidate_slots[s_idx];
            let dead_unread = !slot_reads[s_idx]
                .iter()
                .any(|&(r_start, r_end)| r_start < end && start < r_end);
            let dead_overwritten = is_range_covered(&written_after, slot, start, end);
            let can_delete = (dead_unread || dead_overwritten)
                && inst.clobbers.is_empty()
                && inst.implicit_defs.is_empty()
                && inst.implicit_uses.is_empty()
                && inst.provenance.edges.is_empty()
                && (term_accepts_prov
                    || (inst.provenance.operations.is_empty()
                        && inst.provenance.values.is_empty()
                        && inst.provenance.work.is_empty()
                        && inst.provenance.obligations.is_empty()));
            if can_delete {
                deleted[inst.id.0 as usize] = true;
                any_deleted = true;
                if term_accepts_prov {
                    append_merged_provenance(&mut merged_term_prov[block_idx], inst);
                }
            } else {
                written_after.push((slot, start, end));
            }
        }
    }

    if !any_deleted {
        return false;
    }

    // Clean up pure SSA producers (`MaterializeI64`, `CopyI64`, `AddressOffset`)
    // whose last uses were only the deleted dead stores. Leave `FrameAddress`
    // and its `AddressLocal` rows untouched for Stage 07/09.
    let mut live_usage = usage;
    for block in &function.blocks {
        for inst in &block.instructions {
            if deleted[inst.id.0 as usize] {
                for op in &inst.operands {
                    if op.access == RegisterOperandAccess::Use {
                        live_usage.decrement_use(op.virtual_register);
                    }
                }
            }
        }
    }
    for (block_idx, block) in function.blocks.iter().enumerate() {
        let term_accepts_prov = terminator_accepts_merged_provenance(&block.terminator);
        for inst in block.instructions.iter().rev() {
            if deleted[inst.id.0 as usize] {
                continue;
            }
            let def_reg = match inst.kind {
                SelectedInstructionKind::MaterializeI64 { .. }
                    if inst.operands.len() == 1
                        && inst.operands[0].access == RegisterOperandAccess::Def
                        && inst.operands[0].fixed_view.is_none()
                        && inst.operands[0].tied_to.is_none() =>
                {
                    inst.operands[0].virtual_register
                }
                SelectedInstructionKind::CopyI64
                | SelectedInstructionKind::AddressOffset { .. }
                    if inst.operands.len() == 2
                        && inst.operands[0].access == RegisterOperandAccess::Use
                        && inst.operands[1].access == RegisterOperandAccess::Def
                        && inst.operands[0].fixed_view.is_none()
                        && inst.operands[1].fixed_view.is_none()
                        && inst.operands[0].tied_to.is_none()
                        && inst.operands[1].tied_to.is_none() =>
                {
                    inst.operands[1].virtual_register
                }
                _ => continue,
            };
            if live_usage.uses_of(def_reg) == 0
                && live_usage.is_ssa_value(def_reg)
                && !is_entry_fixed(function, def_reg)
                && !edge_transported
                    .get(def_reg.0 as usize)
                    .copied()
                    .unwrap_or(true)
                && inst.clobbers.is_empty()
                && inst.implicit_defs.is_empty()
                && inst.implicit_uses.is_empty()
                && inst_accesses.of(inst.id).is_empty()
                && inst.provenance.edges.is_empty()
                && (term_accepts_prov
                    || (inst.provenance.operations.is_empty()
                        && inst.provenance.values.is_empty()
                        && inst.provenance.work.is_empty()
                        && inst.provenance.obligations.is_empty()))
            {
                deleted[inst.id.0 as usize] = true;
                if term_accepts_prov {
                    append_merged_provenance(&mut merged_term_prov[block_idx], inst);
                }
                for op in &inst.operands {
                    if op.access == RegisterOperandAccess::Use {
                        live_usage.decrement_use(op.virtual_register);
                    }
                }
            }
        }
    }

    flush_merged_terminator_provenance(function, merged_term_prov);
    remove_deleted_instructions(function, &deleted);
    true
}

#[cfg(test)]
mod tests {
    use super::super::cleanup;
    use super::super::tests::make_view_function;
    use register_model::{
        RegisterClassId, RegisterConstraintKey, RegisterOperandAccess, RegisterViewId,
    };
    use selected_instructions::{
        FrameStorageSlotId, LocalStorageSlotId, SelectedInstruction, SelectedInstructionId,
        SelectedInstructionKind, SelectedInstructionProvenance, SelectedMemoryAccess,
        SelectedMemoryAccessOrigin, SelectedMemoryAccessRole, SelectedOperand, SelectedTerminator,
        VirtualRegister, VirtualRegisterId, VirtualRegisterOrigin,
    };
    use semantic_vocabulary::{
        IntegerSign, IntegerType, IntegerValue, OperationId, PlaceId, ScalarType, ValueId,
    };

    fn gpr_class() -> RegisterClassId {
        RegisterClassId(0)
    }

    fn u32_ty() -> ScalarType {
        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap())
    }

    fn i32_ty() -> ScalarType {
        ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 32).unwrap())
    }

    fn u64_ty() -> ScalarType {
        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap())
    }

    fn op(pos: u16, reg: u32, access: RegisterOperandAccess) -> SelectedOperand {
        SelectedOperand {
            operand: pos,
            virtual_register: VirtualRegisterId(reg),
            access,
            class: gpr_class(),
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        }
    }

    fn inst(
        id: u32,
        kind: SelectedInstructionKind,
        operands: Vec<SelectedOperand>,
    ) -> SelectedInstruction {
        SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: RegisterConstraintKey::instruction(1),
            operands,
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: Vec::new(),
            provenance: SelectedInstructionProvenance::default(),
        }
    }

    fn vreg(id: u32, def_inst: u32, scalar_type: ScalarType) -> VirtualRegister {
        VirtualRegister {
            id: VirtualRegisterId(id),
            scalar_type,
            class: gpr_class(),
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(def_inst),
                source_value: ValueId::new(u64::from(id) + 1).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        }
    }

    #[test]
    fn forwards_sub64_unsigned_store_and_address_offset_while_preserving_sibling_fields() {
        let slot = LocalStorageSlotId::Structural {
            operation: OperationId::new(1).unwrap(),
            place: PlaceId::new(1).unwrap(),
        };
        let instructions = vec![
            inst(
                0,
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(0x1122_3344),
                },
                vec![op(0, 0, RegisterOperandAccess::Def)],
            ),
            inst(
                1,
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(0x5566_7788),
                },
                vec![op(0, 1, RegisterOperandAccess::Def)],
            ),
            inst(
                2,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset: 0,
                },
                vec![op(0, 2, RegisterOperandAccess::Def)],
            ),
            inst(
                3,
                SelectedInstructionKind::AddressOffset { byte_offset: 4 },
                vec![
                    op(0, 2, RegisterOperandAccess::Use),
                    op(1, 3, RegisterOperandAccess::Def),
                ],
            ),
            inst(
                4,
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 4,
                },
                vec![
                    op(0, 2, RegisterOperandAccess::Use),
                    op(1, 0, RegisterOperandAccess::Use),
                ],
            ),
            inst(
                5,
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 4,
                },
                vec![
                    op(0, 3, RegisterOperandAccess::Use),
                    op(1, 1, RegisterOperandAccess::Use),
                ],
            ),
            inst(
                6,
                SelectedInstructionKind::Load32 { byte_offset: 0 },
                vec![
                    op(0, 2, RegisterOperandAccess::Use),
                    op(1, 4, RegisterOperandAccess::Def),
                ],
            ),
            inst(
                7,
                SelectedInstructionKind::Load32 { byte_offset: 0 },
                vec![
                    op(0, 3, RegisterOperandAccess::Use),
                    op(1, 5, RegisterOperandAccess::Def),
                ],
            ),
            inst(
                8,
                SelectedInstructionKind::WrappingAddI64,
                vec![
                    op(0, 4, RegisterOperandAccess::Use),
                    op(1, 5, RegisterOperandAccess::Use),
                    op(2, 6, RegisterOperandAccess::Def),
                ],
            ),
        ];
        let vregs = vec![
            vreg(0, 0, u32_ty()),
            vreg(1, 1, u32_ty()),
            vreg(2, 2, u64_ty()),
            vreg(3, 3, u64_ty()),
            vreg(4, 6, u32_ty()),
            vreg(5, 7, u32_ty()),
            vreg(6, 8, u32_ty()),
        ];
        let mut func = make_view_function(instructions, vregs, Vec::new(), 6);
        cleanup(&mut func);

        let load32_count = func.blocks[0]
            .instructions
            .iter()
            .filter(|i| matches!(i.kind, SelectedInstructionKind::Load32 { .. }))
            .count();
        assert_eq!(
            load32_count, 0,
            "both non-overlapping u32 loads must forward"
        );
        let add = func.blocks[0]
            .instructions
            .iter()
            .find(|i| i.kind == SelectedInstructionKind::WrappingAddI64)
            .unwrap();
        assert_eq!(add.operands[0].virtual_register, VirtualRegisterId(0));
        assert_eq!(add.operands[1].virtual_register, VirtualRegisterId(1));
    }

    #[test]
    fn rejects_signed_narrow_store_to_load_and_overlapping_stores_but_reuses_exact_loads() {
        let slot = LocalStorageSlotId::Structural {
            operation: OperationId::new(2).unwrap(),
            place: PlaceId::new(2).unwrap(),
        };
        let instructions = vec![
            inst(
                0,
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Signed(-1),
                },
                vec![op(0, 0, RegisterOperandAccess::Def)],
            ),
            inst(
                1,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset: 0,
                },
                vec![op(0, 1, RegisterOperandAccess::Def)],
            ),
            inst(
                2,
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 4,
                },
                vec![
                    op(0, 1, RegisterOperandAccess::Use),
                    op(1, 0, RegisterOperandAccess::Use),
                ],
            ),
            inst(
                3,
                SelectedInstructionKind::Load32 { byte_offset: 0 },
                vec![
                    op(0, 1, RegisterOperandAccess::Use),
                    op(1, 2, RegisterOperandAccess::Def),
                ],
            ),
            inst(
                4,
                SelectedInstructionKind::Load32 { byte_offset: 0 },
                vec![
                    op(0, 1, RegisterOperandAccess::Use),
                    op(1, 3, RegisterOperandAccess::Def),
                ],
            ),
            inst(
                5,
                SelectedInstructionKind::Store {
                    byte_offset: 2,
                    byte_size: 1,
                },
                vec![
                    op(0, 1, RegisterOperandAccess::Use),
                    op(1, 0, RegisterOperandAccess::Use),
                ],
            ),
            inst(
                6,
                SelectedInstructionKind::Load32 { byte_offset: 0 },
                vec![
                    op(0, 1, RegisterOperandAccess::Use),
                    op(1, 4, RegisterOperandAccess::Def),
                ],
            ),
            inst(
                7,
                SelectedInstructionKind::WrappingAddI64,
                vec![
                    op(0, 3, RegisterOperandAccess::Use),
                    op(1, 4, RegisterOperandAccess::Use),
                    op(2, 5, RegisterOperandAccess::Def),
                ],
            ),
        ];
        let vregs = vec![
            vreg(0, 0, i32_ty()),
            vreg(1, 1, u64_ty()),
            vreg(2, 3, i32_ty()),
            vreg(3, 4, i32_ty()),
            vreg(4, 6, i32_ty()),
            vreg(5, 7, i32_ty()),
        ];
        let accesses = vec![SelectedMemoryAccess {
            instruction: SelectedInstructionId(5),
            origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(3).unwrap()),
            place: PlaceId::new(2).unwrap(),
            byte_offset: 2,
            byte_count: 1,
            role: SelectedMemoryAccessRole::WriteLocal { slot },
        }];
        let mut func = make_view_function(instructions, vregs, accesses, 5);
        cleanup(&mut func);

        let load32_defs: Vec<_> = func.blocks[0]
            .instructions
            .iter()
            .filter(|i| matches!(i.kind, SelectedInstructionKind::Load32 { .. }))
            .map(|i| i.operands[1].virtual_register)
            .collect();
        assert_eq!(
            load32_defs.len(),
            2,
            "first Load32 stays (signed i32), second Load32 forwards from first, third stays after overlapping byte store"
        );
        let add = func.blocks[0]
            .instructions
            .iter()
            .find(|i| i.kind == SelectedInstructionKind::WrappingAddI64)
            .unwrap();
        assert_eq!(add.operands[0].virtual_register, load32_defs[0]);
        assert_eq!(add.operands[1].virtual_register, load32_defs[1]);
    }

    #[test]
    fn forwards_narrow_u64_constant_into_return_fixed_view_across_write_place_sibling() {
        let slot = LocalStorageSlotId::Structural {
            operation: OperationId::new(4).unwrap(),
            place: PlaceId::new(4).unwrap(),
        };
        let instructions = vec![
            inst(
                0,
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(11),
                },
                vec![op(0, 0, RegisterOperandAccess::Def)],
            ),
            inst(
                1,
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(99),
                },
                vec![op(0, 1, RegisterOperandAccess::Def)],
            ),
            inst(
                2,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset: 0,
                },
                vec![op(0, 2, RegisterOperandAccess::Def)],
            ),
            inst(
                3,
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 4,
                },
                vec![
                    op(0, 2, RegisterOperandAccess::Use),
                    op(1, 0, RegisterOperandAccess::Use),
                ],
            ),
            inst(
                4,
                SelectedInstructionKind::Store {
                    byte_offset: 8,
                    byte_size: 8,
                },
                vec![
                    op(0, 2, RegisterOperandAccess::Use),
                    op(1, 1, RegisterOperandAccess::Use),
                ],
            ),
            inst(
                5,
                SelectedInstructionKind::Load32 { byte_offset: 0 },
                vec![
                    op(0, 2, RegisterOperandAccess::Use),
                    op(1, 3, RegisterOperandAccess::Def),
                ],
            ),
        ];
        let vregs = vec![
            vreg(0, 0, u64_ty()),
            vreg(1, 1, u64_ty()),
            vreg(2, 2, u64_ty()),
            vreg(3, 5, u64_ty()),
        ];
        let accesses = vec![
            SelectedMemoryAccess {
                instruction: SelectedInstructionId(3),
                origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(4).unwrap()),
                place: PlaceId::new(4).unwrap(),
                byte_offset: 0,
                byte_count: 4,
                role: SelectedMemoryAccessRole::WritePlace,
            },
            SelectedMemoryAccess {
                instruction: SelectedInstructionId(4),
                origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(4).unwrap()),
                place: PlaceId::new(4).unwrap(),
                byte_offset: 8,
                byte_count: 8,
                role: SelectedMemoryAccessRole::WritePlace,
            },
        ];
        let mut func = make_view_function(instructions, vregs, accesses, 3);
        func.blocks[0].instructions.pop();
        if let SelectedTerminator::Return { instruction, .. } = &mut func.blocks[0].terminator {
            instruction.kind = SelectedInstructionKind::ReturnScalar;
            let mut ret_op = op(0, 3, RegisterOperandAccess::Use);
            ret_op.fixed_view = Some(RegisterViewId(0));
            instruction.operands.push(ret_op);
        }
        cleanup(&mut func);

        let load32_count = func.blocks[0]
            .instructions
            .iter()
            .filter(|i| matches!(i.kind, SelectedInstructionKind::Load32 { .. }))
            .count();
        assert_eq!(
            load32_count, 0,
            "narrow u64 constant stored at offset 0 must forward into Return fixed-view Load32 across WritePlace sibling"
        );
        let SelectedTerminator::Return { instruction, .. } = &func.blocks[0].terminator else {
            panic!("expected Return terminator");
        };
        assert_eq!(
            instruction.operands[0].virtual_register,
            VirtualRegisterId(0)
        );
        assert_eq!(instruction.operands[0].fixed_view, Some(RegisterViewId(0)));
        // Dead Store to the non-escaping slot after forwarding must also be eliminated:
        let store_count = func.blocks[0]
            .instructions
            .iter()
            .filter(|i| matches!(i.kind, SelectedInstructionKind::Store { .. }))
            .count();
        assert_eq!(
            store_count, 0,
            "unread stores to non-escaping slot must be eliminated after forwarding"
        );
    }

    #[test]
    fn eliminates_overwritten_and_unread_stores_while_preserving_partial_overwrite_and_escaping_slots()
     {
        let slot_local = LocalStorageSlotId::Structural {
            operation: OperationId::new(10).unwrap(),
            place: PlaceId::new(10).unwrap(),
        };
        let slot_escaped = LocalStorageSlotId::Structural {
            operation: OperationId::new(11).unwrap(),
            place: PlaceId::new(11).unwrap(),
        };
        let instructions = vec![
            // v0 = 0 (only used by dead zero-init at offset 0..8 -> must become dead)
            inst(
                0,
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(0),
                },
                vec![op(0, 0, RegisterOperandAccess::Def)],
            ),
            // v1 = 1, v2 = 2, v3 = 3, v4 = 0 (used by partial-overwrite zero-init at offset 16..24)
            inst(
                1,
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(1),
                },
                vec![op(0, 1, RegisterOperandAccess::Def)],
            ),
            inst(
                2,
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(2),
                },
                vec![op(0, 2, RegisterOperandAccess::Def)],
            ),
            inst(
                3,
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(3),
                },
                vec![op(0, 3, RegisterOperandAccess::Def)],
            ),
            inst(
                4,
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(0),
                },
                vec![op(0, 4, RegisterOperandAccess::Def)],
            ),
            // v5 = FrameAddress(slot_local), v6 = FrameAddress(slot_escaped)
            inst(
                5,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot_local),
                    byte_offset: 0,
                },
                vec![op(0, 5, RegisterOperandAccess::Def)],
            ),
            inst(
                6,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot_escaped),
                    byte_offset: 0,
                },
                vec![op(0, 6, RegisterOperandAccess::Def)],
            ),
            // Dead overwritten 8-byte zero-init at [0..8), overwritten by [0..4) + [4..8):
            inst(
                7,
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 8,
                },
                vec![
                    op(0, 5, RegisterOperandAccess::Use),
                    op(1, 0, RegisterOperandAccess::Use),
                ],
            ),
            inst(
                8,
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 4,
                },
                vec![
                    op(0, 5, RegisterOperandAccess::Use),
                    op(1, 1, RegisterOperandAccess::Use),
                ],
            ),
            inst(
                9,
                SelectedInstructionKind::Store {
                    byte_offset: 4,
                    byte_size: 4,
                },
                vec![
                    op(0, 5, RegisterOperandAccess::Use),
                    op(1, 2, RegisterOperandAccess::Use),
                ],
            ),
            // Dead unread store at [8..16) (no Load overlaps [8..16)):
            inst(
                10,
                SelectedInstructionKind::Store {
                    byte_offset: 8,
                    byte_size: 8,
                },
                vec![
                    op(0, 5, RegisterOperandAccess::Use),
                    op(1, 3, RegisterOperandAccess::Use),
                ],
            ),
            // Live partial overwrite at [16..24): 8-byte zero + 1-byte tag, read as 8 bytes:
            inst(
                11,
                SelectedInstructionKind::Store {
                    byte_offset: 16,
                    byte_size: 8,
                },
                vec![
                    op(0, 5, RegisterOperandAccess::Use),
                    op(1, 4, RegisterOperandAccess::Use),
                ],
            ),
            inst(
                12,
                SelectedInstructionKind::Store {
                    byte_offset: 16,
                    byte_size: 1,
                },
                vec![
                    op(0, 5, RegisterOperandAccess::Use),
                    op(1, 1, RegisterOperandAccess::Use),
                ],
            ),
            // Read [0..8) and [16..24) from slot_local:
            inst(
                13,
                SelectedInstructionKind::Load64 { byte_offset: 0 },
                vec![
                    op(0, 5, RegisterOperandAccess::Use),
                    op(1, 7, RegisterOperandAccess::Def),
                ],
            ),
            inst(
                14,
                SelectedInstructionKind::Load64 { byte_offset: 16 },
                vec![
                    op(0, 5, RegisterOperandAccess::Use),
                    op(1, 8, RegisterOperandAccess::Def),
                ],
            ),
            // Store to slot_escaped whose address escapes via WrappingAddI64:
            inst(
                15,
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 8,
                },
                vec![
                    op(0, 6, RegisterOperandAccess::Use),
                    op(1, 3, RegisterOperandAccess::Use),
                ],
            ),
            inst(
                16,
                SelectedInstructionKind::WrappingAddI64,
                vec![
                    op(0, 7, RegisterOperandAccess::Use),
                    op(1, 8, RegisterOperandAccess::Use),
                    op(2, 9, RegisterOperandAccess::Def),
                ],
            ),
            inst(
                17,
                SelectedInstructionKind::WrappingAddI64,
                vec![
                    op(0, 9, RegisterOperandAccess::Use),
                    op(1, 6, RegisterOperandAccess::Use),
                    op(2, 10, RegisterOperandAccess::Def),
                ],
            ),
        ];
        let vregs = vec![
            vreg(0, 0, u64_ty()),
            vreg(1, 1, u64_ty()),
            vreg(2, 2, u64_ty()),
            vreg(3, 3, u64_ty()),
            vreg(4, 4, u64_ty()),
            vreg(5, 5, u64_ty()),
            vreg(6, 6, u64_ty()),
            vreg(7, 13, u64_ty()),
            vreg(8, 14, u64_ty()),
            vreg(9, 16, u64_ty()),
            vreg(10, 17, u64_ty()),
        ];
        let mut func = make_view_function(instructions, vregs, Vec::new(), 10);
        cleanup(&mut func);

        let surviving_stores: Vec<(u32, u8)> = func.blocks[0]
            .instructions
            .iter()
            .filter_map(|i| match i.kind {
                SelectedInstructionKind::Store {
                    byte_offset,
                    byte_size,
                } => Some((byte_offset, byte_size)),
                _ => None,
            })
            .collect();
        // Expect: (0,4), (4,4) [for Load64(0)], (16,8), (16,1) [partial overwrite for Load64(16)],
        // and (0,8) on slot_escaped [escaping slot preserved].
        // Deleted: (0,8) overwritten on slot_local and (8,8) unread on slot_local!
        assert_eq!(
            surviving_stores,
            vec![(0, 4), (4, 4), (16, 8), (16, 1), (0, 8)]
        );
    }
}
