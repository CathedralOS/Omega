// Per-function local store/escape tracking and encoded-scalar analysis.

use super::*;

#[allow(clippy::wildcard_enum_match_arm)]
pub(super) fn direct_call_machine(kind: &SelectedInstructionKind) -> Option<MachineId> {
    match kind {
        SelectedInstructionKind::CallUnit {
            target: selected_instructions::SelectedCallTarget::Machine(machine_id),
        }
        | SelectedInstructionKind::CallScalar {
            target: selected_instructions::SelectedCallTarget::Machine(machine_id),
        }
        | SelectedInstructionKind::TailCall {
            target: selected_instructions::SelectedCallTarget::Machine(machine_id),
            ..
        } => Some(*machine_id),
        _ => None,
    }
}

pub(super) const MAX_ALIGNED_QWORD_INVALIDATIONS: usize = 32;

/// Zero-allocation in-place local qword store recording and overlap invalidation
/// (backported from `encoded_scalar_specialization.omg::record_local_qword_store`).
pub(super) fn record_local_store_into(
    slot: LocalStorageSlotId,
    offset: u32,
    byte_size: u32,
    known_source: Option<QwordSource>,
    local_qwords: &mut FlatMap<(LocalStorageSlotId, u32), QwordLattice>,
    local_escaped_mutably: &mut FlatSet<LocalStorageSlotId>,
) {
    let write_start = u64::from(offset);
    let write_end = write_start + u64::from(byte_size);
    let is_aligned = offset.is_multiple_of(8);
    if byte_size == 0 || write_end > u64::from(u32::MAX) + 1 {
        local_qwords.retain(|&(entry_slot, _), lattice| {
            if entry_slot == slot {
                *lattice = QwordLattice::Top;
            }
            true
        });
        local_escaped_mutably.insert(slot);
        return;
    }
    if byte_size == 8
        && is_aligned
        && let Some(source) = known_source
    {
        let entry = local_qwords
            .entry((slot, offset))
            .or_insert(QwordLattice::Bottom);
        *entry = entry.join(QwordLattice::Known(source));
        return;
    }

    // Any non-8-byte, unaligned, or unknown store invalidates overlapping qword entries
    // in place without allocating a temporary key Vec.
    let mut touched = false;
    local_qwords.retain(|&(entry_slot, entry_offset), lattice| {
        let entry_start = u64::from(entry_offset);
        if entry_slot == slot && entry_start < write_end && write_start < entry_start + 8 {
            *lattice = QwordLattice::Top;
            touched = true;
        }
        true
    });
    if !touched && byte_size == 8 && is_aligned {
        local_qwords.insert((slot, offset), QwordLattice::Top);
    } else if byte_size != 8 || !is_aligned {
        // Mark aligned qword offsets covering `[offset, end)` as Top (capped at 32 qwords).
        let mut current_offset = u64::from(offset & !7);
        let mut marked = 0usize;
        let mut batch = [(slot, 0u32); MAX_ALIGNED_QWORD_INVALIDATIONS];
        while current_offset < write_end && marked < MAX_ALIGNED_QWORD_INVALIDATIONS {
            let Ok(cur_u32) = u32::try_from(current_offset) else {
                break;
            };
            batch[marked] = (slot, cur_u32);
            current_offset += 8;
            marked += 1;
        }
        local_qwords.insert_sorted_same_value(&batch[..marked], QwordLattice::Top);
        if !is_aligned || current_offset < write_end {
            local_escaped_mutably.insert(slot);
        }
    }
}

#[inline]
pub(super) fn store_overlaps_offset_range(
    origin_offset: u32,
    byte_offset: u32,
    byte_size: u64,
    range_start: u64,
    range_end: u64,
) -> bool {
    if byte_size == 0 {
        return true;
    }
    let total_off = u64::from(origin_offset) + u64::from(byte_offset);
    let Some(end) = total_off.checked_add(byte_size) else {
        return true;
    };
    total_off < range_end && end > range_start
}

#[inline]
pub(super) fn store_overlaps_entry_view_offset_8(
    origin_offset: u32,
    byte_offset: u32,
    byte_size: u64,
) -> bool {
    store_overlaps_offset_range(origin_offset, byte_offset, byte_size, 8, 16)
}

#[inline]
pub(super) fn store_overlaps_offset_0(
    origin_offset: u32,
    byte_offset: u32,
    byte_size: u64,
) -> bool {
    store_overlaps_offset_range(origin_offset, byte_offset, byte_size, 0, 8)
}

#[inline]
pub(super) fn mark_ptr_escaped(
    orig: PtrOriginKind,
    local_escaped_mutably: &mut FlatSet<LocalStorageSlotId>,
    param_mutated_at_8: &mut FlatSet<ParamPtrNode>,
) {
    match orig {
        PtrOriginKind::Local { slot, .. } => {
            local_escaped_mutably.insert(slot);
        }
        PtrOriginKind::EntryView { view, .. } => {
            param_mutated_at_8.insert(ParamPtrNode::EntryView(view));
        }
        PtrOriginKind::Incoming {
            parameter_index, ..
        } => {
            param_mutated_at_8.insert(ParamPtrNode::IncomingDirect(parameter_index));
            param_mutated_at_8.insert(ParamPtrNode::IncomingDeref(parameter_index));
        }
        PtrOriginKind::IncomingDeref {
            parameter_index, ..
        } => {
            param_mutated_at_8.insert(ParamPtrNode::IncomingDeref(parameter_index));
        }
    }
}

#[cfg(test)]
pub(super) fn analyze_function(
    function: &SelectedFunction,
    machine_to_index: &FlatMap<MachineId, usize>,
) -> FuncAnalysis {
    let mut scratch = AnalyzeScratch::default();
    analyze_function_with_scratch(
        function,
        |machine| machine_to_index.get(&machine).copied(),
        &mut scratch,
    )
}

pub(super) fn analyze_function_with_scratch(
    function: &SelectedFunction,
    machine_index: impl Fn(MachineId) -> Option<usize>,
    scratch: &mut AnalyzeScratch,
) -> FuncAnalysis {
    scratch.def_count.clear();
    let def_count = &mut scratch.def_count;
    let mut has_encoded_scalar = false;
    for reg in &function.virtual_registers {
        if reg.origin.is_entry_defined()
            || reg.entry_fixed_view.is_some()
            || matches!(reg.origin, VirtualRegisterOrigin::BlockParameter { .. })
        {
            let next = def_count.get(reg.id.0).copied().unwrap_or(0) + 1;
            def_count.insert(reg.id.0, next);
        }
    }
    for block in &function.blocks {
        for inst in &block.instructions {
            if matches!(
                inst.kind,
                SelectedInstructionKind::LoadEncodedScalar
                    | SelectedInstructionKind::StoreEncodedScalar
            ) {
                has_encoded_scalar = true;
            }
            for operand in &inst.operands {
                if matches!(
                    operand.access,
                    RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                ) {
                    let next = def_count
                        .get(operand.virtual_register.0)
                        .copied()
                        .unwrap_or(0)
                        + 1;
                    def_count.insert(operand.virtual_register.0, next);
                }
            }
        }
        for operand in &selected_instructions::terminator_instruction(&block.terminator).operands {
            if matches!(
                operand.access,
                RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
            ) {
                let next = def_count
                    .get(operand.virtual_register.0)
                    .copied()
                    .unwrap_or(0)
                    + 1;
                def_count.insert(operand.virtual_register.0, next);
            }
        }
        for succ in crate::selected_rewrites::successors::terminator_successors(&block.terminator) {
            selected_instructions::compaction::successor_registers(succ, |role, reg| {
                if matches!(
                    role,
                    selected_instructions::compaction::EdgeRegister::Parameter
                        | selected_instructions::compaction::EdgeRegister::CaseParameter
                ) {
                    let next = def_count.get(reg.0).copied().unwrap_or(0) + 1;
                    def_count.insert(reg.0, next);
                }
            });
        }
    }
    let is_ssa = |register: VirtualRegisterId| def_count.get(register.0).copied().unwrap_or(0) <= 1;

    let mut const_gpr: VregMap<u64> = VregMap::new();
    let mut ptr_origin: VregMap<PtrOriginKind> = VregMap::new();
    for reg in &function.virtual_registers {
        if let Some(view) = reg.entry_fixed_view
            && is_ssa(reg.id)
        {
            ptr_origin.insert(reg.id, PtrOriginKind::EntryView { view, offset: 0 });
        }
    }

    let apply_ptr_offset =
        |orig: PtrOriginKind, byte_offset: u32| -> Option<PtrOriginKind> {
            match orig {
                PtrOriginKind::Local { slot, offset } => {
                    offset
                        .checked_add(byte_offset)
                        .map(|origin_offset| PtrOriginKind::Local {
                            slot,
                            offset: origin_offset,
                        })
                }
                PtrOriginKind::EntryView { view, offset } => {
                    offset
                        .checked_add(byte_offset)
                        .map(|origin_offset| PtrOriginKind::EntryView {
                            view,
                            offset: origin_offset,
                        })
                }
                PtrOriginKind::Incoming {
                    parameter_index,
                    offset,
                } => offset
                    .checked_add(byte_offset)
                    .map(|origin_offset| PtrOriginKind::Incoming {
                        parameter_index,
                        offset: origin_offset,
                    }),
                PtrOriginKind::IncomingDeref {
                    parameter_index,
                    offset,
                } => offset.checked_add(byte_offset).map(|origin_offset| {
                    PtrOriginKind::IncomingDeref {
                        parameter_index,
                        offset: origin_offset,
                    }
                }),
            }
        };

    // Pass 1 collects roots and propagates in-order while recording CopyI64/AddressOffset
    // edges; then a worklist replays edges until convergence for arbitrary multi-hop
    // backward-ordered chains.
    scratch.prop_edges.clear();
    scratch.outgoing_addr_taken.clear();
    let prop_edges = &mut scratch.prop_edges;
    let outgoing_addr_taken = &mut scratch.outgoing_addr_taken;
    for block in &function.blocks {
        for inst in &block.instructions {
            match inst.kind {
                SelectedInstructionKind::MaterializeI64 { value } if inst.operands.len() == 1 => {
                    let destination = inst.operands[0].virtual_register;
                    if is_ssa(destination)
                        && let Some(bits) = integer_value_to_u64(value.into_integer_value())
                    {
                        const_gpr.insert(destination, bits);
                    }
                }
                SelectedInstructionKind::FrameAddress { slot, byte_offset }
                    if inst.operands.len() == 1 =>
                {
                    let destination = inst.operands[0].virtual_register;
                    match slot.expand() {
                        FrameStorageSlotId::Local(local) if is_ssa(destination) => {
                            ptr_origin.insert(
                                destination,
                                PtrOriginKind::Local {
                                    slot: local,
                                    offset: byte_offset,
                                },
                            );
                        }
                        FrameStorageSlotId::Incoming {
                            parameter_index, ..
                        } if is_ssa(destination) => {
                            ptr_origin.insert(
                                destination,
                                PtrOriginKind::Incoming {
                                    parameter_index,
                                    offset: byte_offset,
                                },
                            );
                        }
                        FrameStorageSlotId::Outgoing(out_slot)
                            if out_slot.role
                                == selected_instructions::OutgoingArgumentSlotRole::Argument =>
                        {
                            outgoing_addr_taken
                                .insert((out_slot.invocation_site, out_slot.argument_index));
                        }
                        FrameStorageSlotId::Local(_)
                        | FrameStorageSlotId::Incoming { .. }
                        | FrameStorageSlotId::ActivationBase
                        | FrameStorageSlotId::Outgoing(_) => {}
                    }
                }
                SelectedInstructionKind::CopyI64 if inst.operands.len() == 2 => {
                    let source = inst.operands[0].virtual_register;
                    let destination = inst.operands[1].virtual_register;
                    if is_ssa(destination) {
                        if let Some(&constant) = const_gpr.get(&source) {
                            const_gpr.insert(destination, constant);
                        }
                        if let Some(&orig) = ptr_origin.get(&source) {
                            ptr_origin.insert(destination, orig);
                        }
                        prop_edges.push((source, destination, None));
                    }
                }
                SelectedInstructionKind::AddressOffset { byte_offset }
                    if inst.operands.len() == 2 =>
                {
                    let source = inst.operands[0].virtual_register;
                    let destination = inst.operands[1].virtual_register;
                    if is_ssa(destination) {
                        if let Some(&orig) = ptr_origin.get(&source)
                            && let Some(shifted) = apply_ptr_offset(orig, byte_offset)
                        {
                            ptr_origin.insert(destination, shifted);
                        }
                        prop_edges.push((source, destination, Some(byte_offset)));
                    }
                }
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
                | selected_instructions::selected_instruction_family!(integer_arithmetic) => {}
            }
        }
    }
    if !prop_edges.is_empty() && !prop_edges.is_sorted_by_key(|edge| edge.0.0) {
        prop_edges.sort_by_key(|edge| edge.0.0);
    }
    let propagate_ptr_worklist =
        |seeds: Vec<VirtualRegisterId>,
         prop_edges: &[(VirtualRegisterId, VirtualRegisterId, Option<u32>)],
         ptr_origin: &mut VregMap<PtrOriginKind>| {
            if seeds.is_empty() || prop_edges.is_empty() {
                return;
            }
            let mut worklist = seeds;
            let mut head = 0usize;
            while head < worklist.len() {
                let source = worklist[head];
                head += 1;
                let Some(&orig) = ptr_origin.get(&source) else {
                    continue;
                };
                let start = prop_edges.partition_point(|edge| edge.0.0 < source.0);
                for &(edge_src, destination, maybe_offset) in &prop_edges[start..] {
                    if edge_src != source {
                        break;
                    }
                    if ptr_origin.contains_key(&destination) {
                        continue;
                    }
                    let next_orig = match maybe_offset {
                        None => Some(orig),
                        Some(byte_offset) => apply_ptr_offset(orig, byte_offset),
                    };
                    if let Some(shifted) = next_orig {
                        ptr_origin.insert(destination, shifted);
                        worklist.push(destination);
                    }
                }
            }
        };
    if !prop_edges.is_empty() && const_gpr.len() > 0 {
        let mut worklist: Vec<VirtualRegisterId> =
            const_gpr.iter().map(|(register, _)| register).collect();
        let mut head = 0usize;
        while head < worklist.len() {
            let source = worklist[head];
            head += 1;
            let Some(&constant) = const_gpr.get(&source) else {
                continue;
            };
            let start = prop_edges.partition_point(|edge| edge.0.0 < source.0);
            for &(edge_src, destination, maybe_offset) in &prop_edges[start..] {
                if edge_src != source {
                    break;
                }
                if maybe_offset.is_none() && !const_gpr.contains_key(&destination) {
                    const_gpr.insert(destination, constant);
                    worklist.push(destination);
                }
            }
        }
    }
    if !prop_edges.is_empty() && ptr_origin.len() > 0 {
        let seeds: Vec<VirtualRegisterId> =
            ptr_origin.iter().map(|(register, _)| register).collect();
        propagate_ptr_worklist(seeds, prop_edges, &mut ptr_origin);
    }

    // Track SSA qword loads and register-passed entry params.
    let mut vreg_qword: VregMap<QwordSource> = VregMap::new();
    for reg in &function.virtual_registers {
        if let Some(view) = reg.entry_fixed_view
            && is_ssa(reg.id)
        {
            vreg_qword.insert(reg.id, QwordSource::EntryDirect(view));
        }
    }
    for (register, &constant) in const_gpr.iter() {
        vreg_qword.insert(register, QwordSource::Const(constant));
    }
    scratch.load64_edges.clear();
    let load64_edges = &mut scratch.load64_edges;
    let mut any_incoming_deref = false;
    for block in &function.blocks {
        for inst in &block.instructions {
            match inst.kind {
                SelectedInstructionKind::Load64 { byte_offset } if inst.operands.len() == 2 => {
                    let pointer_register = inst.operands[0].virtual_register;
                    let destination = inst.operands[1].virtual_register;
                    if is_ssa(destination) {
                        load64_edges.push((pointer_register, destination, byte_offset));
                        if let Some(&orig) = ptr_origin.get(&pointer_register)
                            && let Some(total_off) = match orig {
                                PtrOriginKind::Local { offset, .. }
                                | PtrOriginKind::EntryView { offset, .. }
                                | PtrOriginKind::Incoming { offset, .. }
                                | PtrOriginKind::IncomingDeref { offset, .. } => {
                                    offset.checked_add(byte_offset)
                                }
                            }
                        {
                            match orig {
                                PtrOriginKind::Local { slot, .. } => {
                                    vreg_qword.insert(
                                        destination,
                                        QwordSource::LocalSlot(slot, total_off),
                                    );
                                }
                                PtrOriginKind::EntryView { view, .. } if total_off == 8 => {
                                    vreg_qword.insert(destination, QwordSource::EntryDeref8(view));
                                }
                                PtrOriginKind::Incoming {
                                    parameter_index, ..
                                } if total_off == 8 => {
                                    vreg_qword.insert(
                                        destination,
                                        QwordSource::IncomingDirect8(parameter_index),
                                    );
                                }
                                PtrOriginKind::Incoming {
                                    parameter_index, ..
                                } if total_off == 0 => {
                                    ptr_origin.insert(
                                        destination,
                                        PtrOriginKind::IncomingDeref {
                                            parameter_index,
                                            offset: 0,
                                        },
                                    );
                                    any_incoming_deref = true;
                                }
                                PtrOriginKind::IncomingDeref {
                                    parameter_index, ..
                                } if total_off == 8 => {
                                    vreg_qword.insert(
                                        destination,
                                        QwordSource::IncomingDeref8(parameter_index),
                                    );
                                }
                                PtrOriginKind::EntryView { .. }
                                | PtrOriginKind::Incoming { .. }
                                | PtrOriginKind::IncomingDeref { .. } => {}
                            }
                        }
                    }
                }
                SelectedInstructionKind::Load64Frame {
                    slot: packed_slot,
                    byte_offset,
                } if let FrameStorageSlotId::Local(slot) = packed_slot.expand()
                    && !inst.operands.is_empty() =>
                {
                    let destination = inst.operands[0].virtual_register;
                    if is_ssa(destination) {
                        vreg_qword.insert(destination, QwordSource::LocalSlot(slot, byte_offset));
                    }
                }
                SelectedInstructionKind::Load64Frame {
                    slot: packed_slot,
                    byte_offset,
                } if let FrameStorageSlotId::Incoming {
                    parameter_index, ..
                } = packed_slot.expand()
                    && !inst.operands.is_empty() =>
                {
                    let destination = inst.operands[0].virtual_register;
                    if is_ssa(destination) {
                        if byte_offset == 8 {
                            vreg_qword
                                .insert(destination, QwordSource::IncomingDirect8(parameter_index));
                        } else if byte_offset == 0 {
                            ptr_origin.insert(
                                destination,
                                PtrOriginKind::IncomingDeref {
                                    parameter_index,
                                    offset: 0,
                                },
                            );
                            any_incoming_deref = true;
                        }
                    }
                }
                SelectedInstructionKind::CopyI64 if inst.operands.len() == 2 => {
                    let source = inst.operands[0].virtual_register;
                    let destination = inst.operands[1].virtual_register;
                    if is_ssa(destination)
                        && let Some(&qw) = vreg_qword.get(&source)
                    {
                        vreg_qword.insert(destination, qw);
                    }
                }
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
                | selected_instructions::selected_instruction_family!(integer_arithmetic) => {}
            }
        }
    }
    // Second pass: propagate any discovered `IncomingDeref` pointers through
    // `prop_edges` before replaying `Load64` and `vreg_qword` copy chains.
    if any_incoming_deref {
        if !prop_edges.is_empty() {
            let deref_seeds: Vec<VirtualRegisterId> = ptr_origin
                .iter()
                .filter_map(|(register, orig)| {
                    matches!(orig, PtrOriginKind::IncomingDeref { .. }).then_some(register)
                })
                .collect();
            propagate_ptr_worklist(deref_seeds, prop_edges, &mut ptr_origin);
        }
        for &(pointer_register, destination, byte_offset) in load64_edges.iter() {
            if let Some(&orig) = ptr_origin.get(&pointer_register)
                && let Some(total_off) = match orig {
                    PtrOriginKind::Local { offset, .. }
                    | PtrOriginKind::EntryView { offset, .. }
                    | PtrOriginKind::Incoming { offset, .. }
                    | PtrOriginKind::IncomingDeref { offset, .. } => {
                        offset.checked_add(byte_offset)
                    }
                }
            {
                match orig {
                    PtrOriginKind::Local { slot, .. } => {
                        vreg_qword.insert(destination, QwordSource::LocalSlot(slot, total_off));
                    }
                    PtrOriginKind::EntryView { view, .. } if total_off == 8 => {
                        vreg_qword.insert(destination, QwordSource::EntryDeref8(view));
                    }
                    PtrOriginKind::Incoming {
                        parameter_index, ..
                    } if total_off == 8 => {
                        vreg_qword
                            .insert(destination, QwordSource::IncomingDirect8(parameter_index));
                    }
                    PtrOriginKind::Incoming {
                        parameter_index, ..
                    } if total_off == 0 => {
                        ptr_origin.insert(
                            destination,
                            PtrOriginKind::IncomingDeref {
                                parameter_index,
                                offset: 0,
                            },
                        );
                    }
                    PtrOriginKind::IncomingDeref {
                        parameter_index, ..
                    } if total_off == 8 => {
                        vreg_qword
                            .insert(destination, QwordSource::IncomingDeref8(parameter_index));
                    }
                    PtrOriginKind::EntryView { .. }
                    | PtrOriginKind::Incoming { .. }
                    | PtrOriginKind::IncomingDeref { .. } => {}
                }
            }
        }
    }
    if vreg_qword.len() > 0 && !prop_edges.is_empty() {
        let mut worklist: Vec<VirtualRegisterId> =
            vreg_qword.iter().map(|(register, _)| register).collect();
        let mut head = 0usize;
        while head < worklist.len() {
            let source = worklist[head];
            head += 1;
            let Some(&qw) = vreg_qword.get(&source) else {
                continue;
            };
            let start = prop_edges.partition_point(|edge| edge.0.0 < source.0);
            for &(edge_src, destination, maybe_offset) in &prop_edges[start..] {
                if edge_src != source {
                    break;
                }
                if maybe_offset.is_none() && !vreg_qword.contains_key(&destination) {
                    vreg_qword.insert(destination, qw);
                    worklist.push(destination);
                }
            }
        }
    }

    // Now scan all stores, structural edge writes, and calls.
    let mut local_qwords: FlatMap<(LocalStorageSlotId, u32), QwordLattice> = FlatMap::new();
    let mut local_passed_to_call: FlatMap<LocalStorageSlotId, Vec<(usize, ParamPtrNode)>> =
        FlatMap::new();
    let mut local_escaped_mutably: FlatSet<LocalStorageSlotId> = FlatSet::new();
    let mut outgoing_qwords: FlatMap<
        (semantic_vocabulary::InvocationSite, u32, u32),
        QwordLattice,
    > = FlatMap::new();
    let mut outgoing_ptrs: FlatMap<
        (semantic_vocabulary::InvocationSite, u32),
        Option<PtrOriginKind>,
    > = FlatMap::new();
    let mut outgoing_ptr_passes: Vec<(semantic_vocabulary::InvocationSite, u32, PtrOriginKind)> =
        Vec::new();
    let mut unknown_call_sites_buf: Vec<semantic_vocabulary::InvocationSite> = Vec::new();
    let mut param_mutated_at_8: FlatSet<ParamPtrNode> = FlatSet::new();
    // Any entry-fixed-view register that is non-SSA (redefined later) is omitted from
    // `ptr_origin`, so stores or escapes through it before redefinition would otherwise
    // miss mutation tracking. Conservatively mark its view mutated at offset 8.
    for reg in &function.virtual_registers {
        if let Some(view) = reg.entry_fixed_view
            && !is_ssa(reg.id)
        {
            param_mutated_at_8.insert(ParamPtrNode::EntryView(view));
        }
    }
    let mut param_forwarded: FlatMap<ParamPtrNode, Vec<(usize, ParamPtrNode)>> = FlatMap::new();
    let mut direct_calls: Vec<DirectCallInfo> = Vec::new();
    let mut untracked_direct_callees: Vec<usize> = Vec::new();

    // Normalized foreign calls write their structural result homes directly without
    // explicit store instructions, so those local slots must be treated as mutably escaped.
    for record in &function.normalized_foreign_calls {
        if let Some((operation, result)) = record
            .call
            .result
            .structural_home()
            .and_then(|home| home.operation_result())
        {
            local_escaped_mutably.insert(LocalStorageSlotId::Structural {
                operation,
                place: result.place,
            });
        }
    }

    // Mark any local slot written or address-published by structural edge bindings as mutably escaped.
    for block in &function.blocks {
        for succ in crate::selected_rewrites::successors::terminator_successors(&block.terminator) {
            for binding in &succ.structural_bindings {
                match binding.transport {
                    selected_instructions::SelectedStructuralTransport::Unused => {}
                    selected_instructions::SelectedStructuralTransport::Address {
                        base,
                        destination,
                        ..
                    }
                    | selected_instructions::SelectedStructuralTransport::ScalarReference {
                        base,
                        destination,
                        ..
                    } => {
                        local_escaped_mutably.insert(destination);
                        if let selected_instructions::SelectedAddressBase::Local(slot) = base {
                            local_escaped_mutably.insert(slot);
                        }
                    }
                    selected_instructions::SelectedStructuralTransport::WholeValue {
                        destination,
                        ..
                    } => {
                        local_escaped_mutably.insert(destination);
                    }
                }
            }
        }
    }

    let record_local_store =
        |slot: LocalStorageSlotId,
         offset: u32,
         byte_size: u32,
         value_register: Option<VirtualRegisterId>,
         local_qwords: &mut FlatMap<(LocalStorageSlotId, u32), QwordLattice>,
         local_escaped_mutably: &mut FlatSet<LocalStorageSlotId>| {
            let known_source =
                value_register.and_then(|register| vreg_qword.get(&register).copied());
            record_local_store_into(
                slot,
                offset,
                byte_size,
                known_source,
                local_qwords,
                local_escaped_mutably,
            );
        };

    let record_direct_pass =
        |orig: PtrOriginKind,
         callee_idx: usize,
         callee_node: ParamPtrNode,
         local_passed_to_call: &mut FlatMap<LocalStorageSlotId, Vec<(usize, ParamPtrNode)>>,
         local_escaped_mutably: &mut FlatSet<LocalStorageSlotId>,
         param_mutated_at_8: &mut FlatSet<ParamPtrNode>,
         param_forwarded: &mut FlatMap<ParamPtrNode, Vec<(usize, ParamPtrNode)>>| {
            match orig {
                PtrOriginKind::Local { slot, offset } => {
                    if offset == 0 {
                        local_passed_to_call
                            .entry(slot)
                            .or_default()
                            .push((callee_idx, callee_node));
                    } else {
                        local_escaped_mutably.insert(slot);
                    }
                }
                PtrOriginKind::EntryView {
                    view: caller_view,
                    offset,
                } => {
                    if offset == 0 {
                        param_forwarded
                            .entry(ParamPtrNode::EntryView(caller_view))
                            .or_default()
                            .push((callee_idx, callee_node));
                    } else {
                        param_mutated_at_8.insert(ParamPtrNode::EntryView(caller_view));
                    }
                }
                PtrOriginKind::Incoming {
                    parameter_index,
                    offset,
                } => {
                    // Passing `&incoming[p]` permits the callee to overwrite offset 0 (the pointer
                    // loaded by `IncomingDeref`) even when it leaves offset 8 intact.
                    param_mutated_at_8.insert(ParamPtrNode::IncomingDeref(parameter_index));
                    if offset == 0 {
                        param_forwarded
                            .entry(ParamPtrNode::IncomingDirect(parameter_index))
                            .or_default()
                            .push((callee_idx, callee_node));
                    } else {
                        param_mutated_at_8.insert(ParamPtrNode::IncomingDirect(parameter_index));
                    }
                }
                PtrOriginKind::IncomingDeref {
                    parameter_index,
                    offset,
                } => {
                    if offset == 0 {
                        param_forwarded
                            .entry(ParamPtrNode::IncomingDeref(parameter_index))
                            .or_default()
                            .push((callee_idx, callee_node));
                    } else {
                        param_mutated_at_8.insert(ParamPtrNode::IncomingDeref(parameter_index));
                    }
                }
            }
        };

    for block in &function.blocks {
        for inst in &block.instructions {
            if let Some(callee_machine) = direct_call_machine(&inst.kind) {
                let invocation_sites: Vec<semantic_vocabulary::InvocationSite> = inst
                    .provenance
                    .operations_slice()
                    .iter()
                    .copied()
                    .map(semantic_vocabulary::InvocationSite::Operation)
                    .chain(
                        inst.provenance
                            .edges_slice()
                            .iter()
                            .copied()
                            .map(semantic_vocabulary::InvocationSite::InvokeNoNormal),
                    )
                    .collect();
                let Some(callee_idx) = machine_index(callee_machine) else {
                    // Unknown callee: conservatively mark all operand pointer origins escaped.
                    for &site in &invocation_sites {
                        unknown_call_sites_buf.push(site);
                    }
                    for operand in &inst.operands {
                        if let Some(&orig) = ptr_origin.get(&operand.virtual_register) {
                            mark_ptr_escaped(
                                orig,
                                &mut local_escaped_mutably,
                                &mut param_mutated_at_8,
                            );
                        }
                    }
                    continue;
                };
                let mut reg_args = Vec::new();
                let mut has_unfixed_argument = false;
                for operand in &inst.operands {
                    if matches!(
                        operand.access,
                        RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
                    ) {
                        if let Some(view) = operand.fixed_view {
                            reg_args.push((view, operand.virtual_register));
                            if let Some(&orig) = ptr_origin.get(&operand.virtual_register) {
                                record_direct_pass(
                                    orig,
                                    callee_idx,
                                    ParamPtrNode::EntryView(view),
                                    &mut local_passed_to_call,
                                    &mut local_escaped_mutably,
                                    &mut param_mutated_at_8,
                                    &mut param_forwarded,
                                );
                            }
                        } else {
                            has_unfixed_argument = true;
                            if let Some(&orig) = ptr_origin.get(&operand.virtual_register) {
                                mark_ptr_escaped(
                                    orig,
                                    &mut local_escaped_mutably,
                                    &mut param_mutated_at_8,
                                );
                            }
                        }
                    }
                }
                if has_unfixed_argument && !untracked_direct_callees.contains(&callee_idx) {
                    untracked_direct_callees.push(callee_idx);
                }
                direct_calls.push(DirectCallInfo {
                    callee_idx,
                    reg_args,
                    invocation_sites,
                });
                continue;
            }

            match inst.kind {
                SelectedInstructionKind::Store64 { slot, byte_offset }
                    if !inst.operands.is_empty() =>
                {
                    let value_register = inst.operands[0].virtual_register;
                    match slot.expand() {
                        FrameStorageSlotId::Local(local) => {
                            record_local_store(
                                local,
                                byte_offset,
                                8,
                                Some(value_register),
                                &mut local_qwords,
                                &mut local_escaped_mutably,
                            );
                        }
                        FrameStorageSlotId::Incoming {
                            parameter_index, ..
                        } => {
                            if store_overlaps_entry_view_offset_8(0, byte_offset, 8) {
                                param_mutated_at_8
                                    .insert(ParamPtrNode::IncomingDirect(parameter_index));
                            }
                            if store_overlaps_offset_0(0, byte_offset, 8) {
                                param_mutated_at_8
                                    .insert(ParamPtrNode::IncomingDeref(parameter_index));
                            }
                        }
                        FrameStorageSlotId::Outgoing(out_slot)
                            if out_slot.role
                                == selected_instructions::OutgoingArgumentSlotRole::Argument =>
                        {
                            let lat = outgoing_qwords
                                .entry((
                                    out_slot.invocation_site,
                                    out_slot.argument_index,
                                    byte_offset,
                                ))
                                .or_insert(QwordLattice::Bottom);
                            if let Some(&source) = vreg_qword.get(&value_register) {
                                *lat = lat.join(QwordLattice::Known(source));
                            } else {
                                *lat = QwordLattice::Top;
                            }
                            if byte_offset != 8
                                && store_overlaps_entry_view_offset_8(0, byte_offset, 8)
                            {
                                outgoing_qwords.insert(
                                    (out_slot.invocation_site, out_slot.argument_index, 8),
                                    QwordLattice::Top,
                                );
                            }
                            if byte_offset == 0 {
                                let current_pointer_origin =
                                    ptr_origin.get(&value_register).copied();
                                let ptr_entry = outgoing_ptrs
                                    .entry((out_slot.invocation_site, out_slot.argument_index))
                                    .or_insert(current_pointer_origin);
                                if *ptr_entry != current_pointer_origin {
                                    *ptr_entry = None;
                                }
                                if let Some(orig) = current_pointer_origin {
                                    outgoing_ptr_passes.push((
                                        out_slot.invocation_site,
                                        out_slot.argument_index,
                                        orig,
                                    ));
                                }
                            } else {
                                if store_overlaps_offset_0(0, byte_offset, 8) {
                                    outgoing_ptrs.insert(
                                        (out_slot.invocation_site, out_slot.argument_index),
                                        None,
                                    );
                                }
                                if let Some(&orig) = ptr_origin.get(&value_register) {
                                    mark_ptr_escaped(
                                        orig,
                                        &mut local_escaped_mutably,
                                        &mut param_mutated_at_8,
                                    );
                                }
                            }
                        }
                        FrameStorageSlotId::Outgoing(_) | FrameStorageSlotId::ActivationBase => {
                            if let Some(&orig) = ptr_origin.get(&value_register) {
                                mark_ptr_escaped(
                                    orig,
                                    &mut local_escaped_mutably,
                                    &mut param_mutated_at_8,
                                );
                            }
                        }
                    }
                    // If the stored value is a pointer stored into non-Outgoing frame storage, mark it escaped.
                    if !matches!(slot.expand(), FrameStorageSlotId::Outgoing(_))
                        && let Some(&orig) = ptr_origin.get(&value_register)
                    {
                        mark_ptr_escaped(orig, &mut local_escaped_mutably, &mut param_mutated_at_8);
                    }
                }
                SelectedInstructionKind::Store {
                    byte_offset,
                    byte_size,
                } if inst.operands.len() == 2 => {
                    let pointer_register = inst.operands[0].virtual_register;
                    let value_register = inst.operands[1].virtual_register;
                    if let Some(&orig) = ptr_origin.get(&pointer_register) {
                        match orig {
                            PtrOriginKind::Local { slot, offset } => {
                                if let Some(total_off) = offset.checked_add(byte_offset) {
                                    record_local_store(
                                        slot,
                                        total_off,
                                        u32::from(byte_size),
                                        Some(value_register),
                                        &mut local_qwords,
                                        &mut local_escaped_mutably,
                                    );
                                } else {
                                    local_escaped_mutably.insert(slot);
                                }
                            }
                            PtrOriginKind::EntryView { view, offset } => {
                                if store_overlaps_entry_view_offset_8(
                                    offset,
                                    byte_offset,
                                    u64::from(byte_size),
                                ) {
                                    param_mutated_at_8.insert(ParamPtrNode::EntryView(view));
                                }
                            }
                            PtrOriginKind::Incoming {
                                parameter_index,
                                offset,
                            } => {
                                if store_overlaps_entry_view_offset_8(
                                    offset,
                                    byte_offset,
                                    u64::from(byte_size),
                                ) {
                                    param_mutated_at_8
                                        .insert(ParamPtrNode::IncomingDirect(parameter_index));
                                }
                                if store_overlaps_offset_0(
                                    offset,
                                    byte_offset,
                                    u64::from(byte_size),
                                ) {
                                    param_mutated_at_8
                                        .insert(ParamPtrNode::IncomingDeref(parameter_index));
                                }
                            }
                            PtrOriginKind::IncomingDeref {
                                parameter_index,
                                offset,
                            } => {
                                if store_overlaps_entry_view_offset_8(
                                    offset,
                                    byte_offset,
                                    u64::from(byte_size),
                                ) {
                                    param_mutated_at_8
                                        .insert(ParamPtrNode::IncomingDeref(parameter_index));
                                }
                            }
                        }
                    }
                    if let Some(&orig) = ptr_origin.get(&value_register) {
                        mark_ptr_escaped(orig, &mut local_escaped_mutably, &mut param_mutated_at_8);
                    }
                }
                SelectedInstructionKind::CopyI64
                | SelectedInstructionKind::AddressOffset { .. } => {
                    if inst.operands.len() == 2 {
                        let source = inst.operands[0].virtual_register;
                        let destination = inst.operands[1].virtual_register;
                        if let Some(&orig) = ptr_origin.get(&source)
                            && !ptr_origin.contains_key(&destination)
                        {
                            // Pointer flowed into a non-SSA or offset-overflowing register:
                            // conservatively mark it escaped so later writes cannot bypass tracking.
                            mark_ptr_escaped(
                                orig,
                                &mut local_escaped_mutably,
                                &mut param_mutated_at_8,
                            );
                        }
                    }
                }
                SelectedInstructionKind::Load64 { byte_offset } if inst.operands.len() == 2 => {
                    let pointer_register = inst.operands[0].virtual_register;
                    let destination = inst.operands[1].virtual_register;
                    if let Some(&PtrOriginKind::Incoming {
                        parameter_index,
                        offset,
                    }) = ptr_origin.get(&pointer_register)
                        && offset.checked_add(byte_offset) == Some(0)
                        && !ptr_origin.contains_key(&destination)
                    {
                        param_mutated_at_8.insert(ParamPtrNode::IncomingDeref(parameter_index));
                    }
                }
                SelectedInstructionKind::Load64Frame {
                    slot: packed_slot,
                    byte_offset: 0,
                } if let FrameStorageSlotId::Incoming {
                    parameter_index, ..
                } = packed_slot.expand()
                    && !inst.operands.is_empty() =>
                {
                    let destination = inst.operands[0].virtual_register;
                    if !ptr_origin.contains_key(&destination) {
                        param_mutated_at_8.insert(ParamPtrNode::IncomingDeref(parameter_index));
                    }
                }
                SelectedInstructionKind::FrameAddress { slot, .. } => {
                    if let Some(op0) = inst.operands.first()
                        && !ptr_origin.contains_key(&op0.virtual_register)
                    {
                        match slot.expand() {
                            FrameStorageSlotId::Local(local) => {
                                local_escaped_mutably.insert(local);
                            }
                            FrameStorageSlotId::Incoming {
                                parameter_index, ..
                            } => {
                                param_mutated_at_8
                                    .insert(ParamPtrNode::IncomingDirect(parameter_index));
                                param_mutated_at_8
                                    .insert(ParamPtrNode::IncomingDeref(parameter_index));
                            }
                            FrameStorageSlotId::ActivationBase
                            | FrameStorageSlotId::Outgoing(_) => {}
                        }
                    }
                }
                SelectedInstructionKind::StoreEncodedScalar => {
                    for operand in &inst.operands {
                        if !matches!(operand.access, RegisterOperandAccess::Def)
                            && let Some(&orig) = ptr_origin.get(&operand.virtual_register)
                        {
                            mark_ptr_escaped(
                                orig,
                                &mut local_escaped_mutably,
                                &mut param_mutated_at_8,
                            );
                        }
                    }
                }
                SelectedInstructionKind::Load8 { .. }
                | SelectedInstructionKind::Load16 { .. }
                | SelectedInstructionKind::Load32 { .. }
                | SelectedInstructionKind::Load64 { .. }
                | SelectedInstructionKind::Load64Frame { .. }
                | SelectedInstructionKind::Load8Frame { .. }
                | SelectedInstructionKind::Load16Frame { .. }
                | SelectedInstructionKind::Load32Frame { .. }
                | SelectedInstructionKind::MaterializeI64 { .. } => {}
                SelectedInstructionKind::CopyBytes
                | SelectedInstructionKind::VectorCopyBytes
                | SelectedInstructionKind::StreamingCopy
                | SelectedInstructionKind::ZeroBytes
                | SelectedInstructionKind::VectorZeroBytes
                | SelectedInstructionKind::LoadEncodedScalar
                | SelectedInstructionKind::ScanByteSequence { .. }
                | SelectedInstructionKind::CompareByteSequences
                | SelectedInstructionKind::LoadPacked { .. }
                | SelectedInstructionKind::StorePacked { .. }
                | SelectedInstructionKind::Store { .. }
                | SelectedInstructionKind::ByteViewAddress
                | SelectedInstructionKind::Load8Indexed
                | SelectedInstructionKind::Load16Indexed
                | SelectedInstructionKind::Load32Indexed
                | SelectedInstructionKind::Load64Indexed
                | SelectedInstructionKind::LoadIndexed { .. }
                | SelectedInstructionKind::StoreIndexed { .. }
                | SelectedInstructionKind::CompareMemI64 { .. }
                | SelectedInstructionKind::CompareMemI64Immediate { .. }
                | SelectedInstructionKind::AddMemI64 { .. }
                | SelectedInstructionKind::Load64Pair { .. }
                | SelectedInstructionKind::Store64Pair { .. }
                | SelectedInstructionKind::Store64 { .. }
                | SelectedInstructionKind::Store8Frame { .. }
                | SelectedInstructionKind::Store16Frame { .. }
                | SelectedInstructionKind::Store32Frame { .. }
                | SelectedInstructionKind::LoadFloat64Frame { .. }
                | SelectedInstructionKind::StoreFloat64Frame { .. }
                | SelectedInstructionKind::ImageAddress { .. }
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
                | selected_instructions::selected_instruction_family!(branch)
                | selected_instructions::selected_instruction_family!(call_return)
                | selected_instructions::selected_instruction_family!(comparison)
                | selected_instructions::selected_instruction_family!(bit_count)
                | selected_instructions::selected_instruction_family!(shift)
                | selected_instructions::selected_instruction_family!(extension)
                | selected_instructions::selected_instruction_family!(bitwise)
                | selected_instructions::selected_instruction_family!(division)
                | selected_instructions::selected_instruction_family!(integer_arithmetic) => {
                    // Direct frame writes on local, incoming, or outgoing slots invalidate/escape them.
                    if let Some((slot, true, byte_offset, width)) = direct_frame_access(&inst.kind)
                    {
                        match slot {
                            FrameStorageSlotId::Local(local) => {
                                record_local_store(
                                    local,
                                    byte_offset,
                                    width as u32,
                                    None,
                                    &mut local_qwords,
                                    &mut local_escaped_mutably,
                                );
                            }
                            FrameStorageSlotId::Incoming {
                                parameter_index, ..
                            } => {
                                if store_overlaps_entry_view_offset_8(0, byte_offset, width as u64)
                                {
                                    param_mutated_at_8
                                        .insert(ParamPtrNode::IncomingDirect(parameter_index));
                                }
                                if store_overlaps_offset_0(0, byte_offset, width as u64) {
                                    param_mutated_at_8
                                        .insert(ParamPtrNode::IncomingDeref(parameter_index));
                                }
                            }
                            FrameStorageSlotId::Outgoing(out_slot)
                                if out_slot.role
                                    == selected_instructions::OutgoingArgumentSlotRole::Argument =>
                            {
                                if store_overlaps_entry_view_offset_8(0, byte_offset, width as u64)
                                {
                                    outgoing_qwords.insert(
                                        (out_slot.invocation_site, out_slot.argument_index, 8),
                                        QwordLattice::Top,
                                    );
                                }
                                if store_overlaps_offset_0(0, byte_offset, width as u64) {
                                    outgoing_ptrs.insert(
                                        (out_slot.invocation_site, out_slot.argument_index),
                                        None,
                                    );
                                }
                            }
                            FrameStorageSlotId::Outgoing(_) | FrameStorageSlotId::ActivationBase => {
                            }
                        }
                        for operand in &inst.operands {
                            if !matches!(operand.access, RegisterOperandAccess::Def)
                                && let Some(&orig) = ptr_origin.get(&operand.virtual_register)
                            {
                                mark_ptr_escaped(
                                    orig,
                                    &mut local_escaped_mutably,
                                    &mut param_mutated_at_8,
                                );
                            }
                        }
                    } else if let Some((true, byte_offset, width)) = pointer_access(&inst.kind) {
                        if let Some(op0) = inst.operands.first()
                            && let Some(&orig) = ptr_origin.get(&op0.virtual_register)
                        {
                            match orig {
                                PtrOriginKind::Local { slot, offset } => {
                                    if let Some(total_off) = offset.checked_add(byte_offset) {
                                        record_local_store(
                                            slot,
                                            total_off,
                                            width as u32,
                                            None,
                                            &mut local_qwords,
                                            &mut local_escaped_mutably,
                                        );
                                    } else {
                                        local_escaped_mutably.insert(slot);
                                    }
                                }
                                PtrOriginKind::EntryView { view, offset } => {
                                    if store_overlaps_entry_view_offset_8(
                                        offset,
                                        byte_offset,
                                        width as u64,
                                    ) {
                                        param_mutated_at_8.insert(ParamPtrNode::EntryView(view));
                                    }
                                }
                                PtrOriginKind::Incoming {
                                    parameter_index,
                                    offset,
                                } => {
                                    if store_overlaps_entry_view_offset_8(
                                        offset,
                                        byte_offset,
                                        width as u64,
                                    ) {
                                        param_mutated_at_8
                                            .insert(ParamPtrNode::IncomingDirect(parameter_index));
                                    }
                                    if store_overlaps_offset_0(offset, byte_offset, width as u64) {
                                        param_mutated_at_8
                                            .insert(ParamPtrNode::IncomingDeref(parameter_index));
                                    }
                                }
                                PtrOriginKind::IncomingDeref {
                                    parameter_index,
                                    offset,
                                } => {
                                    if store_overlaps_entry_view_offset_8(
                                        offset,
                                        byte_offset,
                                        width as u64,
                                    ) {
                                        param_mutated_at_8
                                            .insert(ParamPtrNode::IncomingDeref(parameter_index));
                                    }
                                }
                            }
                        }
                        for operand in inst.operands.iter().skip(1) {
                            if !matches!(operand.access, RegisterOperandAccess::Def)
                                && let Some(&orig) = ptr_origin.get(&operand.virtual_register)
                            {
                                mark_ptr_escaped(
                                    orig,
                                    &mut local_escaped_mutably,
                                    &mut param_mutated_at_8,
                                );
                            }
                        }
                    } else if register_op_purity(&inst.kind).is_none()
                        && !matches!(inst.kind, SelectedInstructionKind::LoadEncodedScalar)
                    {
                        if let Some(selected_instructions::SelectedCallTarget::Machine(
                            callee_machine,
                        )) = inst.kind.call_target()
                            && let Some(callee_idx) = machine_index(callee_machine)
                            && !untracked_direct_callees.contains(&callee_idx)
                        {
                            untracked_direct_callees.push(callee_idx);
                        }
                        // Unknown side-effecting instruction: conservatively mark any pointer operand escaped
                        // and record any call provenance as an unknown call site.
                        for &op_id in inst.provenance.operations_slice() {
                            unknown_call_sites_buf
                                .push(semantic_vocabulary::InvocationSite::Operation(op_id));
                        }
                        for &edge_id in inst.provenance.edges_slice() {
                            unknown_call_sites_buf
                                .push(semantic_vocabulary::InvocationSite::InvokeNoNormal(edge_id));
                        }
                        for operand in &inst.operands {
                            if !matches!(operand.access, RegisterOperandAccess::Def)
                                && let Some(&orig) = ptr_origin.get(&operand.virtual_register)
                            {
                                mark_ptr_escaped(
                                    orig,
                                    &mut local_escaped_mutably,
                                    &mut param_mutated_at_8,
                                );
                            }
                        }
                    } else if !matches!(inst.kind, SelectedInstructionKind::LoadEncodedScalar)
                        && inst.operands.iter().any(|operand| {
                            matches!(
                                operand.access,
                                RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                            )
                        })
                    {
                        // Pure register-producing operations other than CopyI64 / AddressOffset
                        // (e.g. WrappingAddI64, ExactAddI64, SelectI64, bitwise ops) can derive an
                        // untracked aliasing pointer from a tracked pointer operand.
                        for operand in &inst.operands {
                            if !matches!(operand.access, RegisterOperandAccess::Def)
                                && let Some(&orig) = ptr_origin.get(&operand.virtual_register)
                            {
                                mark_ptr_escaped(
                                    orig,
                                    &mut local_escaped_mutably,
                                    &mut param_mutated_at_8,
                                );
                            }
                        }
                    }
                }
            }
        }
        let term = selected_instructions::terminator_instruction(&block.terminator);
        if let Some(selected_instructions::SelectedCallTarget::Machine(callee_machine)) =
            term.kind.call_target()
            && let Some(callee_idx) = machine_index(callee_machine)
            && !untracked_direct_callees.contains(&callee_idx)
        {
            untracked_direct_callees.push(callee_idx);
        }
        if matches!(
            block.terminator,
            selected_instructions::SelectedTerminator::TailCall { .. }
                | selected_instructions::SelectedTerminator::InvokeNoNormal { .. }
                | selected_instructions::SelectedTerminator::OperationInvokeNoNormal { .. }
        ) {
            for &op_id in term.provenance.operations_slice() {
                unknown_call_sites_buf.push(semantic_vocabulary::InvocationSite::Operation(op_id));
            }
            for &edge_id in term.provenance.edges_slice() {
                unknown_call_sites_buf
                    .push(semantic_vocabulary::InvocationSite::InvokeNoNormal(edge_id));
            }
        }
        for operand in &term.operands {
            if !matches!(operand.access, RegisterOperandAccess::Def)
                && let Some(&orig) = ptr_origin.get(&operand.virtual_register)
            {
                mark_ptr_escaped(orig, &mut local_escaped_mutably, &mut param_mutated_at_8);
            }
        }
        for succ in crate::selected_rewrites::successors::terminator_successors(&block.terminator) {
            let is_et_cont = matches!(
                succ.role,
                selected_instructions::SelectedSuccessorRole::EdgeTransferContinuation
            );
            selected_instructions::compaction::successor_registers(succ, |role, reg| {
                let escapes = match role {
                    selected_instructions::compaction::EdgeRegister::Argument
                    | selected_instructions::compaction::EdgeRegister::Case => true,
                    selected_instructions::compaction::EdgeRegister::Structural => !is_et_cont,
                    selected_instructions::compaction::EdgeRegister::Parameter
                    | selected_instructions::compaction::EdgeRegister::CaseParameter => false,
                };
                if escapes && let Some(&orig) = ptr_origin.get(&reg) {
                    mark_ptr_escaped(orig, &mut local_escaped_mutably, &mut param_mutated_at_8);
                }
            });
        }
    }

    // Resolve stack-passed pointer arguments against known direct internal calls.
    // Any outgoing pointer pass that does not match a unique known direct internal call
    // (for example an external or indirect call) escapes conservatively.
    if !outgoing_ptr_passes.is_empty() {
        let unknown_call_sites: FlatSet<semantic_vocabulary::InvocationSite> =
            unknown_call_sites_buf.into_iter().collect();
        for (site, arg_idx, orig) in outgoing_ptr_passes {
            if unknown_call_sites.contains(&site) {
                mark_ptr_escaped(orig, &mut local_escaped_mutably, &mut param_mutated_at_8);
                continue;
            }
            let mut matched_callee: Option<usize> = None;
            let mut ambiguous = false;
            for call in &direct_calls {
                if call.invocation_sites.contains(&site) {
                    if matched_callee.is_some() {
                        ambiguous = true;
                        break;
                    }
                    matched_callee = Some(call.callee_idx);
                }
            }
            if !ambiguous && let Some(callee_idx) = matched_callee {
                record_direct_pass(
                    orig,
                    callee_idx,
                    ParamPtrNode::IncomingDeref(arg_idx),
                    &mut local_passed_to_call,
                    &mut local_escaped_mutably,
                    &mut param_mutated_at_8,
                    &mut param_forwarded,
                );
            } else {
                mark_ptr_escaped(orig, &mut local_escaped_mutably, &mut param_mutated_at_8);
            }
        }
    }

    if !outgoing_addr_taken.is_empty() {
        for &(site, arg_idx) in outgoing_addr_taken.iter() {
            outgoing_qwords.insert((site, arg_idx, 8), QwordLattice::Top);
            outgoing_ptrs.insert((site, arg_idx), None);
        }
    }

    FuncAnalysis {
        const_gpr,
        ptr_origin,
        vreg_qword,
        local_qwords,
        local_passed_to_call,
        local_escaped_mutably,
        outgoing_qwords,
        outgoing_ptrs,
        param_mutated_at_8,
        param_forwarded,
        direct_calls,
        untracked_direct_callees,
        has_encoded_scalar,
    }
}
