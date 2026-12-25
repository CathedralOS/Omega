// Pointer origin classification and loop write summaries for LICM.
// Mirrors Omega `cleanup/licm/write_and_pointer_analysis.omg`.

use super::*;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(in crate::selected_rewrites::vector_promotion) enum LicmPtrRoot {
    Local(LocalStorageSlotId),
    Incoming {
        parameter_index: u32,
        abi_stack_byte_offset: u32,
    },
    StructuralParam {
        place: PlaceId,
        access: StructuralAccess,
    },
    ReadOnlyStatic {
        owner: Option<MachineId>,
        operation: OperationId,
        place: PlaceId,
    },
    External(VirtualRegisterId),
}

#[derive(Default)]
pub(in crate::selected_rewrites::vector_promotion) struct PtrOriginInfo {
    pub(in crate::selected_rewrites::vector_promotion) origins: VregStampMap<(LicmPtrRoot, u32)>,
    pub(in crate::selected_rewrites::vector_promotion) escaped_locals: SmallSet<LocalStorageSlotId>,
    pub(in crate::selected_rewrites::vector_promotion) escaped_incoming: SmallSet<(u32, u32)>,
    pub(in crate::selected_rewrites::vector_promotion) escaped_owned_params: Vec<PlaceId>,
    pub(in crate::selected_rewrites::vector_promotion) escaped_mutable_params: Vec<PlaceId>,
    /// Canonical function-level pointer register for each `StructuralParam` place
    /// (either its entry `StructuralParameter` vreg or its `Incoming` `Load64` vreg),
    /// paired with `Some(def_block_idx)` if defined by an instruction or `None` if entry-live.
    pub(in crate::selected_rewrites::vector_promotion) param_root_vreg:
        Vec<(PlaceId, VirtualRegisterId, Option<usize>)>,
}

impl PtrOriginInfo {
    pub(in crate::selected_rewrites::vector_promotion) fn clear(&mut self) {
        self.origins.clear();
        self.escaped_locals.clear();
        self.escaped_incoming.clear();
        self.escaped_owned_params.clear();
        self.escaped_mutable_params.clear();
        self.param_root_vreg.clear();
    }
}

#[derive(Default)]
pub(in crate::selected_rewrites::vector_promotion) struct PtrOriginScratch {
    param_access_by_place: Vec<(PlaceId, StructuralAccess)>,
    stack_by_value_places: Vec<PlaceId>,
    abi_transport_zero_place: StampMap<PlaceId>,
    incoming_addr_vregs: StampSet,
    prop_edges: Vec<(VirtualRegisterId, VirtualRegisterId, u32)>,
    worklist: Vec<VirtualRegisterId>,
}

fn lookup_place_access(
    table: &[(PlaceId, StructuralAccess)],
    place: PlaceId,
) -> Option<StructuralAccess> {
    table
        .iter()
        .find_map(|&(p, access)| (p == place).then_some(access))
}

pub(super) fn push_unique_place(places: &mut Vec<PlaceId>, place: PlaceId) {
    if !places.contains(&place) {
        places.push(place);
    }
}

pub(in crate::selected_rewrites::vector_promotion) fn build_pointer_origins(
    function: &SelectedFunction,
    is_multi_def: impl Fn(VirtualRegisterId) -> bool,
) -> PtrOriginInfo {
    let mut out = PtrOriginInfo::default();
    let mut scratch = PtrOriginScratch::default();
    build_pointer_origins_into(function, is_multi_def, &mut out, &mut scratch);
    out
}

pub(in crate::selected_rewrites::vector_promotion) fn build_pointer_origins_into(
    function: &SelectedFunction,
    is_multi_def: impl Fn(VirtualRegisterId) -> bool,
    out: &mut PtrOriginInfo,
    scratch: &mut PtrOriginScratch,
) {
    out.clear();
    scratch.param_access_by_place.clear();
    scratch.stack_by_value_places.clear();
    scratch.abi_transport_zero_place.clear();
    scratch.incoming_addr_vregs.clear();
    scratch.prop_edges.clear();
    scratch.worklist.clear();
    let param_access_by_place = &mut scratch.param_access_by_place;
    let stack_by_value_places = &mut scratch.stack_by_value_places;
    if let Some(structural) = &function.structural {
        for p in &structural.parameters {
            if lookup_place_access(param_access_by_place, p.semantic.place).is_none() {
                param_access_by_place.push((p.semantic.place, p.semantic.access));
            }
            if matches!(
                p.target.placement.locations.first(),
                Some(ValueLocation::Stack { .. })
            ) {
                push_unique_place(stack_by_value_places, p.semantic.place);
            }
        }
    }
    for (_, params) in &function.structural_block_parameters {
        for p in params.iter() {
            if lookup_place_access(param_access_by_place, p.place).is_none() {
                param_access_by_place.push((p.place, p.access));
            }
        }
    }

    let origins = &mut out.origins;
    let param_root_vreg = &mut out.param_root_vreg;
    let abi_transport_zero_place = &mut scratch.abi_transport_zero_place;
    let escaped_locals = &mut out.escaped_locals;
    let escaped_incoming = &mut out.escaped_incoming;
    let escaped_owned_params = &mut out.escaped_owned_params;
    let escaped_mutable_params = &mut out.escaped_mutable_params;
    let mark_escaped = |root: LicmPtrRoot,
                        is_edge_use: bool,
                        escaped_locals: &mut SmallSet<LocalStorageSlotId>,
                        escaped_incoming: &mut SmallSet<(u32, u32)>,
                        escaped_owned_params: &mut Vec<PlaceId>,
                        escaped_mutable_params: &mut Vec<PlaceId>| {
        match root {
            LicmPtrRoot::Local(s) => {
                escaped_locals.insert(s);
            }
            LicmPtrRoot::Incoming {
                parameter_index,
                abi_stack_byte_offset,
            } => {
                escaped_incoming.insert((parameter_index, abi_stack_byte_offset));
            }
            LicmPtrRoot::StructuralParam {
                place,
                access: StructuralAccess::Owned,
            } => {
                push_unique_place(escaped_owned_params, place);
            }
            LicmPtrRoot::StructuralParam {
                place,
                access: StructuralAccess::MutableBorrow,
            } if !is_edge_use => {
                push_unique_place(escaped_mutable_params, place);
            }
            LicmPtrRoot::StructuralParam { .. }
            | LicmPtrRoot::ReadOnlyStatic { .. }
            | LicmPtrRoot::External(_) => {}
        }
    };
    for r in &function.virtual_registers {
        match r.origin {
            VirtualRegisterOrigin::StructuralParameter { place, .. } => {
                if let Some(access) = lookup_place_access(param_access_by_place, place) {
                    if is_multi_def(r.id) {
                        mark_escaped(
                            LicmPtrRoot::StructuralParam { place, access },
                            false,
                            escaped_locals,
                            escaped_incoming,
                            escaped_owned_params,
                            escaped_mutable_params,
                        );
                    } else {
                        origins.insert(r.id, (LicmPtrRoot::StructuralParam { place, access }, 0));
                        if !param_root_vreg.iter().any(|&(p, _, _)| p == place) {
                            param_root_vreg.push((place, r.id, None));
                        }
                    }
                }
            }
            VirtualRegisterOrigin::EntryParameter { .. } => {
                if !is_multi_def(r.id) {
                    origins.insert(r.id, (LicmPtrRoot::External(r.id), 0));
                }
            }
            VirtualRegisterOrigin::AbiTransport {
                place,
                byte_offset: 0,
                ..
            } => {
                abi_transport_zero_place.insert(r.id.0, place);
            }
            VirtualRegisterOrigin::ActivationOwner
            | VirtualRegisterOrigin::BlockParameter { .. }
            | VirtualRegisterOrigin::InstructionScratch { .. }
            | VirtualRegisterOrigin::StructuralObservation { .. }
            | VirtualRegisterOrigin::ScalarAbiAddress { .. }
            | VirtualRegisterOrigin::SpillAddress { .. }
            | VirtualRegisterOrigin::AbiTransport { .. }
            | VirtualRegisterOrigin::InstructionResult { .. } => {}
        }
    }

    let incoming_addr_vregs = &mut scratch.incoming_addr_vregs;
    let mut any_incoming_addr = false;
    let prop_edges = &mut scratch.prop_edges;
    for block in &function.blocks {
        for inst in &block.instructions {
            #[allow(clippy::wildcard_enum_match_arm)]
            // Single pass collects pointer roots and CopyI64/AddressOffset propagation edges.
            match inst.kind {
                SelectedInstructionKind::ImageAddress {
                    reference: SelectedImageAddressReference::ByteLiteral { operation, place },
                } if !inst.operands.is_empty() => {
                    let dst = inst.operands[0].virtual_register;
                    if !is_multi_def(dst) {
                        origins.insert(
                            dst,
                            (
                                LicmPtrRoot::ReadOnlyStatic {
                                    owner: None,
                                    operation,
                                    place,
                                },
                                0,
                            ),
                        );
                    }
                }
                SelectedInstructionKind::ImageAddress {
                    reference:
                        SelectedImageAddressReference::InlinedByteLiteral {
                            owner,
                            operation,
                            place,
                        },
                } if !inst.operands.is_empty() => {
                    let dst = inst.operands[0].virtual_register;
                    if !is_multi_def(dst) {
                        origins.insert(
                            dst,
                            (
                                LicmPtrRoot::ReadOnlyStatic {
                                    owner: Some(owner),
                                    operation,
                                    place,
                                },
                                0,
                            ),
                        );
                    }
                }
                SelectedInstructionKind::FrameAddress { slot, byte_offset } => {
                    let root = match slot {
                        FrameStorageSlotId::Local(s) => Some(LicmPtrRoot::Local(s)),
                        FrameStorageSlotId::Incoming {
                            parameter_index,
                            abi_stack_byte_offset,
                        } => {
                            if let Some(dst_op) = inst.operands.first()
                                && let Some(&place) =
                                    abi_transport_zero_place.get(dst_op.virtual_register.0)
                                && stack_by_value_places.contains(&place)
                                && let Some(access) =
                                    lookup_place_access(param_access_by_place, place)
                            {
                                Some(LicmPtrRoot::StructuralParam { place, access })
                            } else {
                                Some(LicmPtrRoot::Incoming {
                                    parameter_index,
                                    abi_stack_byte_offset,
                                })
                            }
                        }
                        FrameStorageSlotId::ActivationBase | FrameStorageSlotId::Outgoing(_) => {
                            None
                        }
                    };
                    let Some(root) = root else {
                        continue;
                    };
                    let Some(dst_op) = inst.operands.first() else {
                        mark_escaped(
                            root,
                            false,
                            escaped_locals,
                            escaped_incoming,
                            escaped_owned_params,
                            escaped_mutable_params,
                        );
                        continue;
                    };
                    let dst = dst_op.virtual_register;
                    if is_multi_def(dst) {
                        // An untracked multi-def address register can alias this slot anywhere.
                        mark_escaped(
                            root,
                            false,
                            escaped_locals,
                            escaped_incoming,
                            escaped_owned_params,
                            escaped_mutable_params,
                        );
                        continue;
                    }
                    if matches!(slot, FrameStorageSlotId::Incoming { .. }) && byte_offset == 0 {
                        incoming_addr_vregs.insert(dst.0);
                        any_incoming_addr = true;
                    }
                    origins.insert(dst, (root, byte_offset));
                }
                SelectedInstructionKind::CopyI64 if inst.operands.len() == 2 => {
                    let dst = inst.operands[1].virtual_register;
                    if !is_multi_def(dst) {
                        prop_edges.push((inst.operands[0].virtual_register, dst, 0));
                    }
                }
                SelectedInstructionKind::AddressOffset { byte_offset }
                    if inst.operands.len() == 2 =>
                {
                    let dst = inst.operands[1].virtual_register;
                    if !is_multi_def(dst) {
                        prop_edges.push((inst.operands[0].virtual_register, dst, byte_offset));
                    }
                }
                _ => {}
            }
        }
    }

    if any_incoming_addr {
        for (b_idx, block) in function.blocks.iter().enumerate() {
            for inst in &block.instructions {
                if let SelectedInstructionKind::Load64 { byte_offset: 0 } = inst.kind
                    && inst.operands.len() == 2
                    && incoming_addr_vregs.contains(inst.operands[0].virtual_register.0)
                {
                    let dst = inst.operands[1].virtual_register;
                    if let Some(&place) = abi_transport_zero_place.get(dst.0)
                        && !stack_by_value_places.contains(&place)
                        && let Some(access) = lookup_place_access(param_access_by_place, place)
                    {
                        let root = LicmPtrRoot::StructuralParam { place, access };
                        if is_multi_def(dst) {
                            mark_escaped(
                                root,
                                false,
                                escaped_locals,
                                escaped_incoming,
                                escaped_owned_params,
                                escaped_mutable_params,
                            );
                        } else {
                            origins.insert(dst, (root, 0));
                            if !param_root_vreg.iter().any(|&(p, _, _)| p == place) {
                                param_root_vreg.push((place, dst, Some(b_idx)));
                            }
                        }
                    }
                }
            }
        }
    }

    if !prop_edges.is_empty() && origins.len() > 0 {
        // Record initial seeds before sorting edges by source register for O(E log E) BFS.
        let worklist = &mut scratch.worklist;
        prop_edges.sort_unstable_by_key(|edge| edge.0.0);
        for &(src, _, _) in prop_edges.iter() {
            if origins.get(&src).is_some() && worklist.last().copied() != Some(src) {
                worklist.push(src);
            }
        }
        let mut head = 0usize;
        while head < worklist.len() {
            let src = worklist[head];
            head += 1;
            let Some(&(root, off)) = origins.get(&src) else {
                continue;
            };
            let start = prop_edges.partition_point(|edge| edge.0.0 < src.0);
            for &(edge_src, dst, byte_offset) in &prop_edges[start..] {
                if edge_src != src {
                    break;
                }
                let propagated = if byte_offset == 0 {
                    Some((root, off))
                } else {
                    off.checked_add(byte_offset).map(|sum| (root, sum))
                };
                if let Some(orig) = propagated
                    && origins.get(&dst).is_none()
                {
                    origins.insert(dst, orig);
                    worklist.push(dst);
                }
            }
        }
    }

    for block in &function.blocks {
        for inst in &block.instructions {
            for (pos, op) in inst.operands.iter().enumerate() {
                if matches!(op.access, RegisterOperandAccess::Def) {
                    continue;
                }
                let Some(&(root, _)) = origins.get(&op.virtual_register) else {
                    continue;
                };
                // A CopyI64 / AddressOffset is only non-escaping if its destination
                // stayed tracked in `origins` (not multi-def and no offset overflow).
                let safe_copy_or_offset = matches!(
                    inst.kind,
                    SelectedInstructionKind::CopyI64
                        | SelectedInstructionKind::AddressOffset { .. }
                ) && inst
                    .operands
                    .get(1)
                    .is_some_and(|d| origins.get(&d.virtual_register).is_some());
                let safe_use = (pos == 0
                    && (safe_copy_or_offset
                        || matches!(
                            inst.kind,
                            SelectedInstructionKind::CopyBytes
                                | SelectedInstructionKind::ZeroBytes
                                | SelectedInstructionKind::PackedInterleave3U8x16RegsToMem
                                | SelectedInstructionKind::PackedInterleave4U8x16RegsToMem
                                | SelectedInstructionKind::PackedInterleave4U8x8RegsToMem
                                | SelectedInstructionKind::PackedDeinterleave3U8x16MemToRegs
                                | SelectedInstructionKind::PackedDeinterleave4U8x16MemToRegs
                        )
                        || pointer_access(&inst.kind).is_some()))
                    || (pos == 1 && matches!(inst.kind, SelectedInstructionKind::CopyBytes))
                    || packed_op_spec(&inst.kind).is_some_and(|spec| pos <= spec.in_count);
                if !safe_use {
                    mark_escaped(
                        root,
                        false,
                        escaped_locals,
                        escaped_incoming,
                        escaped_owned_params,
                        escaped_mutable_params,
                    );
                }
            }
        }
        let term = terminator_instruction(&block.terminator);
        for op in &term.operands {
            if let Some(&(root, _)) = origins.get(&op.virtual_register) {
                mark_escaped(
                    root,
                    false,
                    escaped_locals,
                    escaped_incoming,
                    escaped_owned_params,
                    escaped_mutable_params,
                );
            }
        }
        for succ in terminator_successors(&block.terminator) {
            successor_registers(succ, |role, reg| {
                if !matches!(role, EdgeRegister::Parameter | EdgeRegister::CaseParameter)
                    && let Some(&(root, _)) = origins.get(&reg)
                {
                    mark_escaped(
                        root,
                        true,
                        escaped_locals,
                        escaped_incoming,
                        escaped_owned_params,
                        escaped_mutable_params,
                    );
                }
            });
        }
    }
}

pub(super) struct LoopWriteSummary {
    pub(super) has_any_write: bool,
    pub(super) has_unknown_write: bool,
    pub(super) has_unknown_ptr_write: bool,
    pub(super) written_locals: SmallSet<LocalStorageSlotId>,
    pub(super) written_incoming: SmallSet<(u32, u32)>,
    pub(super) written_places: Vec<PlaceId>,
    pub(super) written_descriptor_places: Vec<PlaceId>,
}

#[derive(Default)]
pub(super) struct LoopWriteScratch {
    loop_inst_ids: StampSet,
    rostered_write_insts: StampSet,
}

impl LoopWriteScratch {
    #[cfg(test)]
    pub(super) fn new() -> Self {
        Self {
            loop_inst_ids: StampSet::new(),
            rostered_write_insts: StampSet::new(),
        }
    }

    fn clear(&mut self) {
        self.loop_inst_ids.clear();
        self.rostered_write_insts.clear();
    }
}

#[cfg(test)]
pub(super) fn analyze_loop_writes(
    function: &SelectedFunction,
    ordered_loop_blocks: &[usize],
    loop_ptr_origins: &VregStampMap<(LicmPtrRoot, u32)>,
) -> LoopWriteSummary {
    let mut scratch = LoopWriteScratch::new();
    analyze_loop_writes_with_scratch(
        function,
        ordered_loop_blocks,
        loop_ptr_origins,
        &mut scratch,
        false,
    )
}

pub(super) fn analyze_loop_writes_with_scratch(
    function: &SelectedFunction,
    ordered_loop_blocks: &[usize],
    loop_ptr_origins: &VregStampMap<(LicmPtrRoot, u32)>,
    scratch: &mut LoopWriteScratch,
    ignore_direct_internal_calls: bool,
) -> LoopWriteSummary {
    let mut summary = LoopWriteSummary {
        has_any_write: false,
        has_unknown_write: false,
        has_unknown_ptr_write: false,
        written_locals: SmallSet::new(),
        written_incoming: SmallSet::new(),
        written_places: Vec::new(),
        written_descriptor_places: Vec::new(),
    };
    let has_mem_accesses = !function.memory_accesses.is_empty();
    scratch.clear();
    let loop_inst_ids = &mut scratch.loop_inst_ids;
    let rostered_write_insts = &mut scratch.rostered_write_insts;
    if has_mem_accesses {
        for &b in ordered_loop_blocks {
            for inst in &function.blocks[b].instructions {
                loop_inst_ids.insert(inst.id.0);
            }
        }
        for access in &function.memory_accesses {
            if !loop_inst_ids.contains(access.instruction.0) {
                continue;
            }
            match access.role {
                SelectedMemoryAccessRole::WriteLocal { slot } => {
                    summary.has_any_write = true;
                    summary.written_locals.insert(slot);
                    push_unique_place(&mut summary.written_places, access.place);
                    push_unique_place(&mut summary.written_descriptor_places, access.place);
                    rostered_write_insts.insert(access.instruction.0);
                }
                SelectedMemoryAccessRole::WritePlace => {
                    summary.has_any_write = true;
                    push_unique_place(&mut summary.written_places, access.place);
                    push_unique_place(&mut summary.written_descriptor_places, access.place);
                    rostered_write_insts.insert(access.instruction.0);
                }
                SelectedMemoryAccessRole::WriteBacking
                | SelectedMemoryAccessRole::WriteBackingSpan
                | SelectedMemoryAccessRole::WriteOutgoing { .. }
                | SelectedMemoryAccessRole::WriteIndexedPrimitive { .. }
                | SelectedMemoryAccessRole::WriteIndexedStructural { .. }
                | SelectedMemoryAccessRole::WriteByteSpan { .. }
                | SelectedMemoryAccessRole::WriteByteSequence { .. }
                | SelectedMemoryAccessRole::WriteElementView { .. } => {
                    summary.has_any_write = true;
                    push_unique_place(&mut summary.written_places, access.place);
                    rostered_write_insts.insert(access.instruction.0);
                }
                SelectedMemoryAccessRole::ReadReturnedView { .. }
                | SelectedMemoryAccessRole::ReadByteSpan { .. }
                | SelectedMemoryAccessRole::ReadByteSequence { .. }
                | SelectedMemoryAccessRole::ReadMeasuredSpan { .. }
                | SelectedMemoryAccessRole::ReadIndexedPrimitive { .. }
                | SelectedMemoryAccessRole::ReadElementView { .. }
                | SelectedMemoryAccessRole::ReadPlace
                | SelectedMemoryAccessRole::ReadBacking
                | SelectedMemoryAccessRole::ReadBackingSpan
                | SelectedMemoryAccessRole::ReadLocal { .. }
                | SelectedMemoryAccessRole::AddressLocal { .. }
                | SelectedMemoryAccessRole::AddressOutgoing { .. } => {}
            }
        }
    }

    let record_ptr_write =
        |inst_id: SelectedInstructionId, ptr: VirtualRegisterId, summary: &mut LoopWriteSummary| {
            summary.has_any_write = true;
            match loop_ptr_origins.get(&ptr).copied() {
                Some((LicmPtrRoot::Local(s), _)) => {
                    summary.written_locals.insert(s);
                }
                Some((
                    LicmPtrRoot::Incoming {
                        parameter_index,
                        abi_stack_byte_offset,
                    },
                    _,
                )) => {
                    summary
                        .written_incoming
                        .insert((parameter_index, abi_stack_byte_offset));
                }
                Some((LicmPtrRoot::StructuralParam { place, .. }, _)) => {
                    push_unique_place(&mut summary.written_places, place);
                    push_unique_place(&mut summary.written_descriptor_places, place);
                }
                Some((LicmPtrRoot::ReadOnlyStatic { .. }, _)) => {}
                Some((LicmPtrRoot::External(_), _)) | None => {
                    if !rostered_write_insts.contains(inst_id.0) {
                        summary.has_unknown_ptr_write = true;
                    }
                }
            }
        };

    for &b in ordered_loop_blocks {
        for inst in &function.blocks[b].instructions {
            if let Some((slot, true, ..)) = direct_frame_access(&inst.kind) {
                summary.has_any_write = true;
                match slot {
                    FrameStorageSlotId::Local(s) => {
                        summary.written_locals.insert(s);
                    }
                    FrameStorageSlotId::Incoming {
                        parameter_index,
                        abi_stack_byte_offset,
                    } => {
                        summary
                            .written_incoming
                            .insert((parameter_index, abi_stack_byte_offset));
                    }
                    FrameStorageSlotId::ActivationBase | FrameStorageSlotId::Outgoing(_) => {
                        summary.has_unknown_write = true;
                    }
                }
            } else if matches!(inst.kind, SelectedInstructionKind::CopyBytes) {
                summary.has_any_write = true;
                if let Some(dst) = inst.operands.get(1) {
                    record_ptr_write(inst.id, dst.virtual_register, &mut summary);
                } else {
                    summary.has_unknown_write = true;
                }
            } else if matches!(
                inst.kind,
                SelectedInstructionKind::ZeroBytes
                    | SelectedInstructionKind::PackedInterleave3U8x16RegsToMem
                    | SelectedInstructionKind::PackedInterleave4U8x16RegsToMem
                    | SelectedInstructionKind::PackedInterleave4U8x8RegsToMem
                    | SelectedInstructionKind::StorePacked { .. }
                    | SelectedInstructionKind::StoreEncodedScalar
            ) || pointer_access(&inst.kind).is_some_and(|(writes, ..)| writes)
            {
                summary.has_any_write = true;
                if let Some(dst) = inst.operands.first() {
                    record_ptr_write(inst.id, dst.virtual_register, &mut summary);
                } else {
                    summary.has_unknown_write = true;
                }
            } else if let Some(spec) = packed_op_spec(&inst.kind) {
                summary.has_any_write = true;
                if let Some(dst) = inst.operands.get(spec.in_count) {
                    record_ptr_write(inst.id, dst.virtual_register, &mut summary);
                } else {
                    summary.has_unknown_write = true;
                }
            } else if ignore_direct_internal_calls
                && inst.kind.call_target().is_some()
                && !matches!(
                    inst.kind,
                    SelectedInstructionKind::NormalizedForeignCall { .. }
                )
            {
                // Loop scalar promotion explicitly flushes and reloads promoted
                // fields around direct internal calls in the loop body.
                summary.has_any_write = true;
            } else {
                match unrostered_reach(inst) {
                    UnrosteredReach::Private => {}
                    UnrosteredReach::Store | UnrosteredReach::Unaccounted => {
                        summary.has_any_write = true;
                        summary.has_unknown_write = true;
                    }
                }
            }
        }
        let term = terminator_instruction(&function.blocks[b].terminator);
        let ignored_tail_call_exit = ignore_direct_internal_calls
            && matches!(
                function.blocks[b].terminator,
                SelectedTerminator::TailCall { .. }
            );
        if !ignored_tail_call_exit
            && (is_call_like_inst(&term.kind)
                || term.kind.is_call_or_barrier()
                || matches!(
                    term.kind.memory_effect(),
                    selected_instructions::MemoryEffect::CallOrBarrier
                        | selected_instructions::MemoryEffect::Write
                ))
        {
            summary.has_any_write = true;
            summary.has_unknown_write = true;
        }
        for succ in terminator_successors(&function.blocks[b].terminator) {
            for binding in &succ.structural_bindings {
                match binding.transport {
                    selected_instructions::SelectedStructuralTransport::Unused => {}
                    selected_instructions::SelectedStructuralTransport::WholeValue {
                        destination,
                        ..
                    }
                    | selected_instructions::SelectedStructuralTransport::ScalarReference {
                        destination,
                        ..
                    }
                    | selected_instructions::SelectedStructuralTransport::Address {
                        destination,
                        ..
                    } => {
                        summary.has_any_write = true;
                        summary.written_locals.insert(destination);
                        if let Some(place) = destination.structural_place() {
                            push_unique_place(&mut summary.written_places, place);
                            push_unique_place(&mut summary.written_descriptor_places, place);
                        }
                    }
                }
            }
            if succ
                .structural_case
                .as_ref()
                .is_some_and(|case| !case.cleanup_actions.is_empty())
            {
                summary.has_any_write = true;
                summary.has_unknown_write = true;
            }
        }
    }

    summary
}
