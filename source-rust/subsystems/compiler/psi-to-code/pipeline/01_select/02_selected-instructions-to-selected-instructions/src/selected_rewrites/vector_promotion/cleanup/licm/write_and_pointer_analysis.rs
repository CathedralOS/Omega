// Pointer origin classification and loop write summaries for LICM.
// Mirrors Omega `cleanup/licm/write_and_pointer_analysis.omg`.

use super::*;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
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
    /// Canonical content identity for published `ByteLiteral`/`InlinedByteLiteral`
    /// references whose exact octets match across distinct source occurrences.
    ReadOnlyStaticContent {
        content_id: u32,
    },
    External(VirtualRegisterId),
}

#[derive(Default)]
pub(in crate::selected_rewrites::vector_promotion) struct PtrOriginInfo {
    pub(in crate::selected_rewrites::vector_promotion) origins: VregStampMap<(LicmPtrRoot, u32)>,
    /// Retained byte alignment for single-def `ImageAddress` literal registers when
    /// canonicalized by content bytes (`0` when keyed by exact `(owner, operation, place)`).
    pub(in crate::selected_rewrites::vector_promotion) literal_alignments: StampMap<u8>,
    pub(in crate::selected_rewrites::vector_promotion) escaped_locals: SmallSet<LocalStorageSlotId>,
    pub(in crate::selected_rewrites::vector_promotion) escaped_incoming: SmallSet<(u32, u32)>,
    pub(in crate::selected_rewrites::vector_promotion) escaped_owned_params: FlatSet<PlaceId>,
    pub(in crate::selected_rewrites::vector_promotion) escaped_mutable_params: FlatSet<PlaceId>,
    /// Canonical function-level pointer register for each `StructuralParam` place
    /// (either its entry `StructuralParameter` vreg or its `Incoming` `Load64` vreg),
    /// paired with `Some(def_block_idx)` if defined by an instruction or `None` if entry-live.
    pub(in crate::selected_rewrites::vector_promotion) param_root_vreg:
        FlatMap<PlaceId, (VirtualRegisterId, Option<usize>)>,
}

impl PtrOriginInfo {
    pub(in crate::selected_rewrites::vector_promotion) fn clear(&mut self) {
        self.origins.clear();
        self.literal_alignments.clear();
        self.escaped_locals.clear();
        self.escaped_incoming.clear();
        self.escaped_owned_params.clear();
        self.escaped_mutable_params.clear();
        self.param_root_vreg.clear();
    }
}

#[derive(Default)]
pub(in crate::selected_rewrites::vector_promotion) struct PtrOriginScratch {
    param_access_by_place: FlatMap<PlaceId, StructuralAccess>,
    stack_by_value_places: FlatSet<PlaceId>,
    abi_transport_zero_place: StampMap<PlaceId>,
    incoming_addr_vregs: StampSet,
    prop_edges: ScratchArena<(VirtualRegisterId, VirtualRegisterId, u32)>,
    worklist: ScratchArena<VirtualRegisterId>,
}

pub(super) fn push_unique_place(places: &mut Vec<PlaceId>, place: PlaceId) {
    if !places.contains(&place) {
        places.push(place);
    }
}

#[cfg(test)]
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
    pointer_origins: &mut PtrOriginInfo,
    scratch: &mut PtrOriginScratch,
) {
    build_pointer_origins_with_publication_into(
        function,
        None,
        is_multi_def,
        pointer_origins,
        scratch,
    );
}

pub(in crate::selected_rewrites::vector_promotion) fn build_pointer_origins_with_publication_into(
    function: &SelectedFunction,
    publication: Option<&target_vocabulary::NativePublicationFacts>,
    is_multi_def: impl Fn(VirtualRegisterId) -> bool,
    out: &mut PtrOriginInfo,
    scratch: &mut PtrOriginScratch,
) {
    out.clear();
    scratch.param_access_by_place.clear();
    scratch.stack_by_value_places.clear();
    scratch.abi_transport_zero_place.clear();
    scratch.incoming_addr_vregs.clear();
    let parameter_access_by_place = &mut scratch.param_access_by_place;
    let stack_by_value_places = &mut scratch.stack_by_value_places;
    if let Some(structural) = &function.structural {
        for parameter in structural.parameters.iter() {
            if !parameter_access_by_place.contains_key(&parameter.semantic.place) {
                parameter_access_by_place
                    .insert(parameter.semantic.place, parameter.semantic.access);
            }
            if matches!(
                parameter.target.placement.locations.first(),
                Some(ValueLocation::Stack { .. })
            ) {
                stack_by_value_places.insert(parameter.semantic.place);
            }
        }
    }
    for (_, parameters) in &function.structural_block_parameters {
        for parameter in parameters.iter() {
            if !parameter_access_by_place.contains_key(&parameter.place) {
                parameter_access_by_place.insert(parameter.place, parameter.access);
            }
        }
    }

    let origins = &mut out.origins;
    let parameter_root_vreg = &mut out.param_root_vreg;
    let abi_transport_zero_place = &mut scratch.abi_transport_zero_place;
    let escaped_locals = &mut out.escaped_locals;
    let escaped_incoming = &mut out.escaped_incoming;
    let escaped_owned_params = &mut out.escaped_owned_params;
    let escaped_mutable_params = &mut out.escaped_mutable_params;
    let mark_escaped = |root: LicmPtrRoot,
                        is_edge_use: bool,
                        escaped_locals: &mut SmallSet<LocalStorageSlotId>,
                        escaped_incoming: &mut SmallSet<(u32, u32)>,
                        escaped_owned_params: &mut FlatSet<PlaceId>,
                        escaped_mutable_params: &mut FlatSet<PlaceId>| {
        match root {
            LicmPtrRoot::Local(slot) => {
                escaped_locals.insert(slot);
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
                escaped_owned_params.insert(place);
            }
            LicmPtrRoot::StructuralParam {
                place,
                access: StructuralAccess::MutableBorrow,
            } if !is_edge_use => {
                escaped_mutable_params.insert(place);
            }
            LicmPtrRoot::StructuralParam { .. }
            | LicmPtrRoot::ReadOnlyStatic { .. }
            | LicmPtrRoot::ReadOnlyStaticContent { .. }
            | LicmPtrRoot::External(_) => {}
        }
    };
    for register in &function.virtual_registers {
        match register.origin {
            VirtualRegisterOrigin::StructuralParameter { place, .. } => {
                if let Some(&access) = parameter_access_by_place.get(&place) {
                    if is_multi_def(register.id) {
                        mark_escaped(
                            LicmPtrRoot::StructuralParam { place, access },
                            false,
                            escaped_locals,
                            escaped_incoming,
                            escaped_owned_params,
                            escaped_mutable_params,
                        );
                    } else {
                        origins.insert(
                            register.id,
                            (LicmPtrRoot::StructuralParam { place, access }, 0),
                        );
                        if !parameter_root_vreg.contains_key(&place) {
                            parameter_root_vreg.insert(place, (register.id, None));
                        }
                    }
                }
            }
            VirtualRegisterOrigin::EntryParameter { .. } => {
                if !is_multi_def(register.id) {
                    origins.insert(register.id, (LicmPtrRoot::External(register.id), 0));
                }
            }
            VirtualRegisterOrigin::AbiTransport {
                place,
                byte_offset: 0,
                ..
            } => {
                abi_transport_zero_place.insert(register.id.0, place);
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

    let literal_alignments = &mut out.literal_alignments;
    let mut literal_interner = cleanup::LiteralContentInterner::default();
    let incoming_addr_vregs = &mut scratch.incoming_addr_vregs;
    let mut any_incoming_address = false;
    let prop_edges = scratch.prop_edges.reset();
    for block in &function.blocks {
        for inst in &block.instructions {
            // Single pass collects pointer roots and CopyI64/AddressOffset propagation edges.
            match inst.kind {
                SelectedInstructionKind::ImageAddress { reference }
                    if reference.is_byte_literal() && !inst.operands.is_empty() =>
                {
                    let reference = function.payloads.image(reference).expect("selected image");
                    let destination = inst.operands[0].virtual_register;
                    if !is_multi_def(destination) {
                        if let Some(facts) = publication
                            && let Some(published_literal) =
                                cleanup::published_byte_literal(facts, function.machine, reference)
                        {
                            let content_id =
                                literal_interner.intern(published_literal.bytes.as_ref());
                            origins.insert(
                                destination,
                                (LicmPtrRoot::ReadOnlyStaticContent { content_id }, 0),
                            );
                            literal_alignments.insert(destination.0, published_literal.alignment);
                        } else {
                            let (owner, operation, place) = match reference {
                                SelectedImageAddressReference::ByteLiteral { operation, place } => {
                                    (None, operation, place)
                                }
                                SelectedImageAddressReference::InlinedByteLiteral {
                                    owner,
                                    operation,
                                    place,
                                } => (Some(owner), operation, place),
                                SelectedImageAddressReference::PrivateFunction { .. }
                                | SelectedImageAddressReference::NativeCodeLayout { .. }
                                | SelectedImageAddressReference::RetainedEntryStorageStart
                                | SelectedImageAddressReference::MachineDescriptor { .. } => {
                                    unreachable!("matched only byte-literal references above")
                                }
                            };
                            origins.insert(
                                destination,
                                (
                                    LicmPtrRoot::ReadOnlyStatic {
                                        owner,
                                        operation,
                                        place,
                                    },
                                    0,
                                ),
                            );
                            literal_alignments.insert(destination.0, 0);
                        }
                    }
                }
                SelectedInstructionKind::FrameAddress { slot, byte_offset } => {
                    let root = match slot.expand() {
                        FrameStorageSlotId::Local(slot) => Some(LicmPtrRoot::Local(slot)),
                        FrameStorageSlotId::Incoming {
                            parameter_index,
                            abi_stack_byte_offset,
                        } => {
                            if let Some(dst_op) = inst.operands.first()
                                && let Some(&place) =
                                    abi_transport_zero_place.get(dst_op.virtual_register.0)
                                && stack_by_value_places.contains(&place)
                                && let Some(&access) = parameter_access_by_place.get(&place)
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
                    let destination = dst_op.virtual_register;
                    if is_multi_def(destination) {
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
                    if matches!(slot.expand(), FrameStorageSlotId::Incoming { .. })
                        && byte_offset == 0
                    {
                        incoming_addr_vregs.insert(destination.0);
                        any_incoming_address = true;
                    }
                    origins.insert(destination, (root, byte_offset));
                }
                SelectedInstructionKind::CopyI64 if inst.operands.len() == 2 => {
                    let destination = inst.operands[1].virtual_register;
                    if !is_multi_def(destination) {
                        prop_edges.push((inst.operands[0].virtual_register, destination, 0));
                    }
                }
                SelectedInstructionKind::AddressOffset { byte_offset }
                    if inst.operands.len() == 2 =>
                {
                    let destination = inst.operands[1].virtual_register;
                    if !is_multi_def(destination) {
                        prop_edges.push((
                            inst.operands[0].virtual_register,
                            destination,
                            byte_offset,
                        ));
                    }
                }
                SelectedInstructionKind::Load8Frame { .. }
                | SelectedInstructionKind::Load16Frame { .. }
                | SelectedInstructionKind::Load32Frame { .. }
                | SelectedInstructionKind::Load64Frame { .. }
                | SelectedInstructionKind::Store8Frame { .. }
                | SelectedInstructionKind::Store16Frame { .. }
                | SelectedInstructionKind::Store32Frame { .. }
                | SelectedInstructionKind::LoadFloat64Frame { .. }
                | SelectedInstructionKind::StoreFloat64Frame { .. }
                | SelectedInstructionKind::MaterializeI64 { .. }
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

    if any_incoming_address {
        for (b_idx, block) in function.blocks.iter().enumerate() {
            for inst in &block.instructions {
                if let SelectedInstructionKind::Load64 { byte_offset: 0 } = inst.kind
                    && inst.operands.len() == 2
                    && incoming_addr_vregs.contains(inst.operands[0].virtual_register.0)
                {
                    let destination = inst.operands[1].virtual_register;
                    if let Some(&place) = abi_transport_zero_place.get(destination.0)
                        && !stack_by_value_places.contains(&place)
                        && let Some(&access) = parameter_access_by_place.get(&place)
                    {
                        let root = LicmPtrRoot::StructuralParam { place, access };
                        if is_multi_def(destination) {
                            mark_escaped(
                                root,
                                false,
                                escaped_locals,
                                escaped_incoming,
                                escaped_owned_params,
                                escaped_mutable_params,
                            );
                        } else {
                            origins.insert(destination, (root, 0));
                            if !parameter_root_vreg.contains_key(&place) {
                                parameter_root_vreg.insert(place, (destination, Some(b_idx)));
                            }
                        }
                    }
                }
            }
        }
    }

    if !prop_edges.is_empty() && origins.len() > 0 {
        // Record initial seeds before sorting edges by source register for O(E log E) BFS.
        let worklist = scratch.worklist.reset();
        prop_edges.sort_unstable_by_key(|edge| edge.0.0);
        for &(source, _, _) in prop_edges.iter() {
            if origins.get(&source).is_some() && worklist.last().copied() != Some(source) {
                worklist.push(source);
            }
        }
        let mut head = 0usize;
        while head < worklist.len() {
            let source = worklist[head];
            head += 1;
            let Some(&(root, origin_offset)) = origins.get(&source) else {
                continue;
            };
            let start = prop_edges.partition_point(|edge| edge.0.0 < source.0);
            for &(edge_src, destination, byte_offset) in &prop_edges[start..] {
                if edge_src != source {
                    break;
                }
                let propagated = if byte_offset == 0 {
                    Some((root, origin_offset))
                } else {
                    origin_offset
                        .checked_add(byte_offset)
                        .map(|sum| (root, sum))
                };
                if let Some(orig) = propagated
                    && origins.get(&destination).is_none()
                {
                    origins.insert(destination, orig);
                    worklist.push(destination);
                }
            }
        }
    }

    for block in &function.blocks {
        for inst in &block.instructions {
            for (operand_index, operand) in inst.operands.iter().enumerate() {
                if matches!(operand.access, RegisterOperandAccess::Def) {
                    continue;
                }
                let Some(&(root, _)) = origins.get(&operand.virtual_register) else {
                    continue;
                };
                // A CopyI64 / AddressOffset is only non-escaping if its destination
                // stayed tracked in `origins` (not multi-def and no offset overflow).
                let safe_copy_or_offset = matches!(
                    inst.kind,
                    SelectedInstructionKind::CopyI64
                        | SelectedInstructionKind::AddressOffset { .. }
                ) && inst.operands.get(1).is_some_and(|def_operand| {
                    origins.get(&def_operand.virtual_register).is_some()
                });
                let safe_use = (operand_index == 0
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
                    || (operand_index == 1
                        && matches!(inst.kind, SelectedInstructionKind::CopyBytes))
                    || packed_op_spec(&inst.kind)
                        .is_some_and(|spec| operand_index <= spec.in_count);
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
        for operand in &term.operands {
            if let Some(&(root, _)) = origins.get(&operand.virtual_register) {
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
    pub(super) written_places: FlatSet<PlaceId>,
    pub(super) written_descriptor_places: FlatSet<PlaceId>,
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
    loop_ptr_origins: LoopPtrOrigins<'_>,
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
    loop_ptr_origins: LoopPtrOrigins<'_>,
    scratch: &mut LoopWriteScratch,
    ignore_direct_internal_calls: bool,
) -> LoopWriteSummary {
    let mut summary = LoopWriteSummary {
        has_any_write: false,
        has_unknown_write: false,
        has_unknown_ptr_write: false,
        written_locals: SmallSet::new(),
        written_incoming: SmallSet::new(),
        written_places: FlatSet::new(),
        written_descriptor_places: FlatSet::new(),
    };
    let has_mem_accesses = !function.memory_accesses.is_empty();
    scratch.clear();
    let loop_inst_ids = &mut scratch.loop_inst_ids;
    let rostered_write_insts = &mut scratch.rostered_write_insts;
    if has_mem_accesses {
        for &block_idx in ordered_loop_blocks {
            for instruction in &function.blocks[block_idx].instructions {
                loop_inst_ids.insert(instruction.id.0);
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
                    summary.written_places.insert(access.place);
                    summary.written_descriptor_places.insert(access.place);
                    rostered_write_insts.insert(access.instruction.0);
                }
                SelectedMemoryAccessRole::WritePlace => {
                    summary.has_any_write = true;
                    summary.written_places.insert(access.place);
                    summary.written_descriptor_places.insert(access.place);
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
                    summary.written_places.insert(access.place);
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

    let record_ptr_write = |inst_id: SelectedInstructionId,
                            pointer_register: VirtualRegisterId,
                            summary: &mut LoopWriteSummary| {
        summary.has_any_write = true;
        match loop_ptr_origins.get(&pointer_register).copied() {
            Some((LicmPtrRoot::Local(slot), _)) => {
                summary.written_locals.insert(slot);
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
                summary.written_places.insert(place);
                summary.written_descriptor_places.insert(place);
            }
            Some((
                LicmPtrRoot::ReadOnlyStatic { .. } | LicmPtrRoot::ReadOnlyStaticContent { .. },
                _,
            )) => {}
            Some((LicmPtrRoot::External(_), _)) | None => {
                if !rostered_write_insts.contains(inst_id.0) {
                    summary.has_unknown_ptr_write = true;
                }
            }
        }
    };

    for &block_idx in ordered_loop_blocks {
        for instruction in &function.blocks[block_idx].instructions {
            if let Some((slot, true, ..)) = direct_frame_access(&instruction.kind) {
                summary.has_any_write = true;
                match slot {
                    FrameStorageSlotId::Local(slot) => {
                        summary.written_locals.insert(slot);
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
            } else if matches!(instruction.kind, SelectedInstructionKind::CopyBytes) {
                summary.has_any_write = true;
                if let Some(destination) = instruction.operands.get(1) {
                    record_ptr_write(instruction.id, destination.virtual_register, &mut summary);
                } else {
                    summary.has_unknown_write = true;
                }
            } else if matches!(
                instruction.kind,
                SelectedInstructionKind::ZeroBytes
                    | SelectedInstructionKind::PackedInterleave3U8x16RegsToMem
                    | SelectedInstructionKind::PackedInterleave4U8x16RegsToMem
                    | SelectedInstructionKind::PackedInterleave4U8x8RegsToMem
                    | SelectedInstructionKind::StorePacked { .. }
                    | SelectedInstructionKind::StoreEncodedScalar
            ) || pointer_access(&instruction.kind).is_some_and(|(writes, ..)| writes)
            {
                summary.has_any_write = true;
                if let Some(destination) = instruction.operands.first() {
                    record_ptr_write(instruction.id, destination.virtual_register, &mut summary);
                } else {
                    summary.has_unknown_write = true;
                }
            } else if let Some(spec) = packed_op_spec(&instruction.kind) {
                summary.has_any_write = true;
                if let Some(destination) = instruction.operands.get(spec.in_count) {
                    record_ptr_write(instruction.id, destination.virtual_register, &mut summary);
                } else {
                    summary.has_unknown_write = true;
                }
            } else if ignore_direct_internal_calls
                && instruction.kind.call_target().is_some()
                && !matches!(
                    instruction.kind,
                    SelectedInstructionKind::NormalizedForeignCall { .. }
                )
            {
                // Loop scalar promotion explicitly flushes and reloads promoted
                // fields around direct internal calls in the loop body.
                summary.has_any_write = true;
            } else {
                match unrostered_reach(instruction) {
                    UnrosteredReach::Private => {}
                    UnrosteredReach::Store | UnrosteredReach::Unaccounted => {
                        summary.has_any_write = true;
                        summary.has_unknown_write = true;
                    }
                }
            }
        }
        let term = terminator_instruction(&function.blocks[block_idx].terminator);
        let ignored_tail_call_exit = ignore_direct_internal_calls
            && matches!(
                function.blocks[block_idx].terminator,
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
        for succ in terminator_successors(&function.blocks[block_idx].terminator) {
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
                            summary.written_places.insert(place);
                            summary.written_descriptor_places.insert(place);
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
