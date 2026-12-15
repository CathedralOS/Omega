use super::PlanningSource;
use super::{Error, source};
use calling_conventions::ValueShape;
use machine_code::StructuralSourceLocation;
use selected_instructions::{
    FrameStorageSlotId, LocalStorageSlotId, SelectedFunction, SelectedInstructionKind,
    SelectedMemoryAccessRole, VirtualRegisterOrigin,
};
use semantic_vocabulary::{BlockId, OperationId, PlaceId};
use target_vocabulary::TargetStructuralArgument;
use terminal_psi::{ByteSequenceCarrier, StructuralAccess, StructuralTypeShape};

pub(super) fn location(
    source: &PlanningSource<'_>,
    selected: &SelectedFunction,
    argument: &TargetStructuralArgument,
    producer: OperationId,
) -> Result<StructuralSourceLocation, Error> {
    let invalid = || Error::Mismatch("established view differs from current descriptor custody");
    let abstracted = source::function_facts(source, selected.machine)?;
    let types = &selected
        .structural
        .as_ref()
        .ok_or_else(invalid)?
        .structural_types;
    let mut producers = abstracted
        .descriptors
        .iter()
        .filter(|row| row.operation == producer)
        .map(|row| &row.descriptor);
    match producers.next() {
        Some(target_vocabulary::publication::DescriptorProducer::ByteSubslice(result))
            if result.place == argument.place
                && result.structural_type == argument.root_structural_type
                && matches!(
                    result.multiplicity,
                    terminal_psi::nonlinear_multiplicity_pair_pattern!()
                )
                && result.qualifications.is_empty()
                && result.projected_qualifications.is_empty()
                && result.claims.is_empty() => {}
        Some(target_vocabulary::publication::DescriptorProducer::ElementView(result))
            if result.place == argument.place
                && result.structural_type == argument.root_structural_type
                && matches!(
                    result.multiplicity,
                    terminal_psi::nonlinear_multiplicity_pair_pattern!()
                )
                && result.qualifications.is_empty()
                && terminal_semantics::view_descriptor_projected_qualifications(
                    types.iter(),
                    result.structural_type,
                    &result.projected_qualifications,
                )
                && result.claims.is_empty() => {}
        Some(target_vocabulary::publication::DescriptorProducer::ByteLiteral {
            place,
            structural_type,
        }) if *place == argument.place && *structural_type == argument.root_structural_type => {}
        _ => return Err(invalid()),
    };
    if producers.next().is_some() {
        return Err(invalid());
    }
    local_location(
        source,
        selected,
        argument,
        LocalStorageSlotId::Structural {
            operation: producer,
            place: argument.place,
        },
        selected_instructions::SelectedMemoryAccessOrigin::Operation(producer),
    )
}

pub(super) fn block_location(
    source: &PlanningSource<'_>,
    selected: &SelectedFunction,
    argument: &TargetStructuralArgument,
    block: BlockId,
    place: PlaceId,
) -> Result<StructuralSourceLocation, Error> {
    let invalid = || Error::Mismatch("block view differs from current descriptor custody");
    let parameter = selected
        .structural_block_parameter(block, place)
        .ok_or_else(invalid)?;
    let signature = selected.structural.as_ref().ok_or_else(invalid)?;
    let access = terminal_semantics::descriptor_parameter_access(
        parameter,
        signature.structural_types.iter(),
    )
    .ok_or_else(invalid)?;
    let owned_transfer = argument.access == StructuralAccess::Owned
        && parameter.access == StructuralAccess::Owned
        && terminal_semantics::descriptor_value_transfer_matches(
            signature.structural_types.iter(),
            parameter.structural_type,
            argument.structural_type,
            parameter.multiplicity,
        );
    if place != argument.place
        || parameter.structural_type != argument.root_structural_type
        || !(owned_transfer
            || matches!(
                (access, argument.access),
                (
                    StructuralAccess::SharedBorrow,
                    StructuralAccess::SharedBorrow
                ) | (
                    StructuralAccess::MutableBorrow,
                    terminal_psi::reading_borrow_pair_pattern!()
                )
            ))
        || !(parameter.qualifications.is_empty() || access == StructuralAccess::SharedBorrow)
    {
        return Err(invalid());
    }
    // A block parameter may share the slot of the parameter every incoming
    // edge passes to it; its block entry addresses the slot it lives in.
    let origin = selected_instructions::SelectedMemoryAccessOrigin::Block(block);
    let mut homes = selected
        .memory_accesses
        .iter()
        .filter_map(|access| match access.role {
            SelectedMemoryAccessRole::AddressLocal {
                slot: slot @ LocalStorageSlotId::StructuralBlockParameter { .. },
            } if access.origin == origin && access.place == place => Some(slot),
            _ => None,
        });
    let slot = homes.next().ok_or_else(invalid)?;
    if homes.next().is_some() {
        return Err(invalid());
    }
    local_location(source, selected, argument, slot, origin)
}

fn local_location(
    source: &PlanningSource<'_>,
    selected: &SelectedFunction,
    argument: &TargetStructuralArgument,
    slot: LocalStorageSlotId,
    origin: selected_instructions::SelectedMemoryAccessOrigin,
) -> Result<StructuralSourceLocation, Error> {
    let invalid = || Error::Mismatch("local view differs from current descriptor custody");
    let declarations = &selected
        .structural
        .as_ref()
        .ok_or_else(invalid)?
        .structural_types;
    let declaration =
        terminal_psi::find_structural_type(declarations, argument.root_structural_type)
            .ok_or_else(invalid)?;
    let byte_size = match declaration.shape {
        StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView { .. })
        | StructuralTypeShape::ElementView { .. } => 16,
        StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BoundedView { .. }) => 8,
        _ => return Err(invalid()),
    };
    let element_loan = !argument.path.is_empty();
    if element_loan {
        if argument.access == StructuralAccess::Owned
            || !argument.path.iter().all(|segment| {
                matches!(
                    segment,
                    terminal_psi::StructuralPathSegment::Field(_)
                        | terminal_psi::StructuralPathSegment::FixedIndex(_)
                        | terminal_psi::StructuralPathSegment::RuntimeIndex { .. }
                )
            })
            || argument.shape.alignment == 0
            || argument.fixed_array_length.is_some()
            || argument.element_stride.is_some()
        {
            return Err(invalid());
        }
    } else if !matches!(
        argument.access,
        terminal_psi::reading_borrow_pair_pattern!()
    ) || !matches!(
        terminal_semantics::borrowed_referent_presentation(
            declarations.iter(),
            argument.root_structural_type,
            argument.structural_type,
        ),
        Some(terminal_semantics::BorrowedReferentPresentation::Unchanged)
    ) || argument.shape != ValueShape::borrowed_reference(byte_size, 8)
        || argument.source_byte_offset != 0
        || argument.fixed_array_length.is_some()
        || argument.element_stride.is_some()
    {
        return Err(invalid());
    }
    let mut selected_slots = selected
        .local_storage_slots
        .iter()
        .filter(|candidate| candidate.id == slot);
    let selected_slot = selected_slots.next().ok_or_else(invalid)?;
    if selected_slots.next().is_some()
        || selected_slot.byte_size != byte_size
        || selected_slot.alignment != 8
    {
        return Err(invalid());
    }
    let frame = source::frame(source, selected.machine)?.ok_or_else(invalid)?;
    let mut slots = frame
        .local_storage_slots
        .iter()
        .filter(|candidate| candidate.id == slot);
    let local = slots.next().ok_or_else(invalid)?;
    if frame.red_zone_resident_bytes != 0
        || slots.next().is_some()
        || local.size_bytes != byte_size
        || local.alignment_bytes != 8
        || local.frame_offset_bytes % 8 != 0
        || local
            .frame_offset_bytes
            .checked_add(u64::from(byte_size))
            .is_none_or(|end| end > frame.frame_size_bytes)
    {
        return Err(invalid());
    }
    let mut accesses = selected.memory_accesses.iter().filter(|access| {
        access.origin == origin
            && access.place == argument.place
            && access.role == (SelectedMemoryAccessRole::AddressLocal { slot })
            && access.byte_offset == 0
    });
    let access = accesses.next().ok_or_else(invalid)?;
    if accesses.next().is_some() || access.byte_offset != 0 || access.byte_count != byte_size {
        return Err(invalid());
    }
    let mut instructions = selected.blocks.iter().flat_map(|block| {
        block
            .instructions
            .iter()
            .filter(|instruction| instruction.id == access.instruction)
            .map(move |instruction| (block, instruction))
    });
    let (owner_block, instruction) = instructions.next().ok_or_else(invalid)?;
    if instructions.next().is_some()
        || instruction.kind
            != (SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot),
                byte_offset: 0,
            })
        || match origin {
            selected_instructions::SelectedMemoryAccessOrigin::Operation(producer) => {
                instruction.provenance.operations.last() != Some(&producer)
            }
            selected_instructions::SelectedMemoryAccessOrigin::Block(owner) => {
                instruction.provenance != Default::default()
                    || !matches!(
                        owner_block.origin,
                        selected_instructions::SelectedBlockOrigin::Source(source)
                            | selected_instructions::SelectedBlockOrigin::Operation {
                                source,
                                ..
                            }
                            if source == owner
                    )
            }
            selected_instructions::SelectedMemoryAccessOrigin::Edge(_) => true,
        }
        || instruction.operands.len() != 1
    {
        return Err(invalid());
    }
    let pointer = instruction.operands[0].virtual_register;
    let mut registers = selected
        .virtual_registers
        .iter()
        .filter(|register| register.id == pointer);
    let register = registers.next().ok_or_else(invalid)?;
    if registers.next().is_some()
        || register.origin
            != (VirtualRegisterOrigin::AbiTransport {
                instruction: instruction.id,
                place: argument.place,
                byte_offset: 0,
            })
    {
        return Err(invalid());
    }
    Ok(StructuralSourceLocation::Stack {
        byte_offset: u32::try_from(local.frame_offset_bytes).map_err(|_| Error::Overflow)?,
    })
}
