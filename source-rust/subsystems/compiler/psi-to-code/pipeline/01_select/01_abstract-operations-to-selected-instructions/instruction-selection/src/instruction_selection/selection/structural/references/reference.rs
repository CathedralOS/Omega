// Reference and view-window establishment (`EstablishReference`, `BorrowAt`, `ElementViewFixedArray`),
// descriptor slot writes/loads, and borrowed/opened-package call argument resolution.

use super::super::runtime_address::{cross_references, footprint, projection_origin, scale};
use super::super::{
    Builder, LegalizedScalarInstructionKind, SelectedMemoryAccessRole, invalid, memory,
    place_pointer, provenance_for, transport_at_byte_offset, transport_register,
};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::scalar_graph::EmissionRow;

pub(crate) fn establish(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    row: &EmissionRow<'_>,
    builder: &mut Builder<'_>,
) -> Result<(), SelectedInstructionError> {
    let address = crate::instruction_selection::selection::reference_input::establishment(
        source,
        Some(row.payload()),
        row.result,
        row.operation,
    )
    .ok_or(invalid())?;
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
    )]
    let result = match row.payload() {
        LegalizedScalarInstructionKind::EstablishReference { result, .. }
        | LegalizedScalarInstructionKind::UpgradeMutability { result, .. }
        | LegalizedScalarInstructionKind::EstablishAccessReference { result, .. } => result,
        _ => return Err(invalid()),
    };
    if builder
        .transport
        .pointers
        .iter()
        .any(|(place, _)| *place == result.place)
        || builder
            .transport
            .local_slots
            .iter()
            .any(|slot| slot.id.structural_place() == Some(result.place))
    {
        return Err(invalid());
    }
    if address.pointer_slots.len() <= 1
        && address.indices.is_empty()
        && address.storage.is_none()
        && !address.load_pointer
        && !address.load_codec
        && address.codec.is_none()
        && let Some(vec_spec) = builder.transport.vector_ssa.spec(result.place)
        && address.byte_offset.is_multiple_of(vec_spec.chunk_bytes)
        && builder.transport.forward_packed_vector_slice(
            address.place,
            address.byte_offset,
            vec_spec.total_bytes,
            result.place,
        )
    {
        builder
            .pending_provenance
            .extend_operations([row.operation]);
        builder
            .pending_provenance
            .extend_work(row.work.iter().cloned());
        return Ok(());
    }
    let (input, slots) = if address.pointer_slots.is_empty() {
        (
            place_pointer(builder, row, address.place, 0)?,
            address.pointer_slots.as_slice(),
        )
    } else {
        let (input, slots) = projection_origin(
            source,
            builder,
            row,
            address.place,
            address.byte_offset,
            &address.pointer_slots,
        )?;
        (input.ok_or_else(invalid)?, slots)
    };
    let (mut input, leaf_index) =
        cross_references(builder, row, address.place, input, &address.indices, slots)?;
    input = scale(
        builder,
        row,
        address.place,
        address.byte_offset,
        input,
        &address.indices[leaf_index..],
    )?;
    let row_provenance = provenance_for(builder, row);
    if address.byte_offset != 0 {
        let projected = transport_register(builder, result.place, address.byte_offset)?;
        builder.emit_address_offset(
            address.byte_offset,
            input,
            projected,
            row_provenance.clone(),
        )?;
        input = projected;
    }
    if let Some(storage) = address.storage {
        let (_, offset, _, scalar) = builder.resolve(storage.byte_offset).ok_or(invalid())?;
        if !matches!(scalar, semantic_vocabulary::ClosedScalarType::Integer(integer) if integer.sign() == semantic_vocabulary::IntegerSign::Unsigned && integer.bits() == 64)
        {
            return Err(invalid());
        }
        let projected = transport_register(builder, result.place, 0)?;
        builder.emit_byte_view_address(input, offset, projected, row_provenance.clone())?;
        input = projected;
    }
    let value = if address.load_pointer {
        let value = transport_register(builder, result.place, 0)?;
        memory(
            builder,
            row,
            address.place,
            address.byte_offset,
            8,
            SelectedMemoryAccessRole::ReadPlace,
        )?;
        builder.emit_load64(0, input, value, row_provenance.clone())?;
        value
    } else {
        input
    };
    let codec = if address.load_codec {
        let codec = transport_register(builder, result.place, 8)?;
        memory(
            builder,
            row,
            address.place,
            address.byte_offset.checked_add(8).ok_or(invalid())?,
            8,
            SelectedMemoryAccessRole::ReadPlace,
        )?;
        builder.emit_load64(8, input, codec, row_provenance.clone())?;
        Some(codec)
    } else if let Some(codec) = address.codec {
        let register = transport_register(builder, result.place, 8)?;
        builder.emit_materialize_i64(
            semantic_vocabulary::IntegerValue::Unsigned(u128::from(
                codec.encode().ok_or(invalid())?,
            )),
            register,
            row_provenance,
        )?;
        Some(register)
    } else {
        None
    };
    write_descriptor(builder, row, result, value, codec)
}

pub(crate) fn borrow_at(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    row: &EmissionRow<'_>,
    builder: &mut Builder<'_>,
) -> Result<(), SelectedInstructionError> {
    let (result, address, element_count, codec) =
        crate::instruction_selection::selection::reference_input::native_address(
            source,
            Some(row.payload()),
            row.result,
            row.operation,
        )
        .ok_or_else(invalid)?;
    let (_, value, _, address_type) = builder.resolve(address).ok_or_else(invalid)?;
    if let Some(count) = element_count {
        let (_, count_register, _, count_type) = builder.resolve(count).ok_or_else(invalid)?;
        let is_u64 = |scalar| {
            matches!(scalar, semantic_vocabulary::ClosedScalarType::Integer(integer)
            if !integer.is_address() && integer.bits() == 64
                && integer.sign() == semantic_vocabulary::IntegerSign::Unsigned)
        };
        if !is_u64(address_type) || !is_u64(count_type) {
            return Err(invalid());
        }
        return write_descriptor(builder, row, result, value, Some(count_register));
    }
    if !matches!(address_type, semantic_vocabulary::ClosedScalarType::Integer(integer) if integer.is_address() && integer.bits() == 64)
    {
        return Err(invalid());
    }
    let codec = codec
        .map(|codec| {
            let bits = codec.encode().ok_or_else(invalid)?;
            let register = transport_register(builder, result.place, 8)?;
            let mat_prov = provenance_for(builder, row);
            builder.emit_materialize_i64(
                semantic_vocabulary::IntegerValue::Unsigned(u128::from(bits)),
                register,
                mat_prov,
            )?;
            Ok(register)
        })
        .transpose()?;
    write_descriptor(builder, row, result, value, codec)
}

pub(in super::super) fn write_descriptor(
    builder: &mut Builder<'_>,
    row: &EmissionRow<'_>,
    result: &terminal_psi::StructuralOperationResult,
    value: super::super::VirtualRegisterId,
    second_word: Option<super::super::VirtualRegisterId>,
) -> Result<(), SelectedInstructionError> {
    let byte_size = if second_word.is_some() { 16 } else { 8 };
    let slot =
        builder
            .transport
            .push_structural_local_slot(row.operation, result.place, byte_size, 8);
    let home = super::super::local_storage::address(builder, row, slot, 0, byte_size, true)?;
    let row_provenance = provenance_for(builder, row);
    if let Some(second_word) = second_word {
        memory(
            builder,
            row,
            result.place,
            8,
            8,
            SelectedMemoryAccessRole::WritePlace,
        )?;
        builder.emit_store(8, 8, home, second_word, row_provenance.clone())?;
    }
    memory(
        builder,
        row,
        result.place,
        0,
        8,
        SelectedMemoryAccessRole::WritePlace,
    )?;
    builder.emit_store(0, 8, home, value, row_provenance)?;
    builder.transport.pointers.push((result.place, home));
    Ok(())
}

/// `view as @[T; N]`: the reference holds the address of the view's
/// first element. An established view offsets into its backing; an
/// incoming view's backing already starts at its first element.
pub(crate) fn establish_view_window(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    row: &EmissionRow<'_>,
    builder: &mut Builder<'_>,
) -> Result<(), SelectedInstructionError> {
    let LegalizedScalarInstructionKind::ElementViewFixedArray {
        result,
        source: view,
        indices,
        length,
        obligation,
        ..
    } = row.payload()
    else {
        return Err(invalid());
    };
    if row.result.is_some()
        || builder
            .transport
            .pointers
            .iter()
            .any(|(place, _)| *place == result.place)
        || builder
            .transport
            .local_slots
            .iter()
            .any(|slot| slot.id.structural_place() == Some(result.place))
    {
        return Err(invalid());
    }
    if view.path.is_empty()
        && indices.is_empty()
        && view.access == terminal_psi::StructuralAccess::SharedBorrow
        && builder.transport.vector_ssa.spec(result.place).is_some()
        && builder
            .transport
            .forward_packed_vectors(view.place, result.place)
    {
        builder
            .pending_provenance
            .extend_operations([row.operation]);
        builder.pending_provenance.extend_obligations([*obligation]);
        builder.pending_provenance.extend_values([*length]);
        builder
            .pending_provenance
            .extend_work(row.work.iter().cloned());
        return Ok(());
    }
    let parent = if !view.path.is_empty() {
        None
    } else if let Some(parent) = builder.transport.element_view(view.place) {
        Some((parent.backing_pointer, parent.byte_offset))
    } else {
        builder
            .transport
            .views
            .iter()
            .find(|parent| parent.place == view.place)
            .map(|parent| (parent.backing_pointer, parent.byte_offset))
    };
    let address = match parent {
        Some((backing, byte_offset)) => {
            let address = transport_register(builder, result.place, 0)?;
            let address_prov = provenance_for(builder, row);
            builder.emit_byte_view_address(backing, byte_offset, address, address_prov)?;
            address
        }
        None => super::super::descriptor_operands::backing(source, builder, row, view, indices)?,
    };
    let slot = builder
        .transport
        .push_structural_local_slot(row.operation, result.place, 8, 8);
    let home = super::super::local_storage::address(builder, row, slot, 0, 8, true)?;
    memory(
        builder,
        row,
        result.place,
        0,
        8,
        SelectedMemoryAccessRole::WritePlace,
    )?;
    let store_prov = provenance_for(builder, row);
    builder.emit_store(0, 8, home, address, store_prov)?;
    builder.transport.pointers.push((result.place, home));
    Ok(())
}

pub(crate) fn load(
    builder: &mut Builder<'_>,
    row: &impl crate::instruction_selection::selection::construction::scalar_graph::call_arguments::InvocationArgumentSource,
    place: semantic_vocabulary::PlaceId,
    home: selected_instructions::VirtualRegisterId,
) -> Result<selected_instructions::VirtualRegisterId, SelectedInstructionError> {
    let load_prov = provenance_for(builder, row);
    load_pointer_word(
        builder,
        place,
        home,
        0,
        crate::instruction_selection::selection::construction::scalar_graph::call_arguments::invocation_memory_origin(
            row,
        ),
        load_prov,
    )
}

pub(crate) fn load_pointer_word(
    builder: &mut Builder<'_>,
    place: semantic_vocabulary::PlaceId,
    home: selected_instructions::VirtualRegisterId,
    byte_offset: u32,
    origin: selected_instructions::SelectedMemoryAccessOrigin,
    provenance: selected_instructions::SelectedInstructionProvenance,
) -> Result<selected_instructions::VirtualRegisterId, SelectedInstructionError> {
    let (address, displacement) = super::super::displaced_memory_pointer(
        builder,
        place,
        home,
        byte_offset,
        8,
        provenance.clone(),
    )?;
    let pointer = transport_register(builder, place, byte_offset)?;
    super::super::memory_at_origin(
        builder,
        origin,
        place,
        byte_offset,
        8,
        SelectedMemoryAccessRole::ReadPlace,
    )?;
    builder.emit_load64(displacement, address, pointer, provenance)?;
    Ok(pointer)
}

pub(crate) fn load_scalar_referent(
    builder: &mut Builder<'_>,
    row: &impl crate::instruction_selection::selection::construction::scalar_graph::call_arguments::InvocationArgumentSource,
    place: semantic_vocabulary::PlaceId,
    descriptor: selected_instructions::VirtualRegisterId,
    reference: Option<
        &crate::instruction_selection::selection::reference_input::BorrowedReferenceAddress,
    >,
) -> Result<selected_instructions::VirtualRegisterId, SelectedInstructionError> {
    let (byte_offset, indices) = match reference {
        Some(reference) => {
            let slot = reference
                .pointer_slots
                .last()
                .filter(|slot| slot.scalar_descriptor)
                .ok_or_else(invalid)?;
            (
                slot.byte_offset,
                reference
                    .indices
                    .get(slot.indices.clone())
                    .ok_or_else(invalid)?,
            )
        }
        None => (0, &[][..]),
    };
    let pointer = transport_register(builder, place, byte_offset)?;
    footprint(
        builder,
        row,
        place,
        byte_offset,
        8,
        indices,
        super::super::runtime_address::Written::None,
    )?;
    let load_prov = provenance_for(builder, row);
    builder.emit_load64(0, descriptor, pointer, load_prov)?;
    Ok(pointer)
}

pub(crate) fn borrowed_argument(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    builder: &mut Builder<'_>,
    row: &impl crate::instruction_selection::selection::construction::scalar_graph::call_arguments::InvocationArgumentSource,
    place: semantic_vocabulary::PlaceId,
    address: &crate::instruction_selection::selection::reference_input::BorrowedReferenceAddress,
) -> Result<selected_instructions::VirtualRegisterId, SelectedInstructionError> {
    let (pointer, slots) = projection_origin(
        source,
        builder,
        row,
        place,
        address.referent_offset,
        address.pointer_slots,
    )?;
    let pointer = pointer.ok_or_else(invalid)?;
    let (slots, descriptor_slot) = match slots.split_last() {
        Some((last, preceding)) if last.scalar_descriptor || address.opened_package => {
            (preceding, Some(last))
        }
        Some(_) | None => (slots, None),
    };
    let (pointer, leaf_index) =
        cross_references(builder, row, place, pointer, address.indices, slots)?;
    let (pointer, offset) = if let Some(slot) = descriptor_slot {
        if address.referent_offset != 0 || slot.indices.end != address.indices.len() {
            return Err(invalid());
        }
        (
            scale(
                builder,
                row,
                place,
                slot.byte_offset,
                pointer,
                address.indices.get(slot.indices.clone()).ok_or(invalid())?,
            )?,
            slot.byte_offset,
        )
    } else {
        (
            scale(
                builder,
                row,
                place,
                address.referent_offset,
                pointer,
                address.indices.get(leaf_index..).ok_or(invalid())?,
            )?,
            address.referent_offset,
        )
    };
    let output = transport_register(builder, place, offset)?;
    let offset_prov = provenance_for(builder, row);
    transport_at_byte_offset(builder, pointer, output, offset, offset_prov)?;
    if address.opened_package {
        let slot = descriptor_slot.ok_or_else(invalid)?;
        return opened_argument(
            builder,
            row,
            place,
            output,
            offset,
            address
                .indices
                .get(slot.indices.clone())
                .ok_or_else(invalid)?,
        );
    }
    Ok(output)
}

fn opened_argument(
    builder: &mut Builder<'_>,
    row: &impl crate::instruction_selection::selection::construction::scalar_graph::call_arguments::InvocationArgumentSource,
    place: semantic_vocabulary::PlaceId,
    descriptor: selected_instructions::VirtualRegisterId,
    offset: u32,
    indices: &[legalized_operations::LegalizedRuntimeIndexOperand],
) -> Result<selected_instructions::VirtualRegisterId, SelectedInstructionError> {
    use super::super::fragmented_scalar::{binary, constant};
    use selected_instructions::SelectedInstructionKind as I;

    // The ordinary scalar callee receives the descriptor's address. A record
    // callee receives the backing address stored in its first word.
    let layout = runtime_abi::ScalarReferenceLayout::NATIVE;
    let row_provenance = provenance_for(builder, row);
    let mut word = |displacement: u32| {
        let byte_offset = offset.checked_add(displacement).ok_or_else(invalid)?;
        footprint(
            builder,
            row,
            place,
            byte_offset,
            8,
            indices,
            super::super::runtime_address::Written::None,
        )?;
        let value = transport_register(builder, place, byte_offset)?;
        builder.emit_load64(displacement, descriptor, value, row_provenance.clone())?;
        Ok::<_, SelectedInstructionError>(value)
    };
    let backing = word(layout.address_byte_offset)?;
    let codec = word(layout.codec_byte_offset)?;
    let zero = constant(builder, row, place, 0)?;
    let direct = transport_register(builder, place, 0)?;
    builder.emit(
        I::CompareI64Zero,
        builder.constraints.compare_i64_zero,
        &[codec],
        row_provenance.clone(),
    )?;
    builder.emit(
        I::MaterializeBooleanEqual,
        builder.constraints.materialize_boolean,
        &[direct],
        row_provenance,
    )?;
    // Branchless select: `direct` is 1 when `codec == 0` (record callee needing `backing`) and 0
    // otherwise (scalar callee needing `descriptor`), so `0 - direct` yields `!0` or `0`.
    let direct_mask = binary(builder, row, place, I::WrappingSubtractI64, zero, direct)?;
    let changed = binary(builder, row, place, I::BitwiseXorI64, descriptor, backing)?;
    let changed = binary(builder, row, place, I::BitwiseAndI64, changed, direct_mask)?;
    binary(builder, row, place, I::BitwiseXorI64, descriptor, changed)
}
