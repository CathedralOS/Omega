// Runtime address projection, `PreparedPointerChase` indirection traversal, runtime index scaling,
// scalar reference descriptor loads, and indexed memory-footprint recording.

use super::super::{
    Builder, IntegerSign, SelectedInstructionKind, SelectedInstructionProvenance,
    SelectedMemoryAccessRole, VirtualRegisterId, add_scaled_stride_lazy,
    admits_memory_displacement, memory_at_origin, transport_register,
};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::construction::scalar_graph::structural::invalid;
use crate::instruction_selection::selection::established_view_input::{
    element_view_type, view_type,
};
use crate::instruction_selection::structural_inputs::structural_reference_input::PointerSlot;
use legalized_operations::LegalizedRuntimeIndexOperand;
use semantic_vocabulary::{PlaceId, ValueId};

pub(crate) fn projection_base(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    builder: &mut Builder<'_>,
    row: &impl crate::instruction_selection::selection::construction::scalar_graph::call_arguments::InvocationArgumentSource,
    place: PlaceId,
    byte_offset: u32,
) -> Result<Option<VirtualRegisterId>, SelectedInstructionError> {
    let byte_view = view_type(source, place).is_some();
    projection_base_classified(source, builder, row, place, byte_offset, byte_view, None)
}

fn projection_base_classified(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    builder: &mut Builder<'_>,
    row: &impl crate::instruction_selection::selection::construction::scalar_graph::call_arguments::InvocationArgumentSource,
    place: PlaceId,
    byte_offset: u32,
    byte_view: bool,
    known_element_view: Option<bool>,
) -> Result<Option<VirtualRegisterId>, SelectedInstructionError> {
    let view_offset = if byte_view {
        builder.transport.view(place).map(|view| view.byte_offset)
    } else {
        builder
            .transport
            .element_view(place)
            .map(|view| view.byte_offset)
    };
    if !byte_view
        && view_offset.is_none()
        && !known_element_view.unwrap_or_else(|| element_view_type(source, place).is_some())
    {
        return Ok(builder
            .transport
            .pointers
            .iter()
            .find(|(stored, _)| *stored == place)
            .map(|(_, pointer)| *pointer));
    }
    let backing = if byte_view {
        super::super::byte_views::backing_pointer(source, builder, row, place)?
    } else {
        super::super::element_views::element_backing_pointer(builder, row, place)?
    };
    let Some(view_offset) = view_offset else {
        return Ok(Some(backing));
    };
    let base = transport_register(builder, place, byte_offset)?;
    let row_provenance = builder.invocation_provenance(row.invocation_site());
    builder.emit_byte_view_address(backing, view_offset, base, row_provenance)?;
    Ok(Some(base))
}

pub(crate) trait PreparedPointerChase {
    fn byte_offset(&self) -> u32;
    fn index_range(&self) -> Option<std::ops::Range<usize>>;
    fn scalar_descriptor(&self) -> bool;
}

impl PreparedPointerChase for PointerSlot {
    fn byte_offset(&self) -> u32 {
        self.byte_offset
    }

    fn index_range(&self) -> Option<std::ops::Range<usize>> {
        Some(self.indices.clone())
    }

    fn scalar_descriptor(&self) -> bool {
        self.scalar_descriptor
    }
}

impl PreparedPointerChase for target_vocabulary::TargetCasePointerSlot {
    fn byte_offset(&self) -> u32 {
        self.byte_offset
    }

    fn index_range(&self) -> Option<std::ops::Range<usize>> {
        Some(usize::try_from(self.index_start).ok()?..usize::try_from(self.index_end).ok()?)
    }

    fn scalar_descriptor(&self) -> bool {
        self.scalar_descriptor
    }
}

pub(crate) fn projection_origin<'slots, Slot: PreparedPointerChase>(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    builder: &mut Builder<'_>,
    row: &impl crate::instruction_selection::selection::construction::scalar_graph::call_arguments::InvocationArgumentSource,
    place: PlaceId,
    byte_offset: u32,
    mut slots: &'slots [Slot],
) -> Result<(Option<VirtualRegisterId>, &'slots [Slot]), SelectedInstructionError> {
    let byte_view = view_type(source, place).is_some();
    let element_view = !byte_view && element_view_type(source, place).is_some();
    let root_view = byte_view || element_view;
    // When the root place is a tracked byte/element view, `projection_base_classified` already
    // dereferences its backing pointer, so we consume the leading zero-offset root pointer slot.
    let pointer = if root_view {
        if let Some(first) = slots.first() {
            if first.byte_offset() != 0
                || first.index_range() != Some(0..0)
                || first.scalar_descriptor()
            {
                return Err(invalid());
            }
            slots = &slots[1..];
        }
        projection_base_classified(
            source,
            builder,
            row,
            place,
            byte_offset,
            byte_view,
            Some(element_view),
        )?
    } else if !slots.is_empty() {
        Some(super::super::place_pointer(builder, row, place, 0)?)
    } else {
        projection_base_classified(source, builder, row, place, byte_offset, false, Some(false))?
    };
    Ok((pointer, slots))
}

pub(crate) fn scale(
    builder: &mut Builder<'_>,
    row: &impl crate::instruction_selection::selection::construction::scalar_graph::call_arguments::InvocationArgumentSource,
    place: PlaceId,
    byte_offset: u32,
    address: VirtualRegisterId,
    indices: &[LegalizedRuntimeIndexOperand],
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    if indices.is_empty() {
        return Ok(address);
    }
    let scale_prov = super::super::provenance_for(builder, row);
    scale_at_site(builder, scale_prov, place, byte_offset, address, indices)
}

pub(crate) fn index_register(
    builder: &mut Builder<'_>,
    place: PlaceId,
    byte_offset: u32,
    index: &LegalizedRuntimeIndexOperand,
    provenance: &SelectedInstructionProvenance,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let (_, index_register, _, index_type) = builder
        .resolve(index.operand.value)
        .ok_or_else(|| invalid())?;
    // The index value's closed type is the plan's; the operand row must agree with it.
    let semantic_vocabulary::ClosedScalarType::Integer(integer) = index_type else {
        return Err(invalid());
    };
    if integer.bits() > 64 || index_type.as_checking() != index.operand.scalar_type {
        return Err(invalid());
    }
    Ok(match integer.bits() {
        64 => index_register,
        bits => {
            let kind = match (integer.sign(), bits) {
                (IntegerSign::Unsigned, 8) => SelectedInstructionKind::ZeroExtendU8,
                (IntegerSign::Unsigned, 16) => SelectedInstructionKind::ZeroExtendU16,
                (IntegerSign::Unsigned, 32) => SelectedInstructionKind::ZeroExtendU32,
                (IntegerSign::Signed, 8) => SelectedInstructionKind::SignExtendI8,
                (IntegerSign::Signed, 16) => SelectedInstructionKind::SignExtendI16,
                (IntegerSign::Signed, 32) => SelectedInstructionKind::SignExtendI32,
                _ => return Err(invalid()),
            };
            let extended = transport_register(builder, place, byte_offset)?;
            builder.emit(
                kind,
                builder.constraints.copy_i64,
                &[index_register, extended],
                SelectedInstructionProvenance::from_data(
                    selected_instructions::SelectedInstructionProvenanceData {
                        values: vec![index.operand.value],
                        ..provenance.as_data().clone()
                    },
                ),
            )?;
            extended
        }
    })
}

pub(crate) fn scale_at_site(
    builder: &mut Builder<'_>,
    provenance: SelectedInstructionProvenance,
    place: PlaceId,
    byte_offset: u32,
    mut address: VirtualRegisterId,
    indices: &[LegalizedRuntimeIndexOperand],
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    if indices.is_empty() {
        return Ok(address);
    }
    let pure = provenance.as_data().work.is_empty();
    for index in indices {
        let index_register = index_register(builder, place, byte_offset, index, &provenance)?;
        address = add_scaled_stride_lazy(
            builder,
            place,
            byte_offset,
            address,
            index_register,
            u64::from(index.stride),
            pure,
            || provenance.clone(),
            || {
                SelectedInstructionProvenance::from_data(
                    selected_instructions::SelectedInstructionProvenanceData {
                        values: vec![index.operand.value],
                        ..provenance.as_data().clone()
                    },
                )
            },
            || {
                SelectedInstructionProvenance::from_data(
                    selected_instructions::SelectedInstructionProvenanceData {
                        values: vec![index.operand.value],
                        obligations: vec![index.obligation],
                        ..provenance.as_data().clone()
                    },
                )
            },
        )?;
    }
    Ok(address)
}

pub(crate) enum Written {
    None,            // Read-only access; records `ReadPlace` or `ReadIndexedPrimitive`.
    Scalar(ValueId), // Indexed primitive store carrying the stored scalar's `ValueId`.
    Structural, // Non-scalar structural store; records `WritePlace` or `WriteIndexedStructural`.
}

pub(crate) fn footprint(
    builder: &mut Builder<'_>,
    row: &impl crate::instruction_selection::selection::construction::scalar_graph::call_arguments::InvocationArgumentSource,
    place: PlaceId,
    byte_offset: u32,
    byte_count: u32,
    indices: &[LegalizedRuntimeIndexOperand],
    written: Written,
) -> Result<(), SelectedInstructionError> {
    footprint_at_origin(
        builder,
        crate::instruction_selection::selection::construction::scalar_graph::call_arguments::invocation_memory_origin(
            row,
        ),
        place,
        byte_offset,
        byte_count,
        indices,
        written,
    )
}

pub(crate) fn footprint_at_origin(
    builder: &mut Builder<'_>,
    origin: selected_instructions::SelectedMemoryAccessOrigin,
    place: PlaceId,
    byte_offset: u32,
    byte_count: u32,
    indices: &[LegalizedRuntimeIndexOperand],
    written: Written,
) -> Result<(), SelectedInstructionError> {
    if indices.is_empty() {
        let role = if matches!(written, Written::None) {
            SelectedMemoryAccessRole::ReadPlace
        } else {
            SelectedMemoryAccessRole::WritePlace
        };
        return memory_at_origin(builder, origin, place, byte_offset, byte_count, role);
    }
    for index in indices {
        let role = match written {
            Written::Scalar(value) => SelectedMemoryAccessRole::WriteIndexedPrimitive {
                index: index.operand.value,
                value,
                stride: index.stride,
                extent: index.extent,
                obligation: index.obligation,
                accepted_fact: index.accepted_fact,
            },
            Written::Structural => SelectedMemoryAccessRole::WriteIndexedStructural {
                index: index.operand.value,
                stride: index.stride,
                extent: index.extent,
                obligation: index.obligation,
                accepted_fact: index.accepted_fact,
            },
            Written::None => SelectedMemoryAccessRole::ReadIndexedPrimitive {
                index: index.operand.value,
                stride: index.stride,
                extent: index.extent,
                obligation: index.obligation,
                accepted_fact: index.accepted_fact,
            },
        };
        memory_at_origin(builder, origin, place, byte_offset, byte_count, role)?;
    }
    Ok(())
}

pub(crate) fn cross_references<Slot: PreparedPointerChase>(
    builder: &mut Builder<'_>,
    row: &impl crate::instruction_selection::selection::construction::scalar_graph::call_arguments::InvocationArgumentSource,
    place: PlaceId,
    pointer: VirtualRegisterId,
    indices: &[LegalizedRuntimeIndexOperand],
    pointer_slots: &[Slot],
) -> Result<(VirtualRegisterId, usize), SelectedInstructionError> {
    if pointer_slots.is_empty() {
        return Ok((pointer, 0));
    }
    let cross_prov = super::super::provenance_for(builder, row);
    cross_references_at_site(
        builder,
        cross_prov,
        crate::instruction_selection::selection::construction::scalar_graph::call_arguments::invocation_memory_origin(
            row,
        ),
        place,
        pointer,
        indices,
        pointer_slots,
    )
}

pub(crate) fn cross_references_at_site<Slot: PreparedPointerChase>(
    builder: &mut Builder<'_>,
    provenance: SelectedInstructionProvenance,
    origin: selected_instructions::SelectedMemoryAccessOrigin,
    place: PlaceId,
    mut pointer: VirtualRegisterId,
    indices: &[LegalizedRuntimeIndexOperand],
    pointer_slots: &[Slot],
) -> Result<(VirtualRegisterId, usize), SelectedInstructionError> {
    let mut leaf_index = 0;
    for slot in pointer_slots {
        if slot.scalar_descriptor() {
            return Err(invalid());
        }
        let range = slot.index_range().ok_or(invalid())?;
        let slot_indices = indices.get(range.clone()).ok_or(invalid())?;
        let address = if slot_indices.is_empty() {
            pointer
        } else {
            scale_at_site(
                builder,
                provenance.clone(),
                place,
                slot.byte_offset(),
                pointer,
                slot_indices,
            )?
        };
        let (address, displacement) = if admits_memory_displacement(builder, slot.byte_offset(), 8)
        {
            (address, slot.byte_offset())
        } else {
            super::super::displaced_memory_pointer(
                builder,
                place,
                address,
                slot.byte_offset(),
                8,
                provenance.clone(),
            )?
        };
        footprint_at_origin(
            builder,
            origin,
            place,
            slot.byte_offset(),
            8,
            slot_indices,
            Written::None,
        )?;
        let loaded = super::super::transport_register(builder, place, slot.byte_offset())?;
        builder.emit_load64(displacement, address, loaded, provenance.clone())?;
        pointer = loaded;
        leaf_index = range.end;
    }
    Ok((pointer, leaf_index))
}

pub(crate) fn scalar_reference(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    builder: &mut Builder<'_>,
    row: &impl crate::instruction_selection::selection::construction::scalar_graph::call_arguments::InvocationArgumentSource,
    place: PlaceId,
    pointer: VirtualRegisterId,
    indices: &[LegalizedRuntimeIndexOperand],
    slots: &[PointerSlot],
) -> Result<Option<(VirtualRegisterId, VirtualRegisterId)>, SelectedInstructionError> {
    let (home, byte_offset, traversals) =
        if let Some(slot) = slots.last().filter(|slot| slot.scalar_descriptor) {
            let (pointer, _) = cross_references(
                builder,
                row,
                place,
                pointer,
                indices,
                &slots[..slots.len() - 1],
            )?;
            let traversals = indices.get(slot.indices.clone()).ok_or(invalid())?;
            let home = scale(builder, row, place, slot.byte_offset, pointer, traversals)?;
            (home, slot.byte_offset, traversals)
        } else if crate::instruction_selection::selection::reference_input::borrowed_scalar_source(
            source, place,
        )
        .is_some()
        {
            (pointer, 0, &[][..])
        } else {
            return Ok(None);
        };
    let (home, displacement) =
        super::super::memory_pointer(builder, row, place, home, byte_offset, 16)?;
    let address = transport_register(builder, place, byte_offset)?;
    footprint(
        builder,
        row,
        place,
        byte_offset,
        8,
        traversals,
        Written::None,
    )?;
    let row_provenance = builder.invocation_provenance(row.invocation_site());
    builder.emit_load64(displacement, home, address, row_provenance.clone())?;
    let codec_offset = byte_offset.checked_add(8).ok_or(invalid())?;
    let codec = transport_register(builder, place, codec_offset)?;
    footprint(
        builder,
        row,
        place,
        codec_offset,
        8,
        traversals,
        Written::None,
    )?;
    builder.emit_load64(
        displacement.checked_add(8).ok_or(invalid())?,
        home,
        codec,
        row_provenance,
    )?;
    Ok(Some((address, codec)))
}

/// Loads only the backing address word (offset 0) of a borrowed scalar
/// descriptor when the codec word (offset 8) is statically known.
pub(crate) fn scalar_reference_address(
    builder: &mut Builder<'_>,
    row: &impl crate::instruction_selection::selection::construction::scalar_graph::call_arguments::InvocationArgumentSource,
    place: PlaceId,
    pointer: VirtualRegisterId,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let (home, displacement) = super::super::memory_pointer(builder, row, place, pointer, 0, 8)?;
    let address = transport_register(builder, place, 0)?;
    footprint(builder, row, place, 0, 8, &[], Written::None)?;
    let row_provenance = builder.invocation_provenance(row.invocation_site());
    builder.emit_load64(displacement, home, address, row_provenance)?;
    Ok(address)
}
