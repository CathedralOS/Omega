// Validates borrowed structural block-parameter joins and projects incoming
// branch arguments into `SelectedStructuralTransport` address or scalar-reference bindings.

use crate::instruction_selection::selection::place_declaration::{
    arrivals, declares_block_parameter,
};
use crate::instruction_selection::structural_inputs::structural_reference_input::{
    PointerSlot, borrowed_projection_geometry_at, descriptor_source_geometry_at,
    projected_scalar_codec_at, scalar_storage_type,
};
use structural_storage_queries::address_joins::is_address_join_in;

use calling_conventions::ValueShape;

use selected_instructions::{
    LocalStorageSlotId, SelectedAddressBase, SelectedLocalStorageSlot, SelectedStructuralTransport,
    VirtualRegisterId,
};
use semantic_vocabulary::{BlockId, PlaceId, StructuralTypeId};
use terminal_psi::{StructuralAccess, StructuralParameterDeclaration};

pub(crate) fn join<'input>(
    source: &'input crate::instruction_selection::native_geometry::NativeFunction<'input>,
    place: PlaceId,
) -> Option<(BlockId, &'input StructuralParameterDeclaration)> {
    let signature = source.structural.as_ref()?;
    let mut matching = arrivals(source, place);
    let (block, parameter) = matching.next()?;
    (matching.next().is_none()
        && block != source.entry_block
        && is_address_join_in(parameter, source.geometry())
        && declares_block_parameter(signature, place, block, parameter.position))
    .then_some((block, parameter))
}

pub(crate) fn carrier_shape(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    parameter: &StructuralParameterDeclaration,
) -> ValueShape {
    let scalar = source
        .structural
        .as_ref()
        .and_then(|_| scalar_storage_type(parameter.structural_type, source.geometry()));
    // Scalar address joins carry a 16-byte `(address, codec)` descriptor;
    // non-scalar address joins carry a single 8-byte pointer.
    ValueShape::integer(if scalar.is_some() { 16 } else { 8 }, 8)
}

pub(crate) fn projection(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    target: BlockId,
    parameter: &StructuralParameterDeclaration,
    argument: &terminal_psi::StructuralArgument,
    indices: &[legalized_operations::LegalizedRuntimeIndexOperand],
    pointers: &[(PlaceId, VirtualRegisterId)],
    local_slots: &[SelectedLocalStorageSlot],
    element_views: &[crate::instruction_selection::selection::element_view_homes::ElementViewHomes],
    byte_views: &[crate::instruction_selection::selection::byte_view_homes::ByteViewHomes],
) -> Option<crate::instruction_selection::selection::aggregate_result_input::BlockParameterProjection>
{
    let _signature = source.structural.as_ref()?;
    if argument.access != parameter.access
        || !structural_storage_queries::address_joins::is_address_projection(&argument.path)
        || join(source, parameter.place)?.0 != target
    {
        return None;
    }
    let owner_loan = structural_storage_queries::owner_loans::is_bounded_owner_loan_in(
        parameter,
        source.geometry(),
    );
    let owner_home = || {
        let (_, result) = crate::instruction_selection::selection::aggregate_result_input::home(
            source,
            argument.place,
        )?;
        (argument.path.is_empty()
            && owner_loan
            && result.structural_type == parameter.structural_type
            && result.claims.is_empty()
            && result.multiplicity != terminal_psi::StructuralMultiplicity::Linear
            && result.projected_qualifications.is_empty())
        .then_some(result.structural_type)
    };
    let root =
        root_type(source, argument.place, argument.access, &argument.path).or_else(owner_home)?;
    let supplied = crate::instruction_selection::selection::reference_input::source_access(
        source,
        argument.place,
    )?;
    if supplied.structural_type != root
        || !terminal_semantics::reference_source_projection_accessible(
            source.declarations(),
            root,
            supplied.multiplicity,
            supplied.access,
            &argument.path,
            argument.access,
        )
    {
        return None;
    }
    if structural_storage_queries::address_joins::borrowed_referent_type(
        source.declarations(),
        root,
        &argument.path,
        argument.access,
        Some(parameter.structural_type),
    ) != Some(parameter.structural_type)
    {
        return None;
    }
    let formal = crate::instruction_selection::selection::arrival_parameter_input::parameter(
        source,
        argument.place,
    );
    let mut geometry = if owner_loan {
        descriptor_source_geometry_at(root, formal, &argument.path, source.geometry())
    } else {
        // Keep the same borrowed carrier as a call when inlining turns its
        // argument into a block edge. Several numeric policies can share a layout.
        borrowed_projection_geometry_at(
            root,
            formal,
            &argument.path,
            argument.access,
            Some(parameter.structural_type),
            source.geometry(),
        )
    }?;
    if !crate::instruction_selection::structural_inputs::runtime_indices_match(
        indices,
        &geometry.elements,
    ) {
        return None;
    }
    let referent = geometry.selected;
    let retained_scalar_descriptor = geometry
        .pointer_slots
        .last()
        .is_some_and(|slot| slot.scalar_descriptor);
    let byte_offset = if retained_scalar_descriptor {
        if argument.path.last() != Some(&terminal_psi::StructuralPathSegment::Referent) {
            return None;
        }
        geometry.pointer_slots.pop()?.byte_offset
    } else {
        geometry.byte_offset
    };
    let lent = crate::instruction_selection::structural_inputs::shape(referent, source.geometry())?;
    if referent != parameter.structural_type {
        return None;
    }
    let scalar = scalar_storage_type(referent, source.geometry());
    let descriptor = retained_scalar_descriptor
        || argument.path.is_empty()
            && crate::instruction_selection::selection::reference_input::borrowed_scalar_source(
                source,
                argument.place,
            )
            .is_some();
    let codec = scalar
        .and_then(|_| projected_scalar_codec_at(root, formal, &argument.path, source.geometry()));
    let storage_offset = geometry
        .pointer_slots
        .first()
        .map_or(byte_offset, |slot| slot.byte_offset);
    let storage_bytes = if !geometry.pointer_slots.is_empty() {
        8
    } else if descriptor {
        16
    } else if let Some(codec) = codec {
        u32::from(codec.byte_size())
    } else {
        lent.byte_size
    };
    let (base, base_byte_offset) = projection_base(
        argument.place,
        storage_offset,
        storage_bytes,
        &mut geometry.pointer_slots,
        pointers,
        local_slots,
        element_views,
        byte_views,
    )?;
    if scalar.is_some() {
        let source = if descriptor {
            selected_instructions::SelectedScalarReferenceSource::Descriptor
        } else {
            selected_instructions::SelectedScalarReferenceSource::Canonical {
                codec: codec?.encode()?,
            }
        };
        return Some(
            crate::instruction_selection::selection::aggregate_result_input::BlockParameterProjection {
                transport: SelectedStructuralTransport::ScalarReference {
                    base,
                    byte_offset,
                    source,
                    destination: LocalStorageSlotId::StructuralBlockParameter {
                        block: target,
                        place: parameter.place,
                    },
                },
                pointer_slots: geometry.pointer_slots,
                indices: indices.to_vec(),
                base_byte_offset,
            },
        );
    }
    Some(
        crate::instruction_selection::selection::aggregate_result_input::BlockParameterProjection {
            transport: SelectedStructuralTransport::Address {
                base,
                byte_offset,
                byte_count: lent.byte_size,
                destination: LocalStorageSlotId::StructuralBlockParameter {
                    block: target,
                    place: parameter.place,
                },
            },
            pointer_slots: geometry.pointer_slots,
            indices: indices.to_vec(),
            base_byte_offset,
        },
    )
}

pub(crate) fn projection_base(
    place: PlaceId,
    byte_offset: u32,
    byte_count: u32,
    pointer_slots: &mut Vec<PointerSlot>,
    pointers: &[(PlaceId, VirtualRegisterId)],
    local_slots: &[SelectedLocalStorageSlot],
    element_views: &[crate::instruction_selection::selection::element_view_homes::ElementViewHomes],
    byte_views: &[crate::instruction_selection::selection::byte_view_homes::ByteViewHomes],
) -> Option<(SelectedAddressBase, Option<VirtualRegisterId>)> {
    let view = element_views
        .iter()
        .find(|view| view.place == place)
        .map(|view| (view.backing_pointer, view.byte_offset))
        .or_else(|| {
            byte_views
                .iter()
                .find(|view| view.place == place)
                .map(|view| (view.backing_pointer, view.byte_offset))
        });
    // When a view place is already held in registers and the leading pointer
    // slot is an unindexed offset-0 dereference, consume that slot directly
    // instead of looking up a stack home.
    if !pointer_slots.is_empty()
        && let Some((pointer, offset)) = view
    {
        let first = pointer_slots.first()?;
        if first.byte_offset != 0 || first.indices != (0..0) || first.scalar_descriptor {
            return None;
        }
        pointer_slots.remove(0);
        return Some((SelectedAddressBase::Register(pointer), Some(offset)));
    }
    storage_base(place, byte_offset, byte_count, pointers, local_slots).map(|base| (base, None))
}

pub(crate) fn storage_base(
    place: PlaceId,
    byte_offset: u32,
    byte_count: u32,
    pointers: &[(PlaceId, VirtualRegisterId)],
    local_slots: &[SelectedLocalStorageSlot],
) -> Option<SelectedAddressBase> {
    if let Some((_, pointer)) = pointers.iter().find(|(candidate, _)| *candidate == place) {
        return Some(SelectedAddressBase::Register(*pointer));
    }
    let mut homes = local_slots.iter().filter(|slot| {
        slot.id.structural_place() == Some(place)
            && !matches!(slot.id, LocalStorageSlotId::StructuralBlockParameter { .. })
    });
    let home = homes.next()?;
    if homes.next().is_some()
        || byte_offset
            .checked_add(byte_count)
            .is_none_or(|end| end > home.byte_size)
    {
        return None;
    }
    Some(SelectedAddressBase::Local(home.id))
}

pub(crate) fn root_type(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    place: PlaceId,
    access: StructuralAccess,
    path: &[terminal_psi::StructuralPathSegment],
) -> Option<StructuralTypeId> {
    if matches!(access, terminal_psi::exclusive_borrow_pair_pattern!()) {
        let permits = |parameter: &StructuralParameterDeclaration| {
            structural_storage_queries::address_joins::loan_access_permitted(
                source
                    .structural
                    .as_ref()
                    .into_iter()
                    .flat_map(|signature| signature.structural_types.iter()),
                parameter.structural_type,
                path,
                parameter.access,
                access,
            )
        };
        if let Some((_, result)) =
            crate::instruction_selection::selection::aggregate_result_input::home(source, place)
        {
            return (matches!(
                result.multiplicity,
                terminal_psi::StructuralMultiplicity::Affine
                    | terminal_psi::StructuralMultiplicity::Unrestricted
            ))
            .then_some(result.structural_type);
        }
        if let Some((_, parameter)) = join(source, place) {
            return permits(parameter).then_some(parameter.structural_type);
        }
        if let Some((_, parameter)) =
            crate::instruction_selection::selection::aggregate_result_input::block_home(
                source, place,
            )
        {
            return permits(parameter).then_some(parameter.structural_type);
        }
        let parameter =
            crate::instruction_selection::selection::arrival_parameter_input::parameter(
                source, place,
            )?;
        let signature = source.structural.as_ref()?;
        let declared = signature.structural_place(place)?;
        let is_input = matches!(
            declared.kind,
            semantic_vocabulary::StructuralPlaceKind::Parameter { .. }
        );
        return ((is_input
            || structural_storage_queries::address_joins::is_descriptor_join_in(
                parameter,
                source.geometry(),
            ))
            && permits(parameter))
        .then_some(parameter.structural_type);
    }
    // View descriptors have their own stored value, independently of their
    // backing. Reuse the declared descriptor classifier for byte and element
    // views; actual transport still needs their established physical home.
    if let Some(identity) =
        crate::instruction_selection::selection::established_view_input::view_type(source, place)
            .or_else(|| {
                crate::instruction_selection::selection::established_view_input::element_view_type(
                    source, place,
                )
            })
    {
        return Some(identity);
    }
    if let Some((_, result)) =
        crate::instruction_selection::selection::aggregate_result_input::home(source, place)
    {
        return Some(result.structural_type);
    }
    if let Some((_, result, _, _)) =
        crate::instruction_selection::selection::primitive_local_input::local(source, place)
    {
        return Some(result.structural_type);
    }
    if let Some((_, parameter)) =
        crate::instruction_selection::selection::aggregate_result_input::block_home(source, place)
    {
        return Some(parameter.structural_type);
    }
    if let Some((_, parameter)) = join(source, place) {
        return (parameter.access != StructuralAccess::WriteOnlyBorrow)
            .then_some(parameter.structural_type);
    }
    let signature = source.structural.as_ref()?;
    signature
        .parameters
        .iter()
        .find(|parameter| parameter.semantic.place == place)
        .filter(|parameter| parameter.semantic.access != StructuralAccess::WriteOnlyBorrow)
        .map(|parameter| parameter.semantic.structural_type)
}

pub(crate) fn loan_declaration<'input>(
    source: &'input crate::instruction_selection::native_geometry::NativeFunction<'input>,
    place: PlaceId,
    access: StructuralAccess,
) -> Option<&'input StructuralParameterDeclaration> {
    source
        .structural
        .as_ref()?
        .parameters
        .iter()
        .map(|parameter| &parameter.semantic)
        .find(|parameter| parameter.place == place)
        .or_else(|| {
            (matches!(access, terminal_psi::exclusive_borrow_pair_pattern!()))
                .then(|| join(source, place))
                .flatten()
                .map(|(_, declared)| declared)
        })
}
