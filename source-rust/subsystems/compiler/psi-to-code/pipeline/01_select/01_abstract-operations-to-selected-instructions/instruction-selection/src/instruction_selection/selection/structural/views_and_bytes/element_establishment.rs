// Establishes element-view and borrowed byte-view descriptors from whole collections, representation-scaled views, or byte subranges.

use crate::instruction_selection::selection::scalar_graph::EmissionRow;
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::construction::scalar_graph::structural::invalid;
use crate::instruction_selection::selection::construction::scalar_graph::structural::local_storage::{address, store};
use crate::instruction_selection::selection::construction::scalar_graph::structural::obligation_provenance;
use crate::instruction_selection::selection::construction::scalar_graph::structural::provenance;
use crate::instruction_selection::selection::construction::scalar_graph::structural::runtime_address::{
    cross_references, footprint, projection_origin, scale,
};
use crate::instruction_selection::selection::construction::scalar_graph::structural::scale_by_stride_lazy;
use crate::instruction_selection::selection::construction::scalar_graph::structural::transport_register;
use crate::instruction_selection::selection::construction::scalar_graph::structural::{
    Builder, LegalizedScalarInstructionKind,
    SelectedInstructionKind, VirtualRegisterId,
};
use crate::instruction_selection::selection::primitive_local_input::read_parameter;
use crate::instruction_selection::structural_inputs::structural_reference_input::collection_view_region_geometry_with_claims;
use selected_instructions::{LocalStorageSlotId, SelectedLocalStorageSlot};
use semantic_vocabulary::{IntegerValue, StructuralPlaceKind};
use terminal_psi::{StructuralAccess, StructuralTypeShape};

pub(crate) fn establish(
    function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    builder: &mut Builder<'_>,
    row: &EmissionRow<'_>,
) -> Result<(), SelectedInstructionError> {
    let LegalizedScalarInstructionKind::EstablishElementView {
        result,
        destination,
        source,
        element,
        region,
        accepted_fact,
        indices,
    } = row.payload()
    else {
        return Err(invalid());
    };
    if row.result.is_some()
        || result.place != *destination
        || !matches!(
            result.multiplicity,
            terminal_psi::StructuralMultiplicity::Unrestricted
                | terminal_psi::StructuralMultiplicity::Affine
        )
        || !result.qualifications.is_empty()
        || result.projected_qualifications.iter().any(|row| {
            !matches!(
                row.path.first(),
                Some(terminal_psi::StructuralPathSegment::AllElements)
            )
        })
        || !result.claims.is_empty()
        || !matches!(source.access, terminal_psi::reading_borrow_pair_pattern!())
        || builder
            .transport
            .pointers
            .iter()
            .any(|(place, _)| *place == *destination)
    {
        return Err(invalid());
    }
    let Some(signature) = function.structural.as_ref() else {
        return Err(invalid());
    };
    let Some(place) = signature.structural_place(*destination) else {
        return Err(invalid());
    };
    if !matches!(
        place.kind,
        StructuralPlaceKind::OperationResult {
            producer,
            structural_type,
        } if producer == row.operation && structural_type == result.structural_type
    ) {
        return Err(invalid());
    }
    let Some(declaration) = signature.structural_type(result.structural_type) else {
        return Err(invalid());
    };
    match &declaration.shape {
        StructuralTypeShape::ElementView {
            element: view_element,
            ..
        } if *view_element == *element => {}
        StructuralTypeShape::ByteSequence(_)
            if declaration.shape.is_borrowed_byte_carrier()
                && signature
                    .structural_type(*element)
                    .is_some_and(|element_declaration| {
                        matches!(
                            element_declaration.shape,
                            StructuralTypeShape::PrimitiveScalar(
                                semantic_vocabulary::ScalarType::Integer(integer)
                            ) if Ok(integer)
                                == semantic_vocabulary::IntegerType::new(
                                    semantic_vocabulary::IntegerSign::Unsigned,
                                    8,
                                )
                        )
                    }) => {}
        StructuralTypeShape::Opaque
        | StructuralTypeShape::BorrowingOpaque { .. }
        | StructuralTypeShape::Reference { .. }
        | StructuralTypeShape::PrimitiveScalar(_)
        | StructuralTypeShape::ByteSequence(_)
        | StructuralTypeShape::ElementView { .. }
        | StructuralTypeShape::Record { .. }
        | StructuralTypeShape::FixedArray { .. }
        | StructuralTypeShape::Sum { .. }
        | StructuralTypeShape::Mixed { .. }
        | StructuralTypeShape::TargetSum { .. }
        | StructuralTypeShape::AtomicCell(_)
        | StructuralTypeShape::TypeParameter => return Err(invalid()),
    }
    let parameter = signature
        .parameters
        .iter()
        .find(|parameter| parameter.semantic.place == source.place)
        .map(|parameter| &parameter.semantic)
        .or_else(|| {
            crate::instruction_selection::selection::address_join_input::join(
                function,
                source.place,
            )
            .map(|(_, parameter)| parameter)
        });
    let home = crate::instruction_selection::selection::aggregate_result_input::home(
        function,
        source.place,
    );
    let local_root = home.map(|(_, home)| local_home_root(home));
    let block_home = crate::instruction_selection::selection::aggregate_result_input::block_home(
        function,
        source.place,
    );
    let descriptor_root = read_parameter(function, source.place).filter(|parameter| {
        terminal_semantics::view_descriptor_parameter(parameter, function.declarations())
            || function
                .blocks
                .iter()
                .any(|block| block.structural_parameters.contains(parameter))
                && structural_storage_queries::address_joins::is_descriptor_join_in(
                    parameter,
                    &signature.structural_types,
                )
    });
    // A literal publishes a descriptor pointing to static bytes.
    // Validate its producer and type before using the completed pointer and length.
    let literal = if source.path.is_empty()
        && source.access == StructuralAccess::SharedBorrow
        && let Some(StructuralPlaceKind::ByteSequenceLiteral {
            structural_type, ..
        }) = signature
            .structural_place(source.place)
            .map(|place| &place.kind)
        && crate::instruction_selection::selection::reference_input::root_type(
            function,
            source.place,
        ) == Some(*structural_type)
    {
        Some(terminal_psi::StructuralParameterDeclaration {
            place: source.place,
            position: 0,
            structural_type: *structural_type,
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            access: StructuralAccess::SharedBorrow,
            qualifications: terminal_psi::ThinList::new(),
            projected_qualifications: terminal_psi::ThinList::new(),
            additional_input_qualifications: terminal_psi::ThinList::new(),
        })
    } else {
        None
    };
    let view_root = signature
        .structural_place(source.place)
        .and_then(|place| match place.kind {
            StructuralPlaceKind::OperationResult {
                producer,
                structural_type,
            } if signature
                .structural_type(structural_type)
                .is_some_and(|decl| {
                    matches!(decl.shape, StructuralTypeShape::ElementView { .. })
                        || decl.shape.is_borrowed_byte_carrier()
                }) =>
            {
                function.blocks.iter().find_map(|block| {
                    block.instructions.iter().find_map(|instruction| {
                        (instruction.operation == producer)
                            .then(|| instruction.structural_result())
                            .flatten()
                            .filter(|result_info| {
                                result_info.place == source.place
                                    && result_info.structural_type == structural_type
                            })
                            .map(local_home_root)
                    })
                })
            }
            StructuralPlaceKind::Parameter { .. }
            | StructuralPlaceKind::BlockParameter { .. }
            | StructuralPlaceKind::Result
            | StructuralPlaceKind::OperationResult { .. }
            | StructuralPlaceKind::ByteSequenceLiteral { .. }
            | StructuralPlaceKind::ProviderAttachment { .. }
            | StructuralPlaceKind::TrivialAffineLocal { .. } => None,
        });
    let Some(root) = parameter
        .or(local_root.as_ref())
        .or(block_home.map(|(_, declaration)| declaration))
        .or(descriptor_root)
        .or(literal.as_ref())
        .or(view_root.as_ref())
    else {
        return Err(invalid());
    };
    let Some(geometry) = collection_view_region_geometry_with_claims(
        root,
        source,
        result.structural_type,
        function.geometry(),
        *region,
        home.map(|(_, home)| home.claims.as_slice()),
    ) else {
        return Err(invalid());
    };
    if !crate::instruction_selection::structural_inputs::runtime_indices_match(
        indices,
        &geometry.elements,
    ) {
        return Err(invalid());
    }
    if indices.is_empty()
        && source.access == StructuralAccess::SharedBorrow
        && matches!(region, terminal_psi::ElementViewRegion::WholeCollection)
        && let Some(vec_spec) = builder.transport.vector_ssa.spec(result.place)
        && geometry.offset.is_multiple_of(vec_spec.chunk_bytes)
        && builder.transport.forward_packed_vector_slice(
            source.place,
            geometry.offset,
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
    let field_offset = geometry.offset;
    let element_count = geometry.extent;
    let descriptor = terminal_semantics::collection_view_descriptor(
        &declaration.shape,
        Some(element_count),
        *region,
        &source.path,
        signature.structural_type(*element),
    )
    .ok_or_else(invalid)?;
    let descriptor_size = match descriptor {
        terminal_semantics::CollectionViewDescriptor::StoredLength => 16,
        terminal_semantics::CollectionViewDescriptor::DeclaredLength(_) => 8,
    };
    let completed = if element_count == terminal_semantics::CollectionExtent::Fixed(0)
        && matches!(
            region,
            terminal_psi::ElementViewRegion::WholeCollection
                | terminal_psi::ElementViewRegion::WholeRepresentation { .. }
        ) {
        None
    } else {
        crate::instruction_selection::selection::construction::scalar_graph::structural::descriptor_operands::completed_view_words(function, builder, row, source, indices)?
    };
    if completed.is_some()
        && (geometry.storage != terminal_semantics::CollectionStorage::Borrowed
            || field_offset != 0
            || !indices.is_empty())
    {
        return Err(invalid());
    }
    // A zero-length fixed collection needs no storage lookup; materialize a null
    // base pointer so we never emit a dead frame address or dereference.
    let base = if completed.is_some() {
        None
    } else {
        let mut pointer_slots = geometry.pointer_slots.as_slice();
        let base = if element_count == terminal_semantics::CollectionExtent::Fixed(0)
            && matches!(
                region,
                terminal_psi::ElementViewRegion::WholeCollection
                    | terminal_psi::ElementViewRegion::WholeRepresentation { .. }
            ) {
            constant(builder, row, 0, 0)?
        } else if !geometry.pointer_slots.is_empty() {
            let (base, slots) = projection_origin(
                function,
                builder,
                row,
                source.place,
                field_offset,
                pointer_slots,
            )?;
            pointer_slots = slots;
            base.ok_or_else(invalid)?
        } else if parameter.is_some()
            || descriptor_root.is_some()
            || literal.is_some()
            || view_root.is_some()
        {
            if source.path.is_empty() {
                builder
                    .transport
                    .pointers
                    .iter()
                    .find(|(place, _)| *place == source.place)
                    .map(|(_, pointer)| *pointer)
                    .ok_or_else(|| invalid())?
            } else {
                crate::instruction_selection::selection::construction::scalar_graph::structural::runtime_address::projection_base(
                    function,
                    builder,
                    row,
                    source.place,
                    field_offset,
                )?
                .ok_or_else(|| invalid())?
            }
        } else {
            let mut homes = builder.transport.local_slots.iter().filter(|slot| {
                Some(slot.id)
                    == home
                        .map(|(operation, _)| LocalStorageSlotId::Structural {
                            operation,
                            place: source.place,
                        })
                        .or_else(|| {
                            block_home.map(|(block, _)| {
                                LocalStorageSlotId::StructuralBlockParameter {
                                    block,
                                    place: source.place,
                                }
                            })
                        })
            });
            if let (Some(home), None) = (homes.next().cloned(), homes.next()) {
                address(builder, row, home.id, 0, home.byte_size, false)?
            } else if home.is_some_and(|(operation, _)| {
                builder
                    .publication
                    .is_some_and(|pub_fn| pub_fn.byte_literal(operation).is_some())
            }) {
                builder
                    .transport
                    .pointers
                    .iter()
                    .find(|(place, _)| *place == source.place)
                    .map(|(_, pointer)| *pointer)
                    .ok_or_else(invalid)?
            } else {
                return Err(invalid());
            }
        };
        let base = if element_count == terminal_semantics::CollectionExtent::Fixed(0)
            && matches!(
                region,
                terminal_psi::ElementViewRegion::WholeCollection
                    | terminal_psi::ElementViewRegion::WholeRepresentation { .. }
            ) {
            base
        } else {
            let (base, leaf_index) =
                cross_references(builder, row, source.place, base, indices, pointer_slots)?;
            scale(
                builder,
                row,
                source.place,
                field_offset,
                base,
                &indices[leaf_index..],
            )?
        };
        Some(base)
    };
    if completed.is_none()
        && matches!(region, terminal_psi::ElementViewRegion::WholeCollection)
        && accepted_fact.is_none()
        && geometry.storage == terminal_semantics::CollectionStorage::Borrowed
        && field_offset == 0
        && indices.is_empty()
        && descriptor == terminal_semantics::CollectionViewDescriptor::StoredLength
        && element_count == terminal_semantics::CollectionExtent::StoredLength
        && !crate::instruction_selection::selection::established_view_input::requires_descriptor(
            function,
            *destination,
        )
        && let Some(base) = base
    {
        builder
            .pending_provenance
            .extend_operations([row.operation]);
        builder
            .pending_provenance
            .extend_work(row.work.iter().cloned());
        builder.transport.pointers.push((*destination, base));
        return Ok(());
    }
    let backing = if let Some([backing, _]) = completed {
        backing
    } else {
        let base = base.ok_or_else(invalid)?;
        if element_count == terminal_semantics::CollectionExtent::Fixed(0)
            && matches!(
                region,
                terminal_psi::ElementViewRegion::WholeCollection
                    | terminal_psi::ElementViewRegion::WholeRepresentation { .. }
            )
        {
            base
        } else if geometry.storage == terminal_semantics::CollectionStorage::Borrowed {
            let pointer = transport_register(builder, *destination, 0)?;
            footprint(
                builder,
                row,
                source.place,
                field_offset,
                8,
                indices,
                crate::instruction_selection::selection::construction::scalar_graph::structural::runtime_address::Written::None,
            )?;
            builder.emit_load64(field_offset, base, pointer, provenance(row))?;
            pointer
        } else if field_offset == 0 {
            base
        } else {
            let offset = constant(builder, row, 0, u64::from(field_offset))?;
            let backing = transport_register(builder, *destination, 0)?;
            builder.emit_byte_view_address(base, offset, backing, provenance(row))?;
            backing
        }
    };
    let (backing, length) = match region {
        terminal_psi::ElementViewRegion::WholeCollection => {
            if accepted_fact.is_some() {
                return Err(invalid());
            }
            let length = match element_count {
                terminal_semantics::CollectionExtent::Parameter { .. }
                | terminal_semantics::CollectionExtent::Application(_) => return Err(invalid()),
                terminal_semantics::CollectionExtent::Fixed(length) => {
                    constant(builder, row, 8, length)?
                }
                terminal_semantics::CollectionExtent::LiveLength { .. } => {
                    let base = base.ok_or_else(invalid)?;
                    let header = field_offset
                        .checked_sub(geometry.live_length_header)
                        .ok_or(invalid())?;
                    let pointer = transport_register(builder, *destination, 0)?;
                    footprint(
                        builder,
                        row,
                        source.place,
                        header,
                        8,
                        indices,
                        crate::instruction_selection::selection::construction::scalar_graph::structural::runtime_address::Written::None,
                    )?;
                    builder.emit_load64(header, base, pointer, provenance(row))?;
                    pointer
                }
                terminal_semantics::CollectionExtent::StoredLength => {
                    if let Some([_, length]) = completed {
                        length
                    } else {
                        let base = base.ok_or_else(invalid)?;
                        let count_offset = field_offset.checked_add(8).ok_or(invalid())?;
                        let count = transport_register(builder, *destination, 8)?;
                        footprint(
                            builder,
                            row,
                            source.place,
                            count_offset,
                            8,
                            indices,
                            crate::instruction_selection::selection::construction::scalar_graph::structural::runtime_address::Written::None,
                        )?;
                        builder.emit_load64(count_offset, base, count, provenance(row))?;
                        count
                    }
                }
            };
            (backing, length)
        }
        terminal_psi::ElementViewRegion::WholeRepresentation {
            source_length,
            obligation,
        } => {
            if accepted_fact.is_none() || geometry.length_scale == 0 {
                return Err(invalid());
            }
            let (_, count, _, count_type) = builder.resolve(*source_length).ok_or_else(invalid)?;
            if !matches!(count_type,
                semantic_vocabulary::ClosedScalarType::Integer(integer)
                    if Ok(integer) == semantic_vocabulary::ClosedIntegerType::new(
                        semantic_vocabulary::IntegerSign::Unsigned, 64))
            {
                return Err(invalid());
            }
            let length = scale_by_stride_lazy(
                builder,
                *destination,
                8,
                count,
                geometry.length_scale,
                row.work.is_empty(),
                || provenance(row),
                || obligation_provenance(row, &[*source_length], &[*obligation]),
            )?;
            (backing, length)
        }
        terminal_psi::ElementViewRegion::RepresentationBytes {
            start,
            end,
            obligation,
        } => {
            let fact = accepted_fact.ok_or_else(|| invalid())?;
            let (_, start_register, _, start_type) =
                builder.resolve(*start).ok_or_else(|| invalid())?;
            let (_, end_register, _, end_type) = builder.resolve(*end).ok_or_else(|| invalid())?;
            let word = semantic_vocabulary::ScalarType::Integer(
                semantic_vocabulary::IntegerType::new(
                    semantic_vocabulary::IntegerSign::Unsigned,
                    64,
                )
                .map_err(|_| invalid())?,
            );
            if start_type.as_checking() != word
                || end_type.as_checking() != word
                || geometry.stride == 0
            {
                return Err(invalid());
            }
            let region_provenance = obligation_provenance(row, &[*start, *end], &[*obligation]);
            let selected_backing = transport_register(builder, *destination, 0)?;
            builder.emit_byte_view_address(
                backing,
                start_register,
                selected_backing,
                region_provenance.clone(),
            )?;
            let bytes = transport_register(builder, *destination, 8)?;
            let handle = builder.payloads.exact_facts.push(fact);
            builder.emit(
                SelectedInstructionKind::ExactSubtractI64 {
                    obligation: *obligation,
                    accepted_fact: handle,
                },
                builder.constraints.subtract_i64,
                &[end_register, start_register, bytes],
                region_provenance.clone(),
            )?;
            // Convert the byte span `(end - start)` into an element count, using a
            // right shift for power-of-two strides instead of an unsigned division.
            let length = if geometry.stride == 1 {
                bytes
            } else if geometry.stride.is_power_of_two() {
                let shift = geometry.stride.trailing_zeros() as u8;
                let length = transport_register(builder, *destination, 8)?;
                builder.emit(
                    SelectedInstructionKind::ShiftRightU64Immediate { shift },
                    builder.constraints.extend_integer_word,
                    &[bytes, length],
                    region_provenance.clone(),
                )?;
                length
            } else {
                let stride = constant(builder, row, 8, u64::from(geometry.stride))?;
                let length = transport_register(builder, *destination, 8)?;
                let mut operands = vec![bytes, stride, length];
                crate::instruction_selection::selection::scalar_graph::integer_arithmetic::BinaryScratch::ZeroHighHalf
                    .on_x86(builder).append(builder, &mut operands)?;
                let handle = builder.payloads.exact_facts.push(fact);
                builder.emit(
                    SelectedInstructionKind::ExactDivideU64 {
                        obligation: *obligation,
                        accepted_fact: handle,
                    },
                    builder.constraints.divide_u64,
                    &operands,
                    region_provenance.clone(),
                )?;
                length
            };
            (selected_backing, length)
        }
    };
    if descriptor_size == 16
        && builder.environment.target() == target::NativeTarget::windows_x64()
        && !crate::instruction_selection::selection::established_view_input::requires_descriptor(
            function,
            *destination,
        )
    {
        builder
            .transport
            .direct_slices
            .push((*destination, [backing, length]));
        return Ok(());
    }
    let slot = LocalStorageSlotId::Structural {
        operation: row.operation,
        place: *destination,
    };
    builder
        .transport
        .local_slots
        .push(SelectedLocalStorageSlot {
            id: slot,
            byte_size: descriptor_size,
            alignment: 8,
            reason: selected_instructions::StackSlotReason::NonRegisterAggregate(*destination),
        });
    store(builder, row, slot, 0, backing)?;
    if descriptor == terminal_semantics::CollectionViewDescriptor::StoredLength {
        store(builder, row, slot, 8, length)?;
    }
    let descriptor = address(builder, row, slot, 0, descriptor_size, true)?;
    builder.transport.pointers.push((*destination, descriptor));
    Ok(())
}

fn constant(
    builder: &mut Builder<'_>,
    row: &EmissionRow<'_>,
    offset: u32,
    value: u64,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let LegalizedScalarInstructionKind::EstablishElementView { destination, .. } = row.payload()
    else {
        return Err(invalid());
    };
    let register = transport_register(builder, *destination, offset)?;
    builder.emit_materialize_i64(
        IntegerValue::Unsigned(u128::from(value)),
        register,
        provenance(row),
    )?;
    Ok(register)
}

fn local_home_root(
    home: &terminal_psi::StructuralOperationResult,
) -> terminal_psi::StructuralParameterDeclaration {
    terminal_psi::StructuralParameterDeclaration {
        place: home.place,
        position: 0,
        structural_type: home.structural_type,
        multiplicity: home.multiplicity,
        access: StructuralAccess::Owned,
        qualifications: home.qualifications.clone(),
        projected_qualifications: home.projected_qualifications.clone(),
        additional_input_qualifications: home.additional_input_qualifications.clone(),
    }
}
