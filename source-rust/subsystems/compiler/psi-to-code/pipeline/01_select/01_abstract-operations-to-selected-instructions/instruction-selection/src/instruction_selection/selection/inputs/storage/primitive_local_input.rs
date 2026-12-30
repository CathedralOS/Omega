// Validates `EstablishPrimitiveLocal` homes and computes storage codecs,
// bit-fragment layouts, and read geometry for scalar, length, and address reads.

use crate::instruction_selection::selection::place_declaration::{
    arrivals, declares_block_parameter, declares_operation_result,
};
use crate::instruction_selection::structural_inputs::structural_reference_input::{
    PointerSlot, RuntimeElement, case_field_read, descriptor_source_geometry,
    element_view_length_geometry, field_read, primitive_read_geometry, projected_byte_field,
    projected_scalar_codec, projected_scalar_fragments, scalar_field_codec, scalar_field_fragments,
    storage_address_geometry, storage_address_geometry_at,
};

use calling_conventions::ValueShape;
use legalized_operations::LegalizedScalarInstructionKind as Instruction;
use semantic_vocabulary::{OperationId, PlaceId, ScalarType};
use terminal_psi::{
    StructuralAccess, StructuralMultiplicity, StructuralOperationResult, StructuralTypeShape,
};

pub(crate) fn local<'input>(
    source: &'input crate::instruction_selection::native_geometry::NativeFunction<'input>,
    place: PlaceId,
) -> Option<(
    OperationId,
    &'input StructuralOperationResult,
    ScalarType,
    ValueShape,
)> {
    let signature = source.structural.as_ref()?;
    let mut candidates = source
        .structural_result_instructions(place)
        .filter_map(|row| {
            #[allow(
                clippy::wildcard_enum_match_arm,
                reason = "subset filter over full 110+ variant LegalizedScalarInstructionKind catalog"
            )]
            match row.structural()? {
            Instruction::EstablishPrimitiveLocal {
                result,
                value,
                shape,
            } => Some((row, result, value, shape)),
            _ => None,
        }
        });
    let (row, result, value, shape) = candidates.next()?;
    if candidates.next().is_some()
        || row.result.is_some()
        || result.multiplicity != StructuralMultiplicity::Unrestricted
        || !result.qualification_establishments.is_empty()
        || !result.projected_qualifications.is_empty()
        || !result.claims.is_empty()
        || !declares_operation_result(signature, place, row.operation, result.structural_type)
        || !signature
            .structural_type(result.structural_type)
            .is_some_and(|declaration| {
                declaration.shape == StructuralTypeShape::PrimitiveScalar(value.scalar_type)
            })
        || calling_conventions::terminal_layout::scalar_shape(value.scalar_type).ok()
            != Some(*shape)
    {
        return None;
    }
    Some((row.operation, result, value.scalar_type, *shape))
}
pub(crate) fn read_parameter<'input>(
    source: &'input crate::instruction_selection::native_geometry::NativeFunction<'input>,
    place: PlaceId,
) -> Option<&'input terminal_psi::StructuralParameterDeclaration> {
    if let Some((places_unique, parameters_unique)) =
        crate::instruction_selection::selection::place_declaration::active_place_uniqueness(source)
        && places_unique
        && parameters_unique
    {
        return crate::instruction_selection::selection::arrival_parameter_input::parameter(
            source, place,
        );
    }
    source
        .structural
        .as_ref()?
        .parameters
        .iter()
        .find(|parameter| parameter.semantic.place == place)
        .map(|parameter| &parameter.semantic)
        .or_else(|| block_arrival(source, place))
}

fn block_arrival<'input>(
    source: &'input crate::instruction_selection::native_geometry::NativeFunction<'input>,
    place: PlaceId,
) -> Option<&'input terminal_psi::StructuralParameterDeclaration> {
    let signature = source.structural.as_ref()?;
    if let Some((places_unique, parameters_unique)) =
        crate::instruction_selection::selection::place_declaration::active_place_uniqueness(source)
        && places_unique
        && parameters_unique
    {
        let declaration = signature.structural_place(place)?;
        let semantic_vocabulary::StructuralPlaceKind::BlockParameter { block, position } =
            declaration.kind
        else {
            return None;
        };
        if block == source.entry_block {
            return None;
        }
        let parameter = source
            .block(block)?
            .structural_parameters
            .get(position as usize)?;
        return (parameter.place == place && parameter.position == position).then_some(parameter);
    }
    let mut matching = arrivals(source, place);
    let (block, parameter) = matching.next()?;
    (matching.next().is_none()
        && block != source.entry_block
        && declares_block_parameter(signature, place, block, parameter.position))
    .then_some(parameter)
}

fn projected_read_root(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    place: PlaceId,
) -> Option<semantic_vocabulary::StructuralTypeId> {
    crate::instruction_selection::selection::aggregate_result_input::operation_result(source, place)
        .map(|(_, result)| result.structural_type)
        .or_else(|| read_parameter(source, place).map(|parameter| parameter.structural_type))
}

pub(crate) fn read_storage_codec<'op>(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    row: impl Into<legalized_operations::native_geometry::NativeRow<'op>>,
) -> Option<runtime_abi::ScalarStorageCodec> {
    let row = row.into();
    read_storage_codec_parts(source, row.structural()?, row.result)
}

pub(crate) fn read_storage_codec_parts(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    kind: &Instruction,
    result: Option<legalized_operations::LegalizedValueDefinition>,
) -> Option<runtime_abi::ScalarStorageCodec> {
    let scalar = result?.scalar_type;
    source.structural.as_ref()?;
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
    )]
    match kind {
        Instruction::PrimitiveScalarRead {
            source: place,
            path,
            ..
        } => {
            if local(source, *place).is_some() {
                return runtime_abi::ScalarStorageCodec::from_scalar(scalar.as_checking());
            }
            let root = projected_read_root(source, *place)?;
            projected_scalar_codec(root, path, source.geometry())
        }
        Instruction::StructuralScalarFieldRead {
            source: argument,
            field,
            case: None,
        } => {
            let root = projected_read_root(source, argument.place)?;
            scalar_field_codec(root, &argument.path, *field, source.geometry())
        }
        _ => runtime_abi::ScalarStorageCodec::from_scalar(scalar.as_checking()),
    }
}

pub(crate) fn read_storage_fragments<'source, 'op>(
    source: &'source crate::instruction_selection::native_geometry::NativeFunction<'source>,
    row: impl Into<legalized_operations::native_geometry::NativeRow<'op>>,
) -> Option<&'source semantic_vocabulary::AuthoredBitFragments> {
    let row = row.into();
    source.structural.as_ref()?;
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
    )]
    match row.structural()? {
        Instruction::PrimitiveScalarRead {
            source: place,
            path,
            ..
        } => {
            let root = projected_read_root(source, *place)?;
            projected_scalar_fragments(root, path, source.geometry())
        }
        Instruction::StructuralScalarFieldRead {
            source: argument,
            field,
            case: None,
        } => {
            let root = projected_read_root(source, argument.place)?;
            scalar_field_fragments(root, &argument.path, *field, source.geometry())
        }
        _ => None,
    }
}

fn length_count_matches(
    scalar: ScalarType,
    indices: &[legalized_operations::LegalizedRuntimeIndexOperand],
    elements: &[RuntimeElement],
) -> Option<()> {
    let count = ScalarType::Integer(
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
            .ok()?,
    );
    (scalar == count
        && crate::instruction_selection::structural_inputs::runtime_indices_match(
            indices, elements,
        ))
    .then_some(())
}

pub(crate) fn read_geometry<'op>(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    row: impl Into<legalized_operations::native_geometry::NativeRow<'op>>,
) -> Option<(PlaceId, u32, Vec<PointerSlot>)> {
    let row = row.into();
    read_geometry_parts(source, row.structural()?, row.result)
}

pub(crate) fn read_geometry_parts(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    kind: &Instruction,
    result: Option<legalized_operations::LegalizedValueDefinition>,
) -> Option<(PlaceId, u32, Vec<PointerSlot>)> {
    if let Instruction::GlobalDescriptorTable {
        source: place,
        path,
        indices,
        ..
    }
    | Instruction::FxState {
        source: place,
        path,
        indices,
        ..
    } = kind
    {
        source.structural.as_ref()?;
        let root =
            crate::instruction_selection::selection::reference_input::root_type(source, *place)?;
        let geometry = storage_address_geometry(root, path, source.geometry())?;
        return crate::instruction_selection::structural_inputs::runtime_indices_match(
            indices,
            &geometry.elements,
        )
        .then_some((*place, geometry.byte_offset, geometry.pointer_slots));
    }
    let scalar = result?.scalar_type;
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
    )]
    match kind {
        Instruction::ByteSequenceLength {
            source: argument,
            indices,
            length_byte_offset,
        } => {
            source.structural.as_ref()?;
            let root = crate::instruction_selection::selection::reference_input::root_type(
                source,
                argument.place,
            )?;
            let mut geometry = descriptor_source_geometry(root, &argument.path, source.geometry())?;
            let terminal_psi::StructuralTypeShape::ByteSequence(carrier) =
                source.geometry().declaration(geometry.selected).ok()?.shape
            else {
                return None;
            };
            // Borrowed views store `(ptr, len)` so length is at +8; bounded
            // owned sequences store `(len, bytes...)` so length is at +0.
            let expected = match carrier {
                terminal_psi::ByteSequenceCarrier::BorrowedView { .. } => 8,
                terminal_psi::ByteSequenceCarrier::BoundedOwned { .. } => 0,
                terminal_psi::ByteSequenceCarrier::BoundedView { .. } => return None,
            };
            geometry.byte_offset = geometry.byte_offset.checked_add(expected)?;
            (geometry.readable
                && *length_byte_offset == expected
                && crate::instruction_selection::structural_inputs::runtime_indices_match(
                    indices,
                    &geometry.elements,
                ))
            .then_some((
                argument.place,
                geometry.byte_offset,
                geometry.pointer_slots,
            ))
        }
        Instruction::ElementViewLength {
            source: argument,
            indices,
            length_byte_offset,
        } => {
            source.structural.as_ref()?;
            let root = crate::instruction_selection::selection::reference_input::root_type(
                source,
                argument.place,
            )?;
            let formal = super::super::arrival_parameter_input::parameter(source, argument.place);
            let geometry =
                element_view_length_geometry(root, formal, &argument.path, source.geometry())?;
            if calling_conventions::terminal_layout::element_view_length_at(
                &source.geometry().declaration(geometry.selected).ok()?.shape,
                formal
                    .filter(|_| argument.path.is_empty())
                    .map(|formal| formal.access),
            ) != Some(*length_byte_offset)
            {
                return None;
            }
            length_count_matches(scalar.as_checking(), indices, &geometry.elements)?;
            Some((argument.place, geometry.byte_offset, geometry.pointer_slots))
        }
        Instruction::StructuralByteSequenceFieldLength {
            source: argument,
            field,
            indices,
        } => {
            source.structural.as_ref()?;
            let root =
                crate::instruction_selection::selection::field_bytes::root_type(source, argument)?;
            let geometry = projected_byte_field(root, &argument.path, *field, source.geometry())?;
            length_count_matches(scalar.as_checking(), indices, &geometry.elements)?;
            Some((
                argument.place,
                geometry.length_offset,
                geometry.pointer_slots,
            ))
        }

        Instruction::ObserveStorageLocation {
            query,
            source: place,
            path,
            indices,
        } => {
            if !query.admits_result(scalar.as_checking()) {
                return None;
            }
            source.structural.as_ref()?;
            let root = crate::instruction_selection::selection::reference_input::root_type(
                source, *place,
            )?;
            let formal =
                crate::instruction_selection::selection::arrival_parameter_input::parameter(
                    source, *place,
                );
            let geometry = storage_address_geometry_at(root, formal, path, source.geometry())?;
            crate::instruction_selection::structural_inputs::runtime_indices_match(
                indices,
                &geometry.elements,
            )
            .then_some((*place, geometry.byte_offset, geometry.pointer_slots))
        }
        Instruction::PrimitiveScalarRead {
            source: place,
            path,
            indices,
            storage_scalar,
        } => {
            let loaded = scalar.as_checking();
            if *storage_scalar != loaded
                && !matches!(
                    (*storage_scalar, loaded),
                    (
                        semantic_vocabulary::ScalarType::Callable(_),
                        semantic_vocabulary::ScalarType::Callable(_)
                    )
                )
            {
                return None;
            }

            if calling_conventions::terminal_layout::register_storage_shape(scalar).is_none()
                && target_vocabulary::arithmetic::wide_fixed_integer(scalar).is_none()
            {
                return None;
            }
            if let Some((_, _, actual, _)) = local(source, *place) {
                return (path.is_empty() && indices.is_empty() && actual == *storage_scalar)
                    .then_some((*place, 0, Vec::new()));
            }
            source.structural.as_ref()?;
            let structural_type = if let Some((_, result)) =
                crate::instruction_selection::selection::aggregate_result_input::home(
                    source, *place,
                ) {
                result.structural_type
            } else {
                let parameter = read_parameter(source, *place)?;
                if !(matches!(
                    parameter.access,
                    terminal_psi::reading_borrow_pair_pattern!()
                ) || parameter.access == StructuralAccess::Owned)
                {
                    return None;
                }
                parameter.structural_type
            };
            let geometry =
                primitive_read_geometry(structural_type, path, *storage_scalar, source.geometry())?;
            crate::instruction_selection::structural_inputs::runtime_indices_match(
                indices,
                &geometry.elements,
            )
            .then_some((*place, geometry.byte_offset, geometry.pointer_slots))
        }
        Instruction::StructuralScalarFieldRead {
            source: argument,
            field,
            ..
        } => {
            let signature = source.structural.as_ref()?;
            let structural_type = if let Some(parameter) = read_parameter(source, argument.place) {
                if parameter.access != argument.access
                    || parameter.access == StructuralAccess::WriteOnlyBorrow
                {
                    return None;
                }
                parameter.structural_type
            } else {
                let (_, result) = crate::instruction_selection::selection::aggregate_result_input::operation_result(
                    source,
                    argument.place,
                )?;
                let expected_access = match signature.structural_type(result.structural_type)?.shape
                {
                    StructuralTypeShape::Reference { access, .. } => access,
                    StructuralTypeShape::ElementView { .. } => StructuralAccess::SharedBorrow,
                    StructuralTypeShape::Opaque
                    | StructuralTypeShape::BorrowingOpaque { .. }
                    | StructuralTypeShape::PrimitiveScalar(_)
                    | StructuralTypeShape::ByteSequence(_)
                    | StructuralTypeShape::Record { .. }
                    | StructuralTypeShape::FixedArray { .. }
                    | StructuralTypeShape::Sum { .. }
                    | StructuralTypeShape::Mixed { .. }
                    | StructuralTypeShape::TargetSum { .. }
                    | StructuralTypeShape::AtomicCell(_)
                    | StructuralTypeShape::TypeParameter => StructuralAccess::Owned,
                };
                if argument.access != expected_access {
                    return None;
                }
                result.structural_type
            };
            let (structural_type, path) =
                if let Some((terminal_psi::StructuralPathSegment::Referent, suffix)) =
                    argument.path.split_first()
                {
                    let StructuralTypeShape::Reference {
                        referent,
                        access: access @ (terminal_psi::reading_borrow_pair_pattern!()),
                    } = signature.structural_type(structural_type)?.shape
                    else {
                        return None;
                    };
                    if argument.access != access {
                        return None;
                    }
                    (referent, suffix)
                } else {
                    (structural_type, argument.path.as_slice())
                };
            #[allow(
                clippy::wildcard_enum_match_arm,
                reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
            )]
            let (offset, _) = match kind {
                Instruction::StructuralScalarFieldRead {
                    case: Some(case), ..
                } => case_field_read(
                    structural_type,
                    path,
                    *case,
                    *field,
                    scalar.as_checking(),
                    source.geometry(),
                )?,
                _ => field_read(
                    structural_type,
                    path,
                    *field,
                    scalar.as_checking(),
                    source.geometry(),
                )?,
            };
            Some((argument.place, offset, Vec::new()))
        }
        _ => None,
    }
}
