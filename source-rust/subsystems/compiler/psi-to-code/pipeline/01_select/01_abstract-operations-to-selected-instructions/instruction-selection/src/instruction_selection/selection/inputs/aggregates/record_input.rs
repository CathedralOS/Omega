// Projects `EstablishRecord` rows and structural field operands into validated
// byte offsets and `ValueShape`s for record initialization.

use crate::instruction_selection::selection::established_view_input::{
    element_view_type, view_access, view_type,
};
use calling_conventions::ValueShape;
use legalized_operations::LegalizedScalarInstructionKind;
use terminal_psi::{
    RecordFieldValue, StructuralFieldType, StructuralMultiplicity, StructuralTypeShape,
};

pub(crate) fn declared_parameters<'source>(
    source: &'source crate::instruction_selection::native_geometry::NativeFunction<'source>,
) -> Option<impl Iterator<Item = &'source terminal_psi::StructuralParameterDeclaration> + 'source> {
    let signature = source.structural.as_ref()?;
    Some(
        signature
            .parameters
            .iter()
            .map(|parameter| &parameter.semantic)
            .chain(
                source
                    .blocks
                    .iter()
                    .filter(|block| block.id != source.entry_block)
                    .flat_map(|block| block.structural_parameters.iter()),
            ),
    )
}

pub(crate) fn fields(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    kind: Option<&legalized_operations::LegalizedScalarInstructionKind>,
    scalar_result: Option<legalized_operations::LegalizedValueDefinition>,
) -> Option<Vec<(u32, ValueShape, Option<semantic_vocabulary::ScalarType>)>> {
    let LegalizedScalarInstructionKind::EstablishRecord {
        result,
        fields,
        instantiated,
        shape,
    } = kind?
    else {
        return None;
    };
    let declarations = source.geometry();
    if scalar_result.is_some()
        || crate::instruction_selection::structural_inputs::shape(
            result.structural_type,
            declarations,
        )? != *shape
    {
        return None;
    }
    let declaration = declarations.declaration(result.structural_type).ok()?;
    let StructuralTypeShape::Record {
        fields: expected, ..
    } = &declaration.shape
    else {
        return None;
    };
    let expected = expected.iter().filter(|field| !field.relevance.is_erased());
    if fields.is_empty() && shape.byte_size == 0 {
        for field in expected {
            let slot = declarations
                .field_storage_shape(field, result.structural_type)
                .ok()?;
            if slot.byte_size != 0 {
                return None;
            }
        }
        return Some(Vec::new());
    }
    if fields.len() != expected.clone().count() {
        return None;
    }
    let mut offset = 0u32;
    let mut placed = Vec::with_capacity(fields.len());
    for (field, expected) in fields.iter().zip(expected) {
        if field.field != expected.id || expected.relevance.is_erased() {
            return None;
        }
        let operand_type = instantiated
            .get(field.field)
            .unwrap_or(&expected.field_type);
        let operand_shape = field_shape(source, result, field, expected, operand_type)?;
        let storage_shape = if operand_type == &expected.field_type {
            operand_shape
        } else {
            let slot = declarations
                .field_storage_shape(expected, result.structural_type)
                .ok()?;
            // Instantiated fields can widen a direct address into a full
            // `ScalarReferenceLayout` descriptor slot when the field is a
            // package reference; any other shape mismatch fails closed.
            match declarations.package_reference_field(&expected.field_type, operand_type) {
                Some(true) => {
                    let layout = runtime_abi::ScalarReferenceLayout::NATIVE;
                    let direct = ValueShape::integer(layout.address_byte_size, layout.alignment);
                    let descriptor = ValueShape::integer(layout.byte_size, layout.alignment);
                    if slot != descriptor
                        || !(operand_shape == direct || operand_shape == descriptor)
                    {
                        return None;
                    }
                }
                Some(false) => return None,
                None if slot != operand_shape => return None,
                None => {}
            }
            slot
        };
        // Authored storage overrides sequential alignment padding; unannotated
        // fields round the running offset up to `storage_shape.alignment`.
        let alignment = u32::from(storage_shape.alignment);
        offset = match expected.storage.as_ref() {
            Some(semantic_vocabulary::AuthoredFieldStorage::Fragmented(fragments)) => {
                u32::try_from(fragments.byte_envelope()?.0).ok()?
            }
            Some(storage) => u32::try_from(storage.byte_offset()?).ok()?,
            None => offset.checked_add(alignment.checked_sub(1)?)? / alignment * alignment,
        };
        if offset.checked_add(storage_shape.byte_size)? > shape.byte_size {
            return None;
        }
        placed.push((offset, operand_shape, operand_type.scalar_type()));
        offset = offset.checked_add(storage_shape.byte_size)?;
    }
    (offset <= shape.byte_size).then_some(placed)
}

pub(crate) fn field_shape(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    parent: &terminal_psi::StructuralOperationResult,
    field: &terminal_psi::RecordFieldInitializer,
    expected: &terminal_psi::StructuralFieldDeclaration,
    operand_type: &StructuralFieldType,
) -> Option<ValueShape> {
    if field.field != expected.id || expected.relevance.is_erased() {
        return None;
    }
    match &field.value {
        RecordFieldValue::Uninitialized => source
            .geometry()
            .field_storage_shape(expected, parent.structural_type)
            .ok(),
        value @ (RecordFieldValue::Scalar { .. } | RecordFieldValue::PendingScalar { .. }) => {
            let range_obligation = value.range_obligation();
            if terminal_semantics::scalar_field_requires_evidence(operand_type)
                != range_obligation.is_some()
            {
                return None;
            }
            let scalar = operand_type.scalar_type()?;
            match expected.storage.as_ref() {
                Some(semantic_vocabulary::AuthoredFieldStorage::Fragmented(fragments)) => {
                    if expected.field_type.atomic_scalar_type().is_some() {
                        return None;
                    }
                    Some(ValueShape::integer(
                        u32::try_from(fragments.byte_envelope()?.1).ok()?,
                        1,
                    ))
                }
                // A whole-field placement changes only the offset. Preserve the
                // integer or floating ABI shape of the declared value.
                None | Some(semantic_vocabulary::AuthoredFieldStorage::Direct { .. }) => {
                    calling_conventions::terminal_layout::register_storage_shape(scalar).or_else(
                        || {
                            let closed =
                                semantic_vocabulary::ClosedScalarType::try_from(scalar).ok()?;
                            let semantic_vocabulary::ClosedScalarType::Integer(int) = closed else {
                                return None;
                            };
                            (int.carrier() == semantic_vocabulary::IntegerCarrier::Fixed
                                && int.bits() > 64)
                                .then(|| ValueShape::field_integer(int))
                        },
                    )
                }
                Some(storage) => {
                    let codec = runtime_abi::ScalarStorageCodec::from_scalar(
                        storage.stored_scalar().unwrap_or(scalar),
                    )?;
                    Some(ValueShape::integer(u32::from(codec.byte_size()), 1))
                }
            }
        }
        RecordFieldValue::Structural(argument) => {
            if let Some(cell) = operand_type.atomic_cell_type() {
                let declarations = source.geometry();
                let carrier = terminal_semantics::StructuralDeclarations::inline_carrier(
                    &source.declarations(),
                    expected,
                )?;
                if carrier.shape != StructuralTypeShape::AtomicCell(cell)
                    || matches!(
                        expected.storage,
                        Some(semantic_vocabulary::AuthoredFieldStorage::Fragmented(_))
                    )
                {
                    return None;
                }
                let shape = structural_operand_shape(
                    source,
                    parent,
                    argument,
                    &StructuralFieldType::Structural(carrier.id),
                )?;
                return (shape
                    == declarations
                        .field_storage_shape(expected, parent.structural_type)
                        .ok()?)
                .then_some(shape);
            }
            structural_operand_shape(source, parent, argument, operand_type)
        }
    }
}

fn place_parameters<'a>(
    source: &'a crate::instruction_selection::native_geometry::NativeFunction<'a>,
    signature: &'a legalized_operations::LegalizedStructuralContract,
    place: semantic_vocabulary::PlaceId,
) -> impl Iterator<Item = &'a terminal_psi::StructuralParameterDeclaration> + 'a {
    signature
        .parameters
        .iter()
        .map(|parameter| &parameter.semantic)
        .chain(
            source
                .blocks
                .iter()
                .filter(move |block| block.id != source.entry_block)
                .flat_map(|block| block.structural_parameters.iter()),
        )
        .filter(move |parameter| parameter.place == place)
}

pub(crate) fn structural_operand_shape(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    parent: &terminal_psi::StructuralOperationResult,
    argument: &terminal_psi::StructuralArgument,
    field_type: &StructuralFieldType,
) -> Option<ValueShape> {
    let declarations = source.geometry();
    if !argument.path.is_empty() {
        if argument.place == parent.place {
            return None;
        }
        if let Some(expected) = descriptor_shape(field_type, declarations) {
            let actual_shape = projected_collection_shape(source, argument)?;
            let actual_access = terminal_semantics::stored_reference_access(&actual_shape);
            // A mutable borrow can only be stored in an affine parent record
            // (or reborrowed as a shared borrow), so an unrestricted record
            // can never duplicate a mutable borrow.
            let readable = match actual_access {
                Some(terminal_psi::StructuralAccess::SharedBorrow) => true,
                Some(terminal_psi::StructuralAccess::MutableBorrow) => {
                    parent.multiplicity == StructuralMultiplicity::Affine
                        || terminal_semantics::stored_reference_access(&expected)
                            == Some(terminal_psi::StructuralAccess::SharedBorrow)
                }
                _ => false,
            };
            if !readable || !descriptor_family(Some(&actual_shape), &expected, actual_access) {
                return None;
            }
            return match field_type {
                StructuralFieldType::Structural(child) => {
                    crate::instruction_selection::structural_inputs::structural_reference_input::shape(
                        *child,
                        declarations,
                    )
                }
                StructuralFieldType::Scalar(_) | StructuralFieldType::Atomic(_) | StructuralFieldType::AtomicBoundedInteger(_) | StructuralFieldType::BoundedInteger(_) | StructuralFieldType::RefinedScalar(_) | StructuralFieldType::IeeeFloat(_) | StructuralFieldType::ByteSequence(_) | StructuralFieldType::PredicateByteSequence { .. } | StructuralFieldType::Erased { .. } => calling_conventions::terminal_layout::byte_sequence_shape(
                    field_type.byte_sequence_carrier()?,
                    parent.structural_type,
                )
                .ok(),
            };
        }
        if let Some(carrier @ terminal_psi::ByteSequenceCarrier::BoundedOwned { .. }) =
            field_type.byte_sequence_carrier()
        {
            let actual_shape = projected_collection_shape(source, argument)?;
            if *actual_shape != StructuralTypeShape::ByteSequence(carrier) {
                return None;
            }
            return calling_conventions::terminal_layout::byte_sequence_shape(
                carrier,
                parent.structural_type,
            )
            .ok();
        }
        let expected_type = field_type.as_structural()?;
        let (selected, _) = projected_operand(source, argument)?;
        if selected != expected_type {
            return None;
        }
        return crate::instruction_selection::structural_inputs::structural_reference_input::shape(
            selected,
            declarations,
        );
    }
    let shape = match field_type {
        field_type
            if matches!(
                field_type.byte_sequence_carrier(),
                Some(terminal_psi::ByteSequenceCarrier::BoundedOwned { .. })
            ) =>
        {
            if argument.access != terminal_psi::StructuralAccess::Owned
                || !argument.path.is_empty()
                || argument.place == parent.place
            {
                return None;
            }
            let signature = source.structural.as_ref()?;
            let mut parameters = place_parameters(source, signature, argument.place);
            let child_type = if let Some(parameter) = parameters.next() {
                if parameters.next().is_some()
                    || parameter.access != terminal_psi::StructuralAccess::Owned
                    || parameter.multiplicity != StructuralMultiplicity::Unrestricted
                    || !parameter.projected_qualifications.is_empty()
                {
                    return None;
                }
                parameter.structural_type
            } else {
                let (_, result) =
                    crate::instruction_selection::selection::aggregate_result_input::home(
                        source,
                        argument.place,
                    )?;
                if result.multiplicity != StructuralMultiplicity::Unrestricted
                    || !result.projected_qualifications.is_empty()
                    || !result.qualification_establishments.is_empty()
                    || !result.claims.is_empty()
                {
                    return None;
                }
                result.structural_type
            };
            let declaration = declarations.declaration(child_type).ok()?;
            if declaration.shape
                != StructuralTypeShape::ByteSequence(field_type.byte_sequence_carrier()?)
            {
                return None;
            }
            crate::instruction_selection::structural_inputs::structural_reference_input::shape(
                child_type,
                declarations,
            )?
        }
        field_type => {
            if let Some(expected) = descriptor_shape(field_type, declarations) {
                if argument.access != terminal_psi::StructuralAccess::Owned
                    || !argument.path.is_empty()
                    || argument.place == parent.place
                {
                    return None;
                }
                let child_type = view_type(source, argument.place)
                    .or_else(|| element_view_type(source, argument.place))?;
                let occurrence_access = view_access(source, argument.place);
                // Mutable view borrows require an affine parent record so the
                // borrow cannot be duplicated by copying the record.
                let readable = match occurrence_access {
                    Some(terminal_psi::StructuralAccess::SharedBorrow) => true,
                    Some(terminal_psi::StructuralAccess::MutableBorrow) => {
                        parent.multiplicity == StructuralMultiplicity::Affine
                    }
                    _ => false,
                };
                if !readable
                    || !descriptor_family(
                        declarations
                            .declaration(child_type)
                            .ok()
                            .map(|declaration| &declaration.shape),
                        &expected,
                        occurrence_access,
                    )
                {
                    return None;
                }
                crate::instruction_selection::structural_inputs::structural_reference_input::shape(
                    child_type,
                    declarations,
                )?
            } else if let StructuralFieldType::Structural(nested) = field_type {
                if argument.access != terminal_psi::StructuralAccess::Owned
                    || !argument.path.is_empty()
                    || argument.place == parent.place
                {
                    return None;
                }
                let signature = source.structural.as_ref()?;
                let mut matches = place_parameters(source, signature, argument.place)
                    .map(|parameter| {
                        (
                            parameter.structural_type,
                            parameter.access == terminal_psi::StructuralAccess::Owned,
                        )
                    })
                    .chain(
                        source
                            .structural_result_instructions(argument.place)
                            .filter_map(|row| row.structural_result())
                            .map(|result| (result.structural_type, true)),
                    );
                let (child_type, plain_owned) = matches.next()?;
                if matches.next().is_some() || child_type != *nested || !plain_owned {
                    return None;
                }
                crate::instruction_selection::structural_inputs::structural_reference_input::shape(
                    *nested,
                    declarations,
                )?
            } else {
                return None;
            }
        }
    };
    Some(shape)
}

fn descriptor_shape<'a>(
    field_type: &StructuralFieldType,
    declarations: &'a crate::instruction_selection::native_geometry::NativeGeometry<'a>,
) -> Option<std::borrow::Cow<'a, StructuralTypeShape>> {
    match field_type {
        StructuralFieldType::Structural(child) => declarations
            .declaration(*child)
            .ok()
            .filter(|declaration| !declaration.owns_linear_claim)
            .map(|declaration| &declaration.shape)
            // Owned sequences carry aggregate storage, including when a
            // local supplies a record field. Only physical descriptors use
            // the view-origin and access checks above.
            .filter(|shape| {
                matches!(
                    shape,
                    StructuralTypeShape::ElementView {
                        access: Some(_),
                        ..
                    } | StructuralTypeShape::ByteSequence(
                        terminal_psi::ByteSequenceCarrier::BorrowedView { .. },
                    )
                )
            })
            .map(std::borrow::Cow::Borrowed),
        StructuralFieldType::ByteSequence(
            carrier @ terminal_psi::ByteSequenceCarrier::BorrowedView { .. },
        )
        | StructuralFieldType::PredicateByteSequence {
            carrier: carrier @ terminal_psi::ByteSequenceCarrier::BorrowedView { .. },
            ..
        } => Some(std::borrow::Cow::Owned(StructuralTypeShape::ByteSequence(
            *carrier,
        ))),
        StructuralFieldType::Scalar(_)
        | StructuralFieldType::Atomic(_)
        | StructuralFieldType::AtomicBoundedInteger(_)
        | StructuralFieldType::BoundedInteger(_)
        | StructuralFieldType::RefinedScalar(_)
        | StructuralFieldType::IeeeFloat(_)
        | StructuralFieldType::ByteSequence(_)
        | StructuralFieldType::PredicateByteSequence { .. }
        | StructuralFieldType::Erased { .. } => None,
    }
}

fn descriptor_family(
    actual: Option<&StructuralTypeShape>,
    expected: &StructuralTypeShape,
    occurrence_access: Option<terminal_psi::StructuralAccess>,
) -> bool {
    let Some(actual) = actual else {
        return false;
    };
    match terminal_semantics::stored_reference_access(expected) {
        Some(requested) => occurrence_access.is_some_and(|access| {
            terminal_semantics::descriptor_reborrow_shapes_match(
                actual,
                access,
                Some(access),
                expected,
                requested,
            )
        }),
        None => terminal_semantics::descriptor_geometry_matches(actual, expected),
    }
}

fn projected_root(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    argument: &terminal_psi::StructuralArgument,
) -> Option<semantic_vocabulary::StructuralTypeId> {
    if argument.access != terminal_psi::StructuralAccess::Owned || argument.path.is_empty() {
        return None;
    }
    let signature = source.structural.as_ref()?;
    let mut parameters = place_parameters(source, signature, argument.place);
    if let Some(parameter) = parameters.next() {
        if parameters.next().is_some() || parameter.access != terminal_psi::StructuralAccess::Owned
        {
            return None;
        }
        Some(parameter.structural_type)
    } else {
        let (_, result) = crate::instruction_selection::selection::aggregate_result_input::home(
            source,
            argument.place,
        )?;
        Some(result.structural_type)
    }
}

fn projected_collection_shape<'source>(
    source: &'source crate::instruction_selection::native_geometry::NativeFunction<'source>,
    argument: &terminal_psi::StructuralArgument,
) -> Option<std::borrow::Cow<'source, StructuralTypeShape>> {
    let root = projected_root(source, argument)?;
    let (shape, _, elements) =
        crate::instruction_selection::structural_inputs::structural_reference_input::collection_projection(
            root,
            &argument.path,
            source.geometry(),
        )?;
    elements.is_empty().then_some(shape)
}

pub(crate) fn projected_operand(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    argument: &terminal_psi::StructuralArgument,
) -> Option<(semantic_vocabulary::StructuralTypeId, u32)> {
    let _signature = source.structural.as_ref()?;
    let root = projected_root(source, argument)?;
    let (_, selected) = terminal_semantics::canonical_static_projection(
        source.declarations(),
        root,
        &argument.path,
    )?;
    let (physical_type, offset) =
        crate::instruction_selection::structural_inputs::structural_reference_input::project(
            root,
            &argument.path,
            source.geometry(),
        )?;
    // Require semantic static projection and physical layout projection to
    // agree on the leaf type before trusting the byte offset.
    (physical_type == selected.id).then_some((physical_type, offset))
}

#[cfg(test)]
mod descriptor_tests;
