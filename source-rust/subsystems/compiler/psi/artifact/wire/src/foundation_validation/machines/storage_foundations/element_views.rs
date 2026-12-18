// Validates element-view establishment, subslicing, fixed-array reinterpretation, length,
// read, and universal element-membership preservation.

use super::*;
use semantic_vocabulary::ValueId;
use terminal_psi::StructuralArgument;
use terminal_semantics::DescriptorRows;
use terminal_semantics::descriptor_results::{
    DescriptorSlotKind, ElementPayloadMemberships, element_payload_memberships,
};
use terminal_semantics::{
    collection_backing, collection_view_descriptor, element_view_read_scalar,
};

fn element_view_result_place(
    module: &TerminalModule,
    machine: &TerminalMachine,
    operation: &Operation,
    result: &terminal_psi::StructuralOperationResult,
    multiplicity: StructuralMultiplicity,
) -> bool {
    result.multiplicity == multiplicity
        && result.qualifications.is_empty()
        && result.projected_qualifications.iter().all(|row| {
            matches!(
                row.path.first(),
                Some(terminal_psi::StructuralPathSegment::AllElements)
            )
        })
        && result.qualification_establishments.is_empty()
        && result.claims.is_empty()
        && module.structural_type(result.structural_type).is_some_and(|row| (matches!(row.shape, StructuralTypeShape::ElementView { access, .. }
                    if access.is_none_or(|access| match multiplicity {
                        StructuralMultiplicity::Unrestricted => access == terminal_psi::StructuralAccess::SharedBorrow,
                        StructuralMultiplicity::Affine => access == terminal_psi::StructuralAccess::MutableBorrow,
                        StructuralMultiplicity::Linear => false,
                    }))
                    || row.shape.is_borrowed_byte_view()
                    || (row.shape.is_borrowed_byte_carrier()
                        && fixed_descriptor_establishment(module, machine, operation, &row.shape))))
        && super::super::super::is_op_result_place(machine, operation, result)
}

fn fixed_descriptor_establishment(
    module: &TerminalModule,
    machine: &TerminalMachine,
    operation: &Operation,
    shape: &StructuralTypeShape,
) -> bool {
    let (source, element, region) = match &operation.kind {
        OperationKind::EstablishElementView {
            source,
            element,
            region,
            ..
        }
        | OperationKind::EstablishMutableElementView {
            source,
            element,
            region,
            ..
        } => (source, *element, *region),
        _ => return false,
    };
    let extent = structural_place_type(machine, source.place)
        .and_then(|root| validate_structural_path(module, root, &source.path).ok())
        .and_then(|collection| {
            collection_backing(module.types.structural_types.iter(), collection, element)
        })
        .map(|backing| backing.extent);
    collection_view_descriptor(
        shape,
        extent,
        region,
        &source.path,
        module.structural_type(element),
    )
    .is_some()
}

pub(crate) fn validate_establish_element_view(
    analyses: &terminal_semantics::ModuleAnalyses<'_>,
    machine: &TerminalMachine,
    operation: &Operation,
) -> Result<(), CodecError> {
    let module = analyses.module();
    let OperationKind::EstablishElementView { .. } = &operation.kind else {
        unreachable!("dispatched validate_establish_element_view")
    };
    let Some(result) = operation.result.structural() else {
        return malformed("element-view establishment requires a structural result");
    };
    if !element_view_result_place(
        module,
        machine,
        operation,
        result,
        StructuralMultiplicity::Unrestricted,
    ) {
        return malformed("element-view establishment requires its exact borrowed result place");
    }
    if !result.projected_qualifications.is_empty() {
        validate_element_memberships(analyses, machine, operation, result)?;
    }
    Ok(())
}

pub(crate) fn validate_establish_mutable_element_view(
    analyses: &terminal_semantics::ModuleAnalyses<'_>,
    machine: &TerminalMachine,
    operation: &Operation,
) -> Result<(), CodecError> {
    let module = analyses.module();
    let OperationKind::EstablishMutableElementView { .. } = &operation.kind else {
        unreachable!("dispatched validate_establish_mutable_element_view")
    };
    let Some(result) = operation.result.structural() else {
        return malformed("mutable element-view establishment requires a structural result");
    };
    if !element_view_result_place(
        module,
        machine,
        operation,
        result,
        StructuralMultiplicity::Affine,
    ) {
        return malformed(
            "mutable element-view establishment requires its exact borrowed result place",
        );
    }
    if !result.projected_qualifications.is_empty() {
        validate_element_memberships(analyses, machine, operation, result)?;
    }
    Ok(())
}

// Requires the length operand to come from the immediately preceding `ElementViewLength` on
// the exact same descriptor coordinate so no intervening mutation can invalidate the extent.
fn is_element_view_measurement(
    previous: Option<&Operation>,
    source: &StructuralArgument,
    length: ValueId,
) -> bool {
    previous.is_some_and(|measurement| {
        measurement
            .result
            .scalar_ref()
            .is_some_and(|result| result.id == length)
            && matches!(
                &measurement.kind,
                OperationKind::ElementViewLength { source: observed }
                    if terminal_semantics::same_descriptor_coordinate(observed, source)
            )
    })
}

pub(crate) fn validate_element_view_subslice(
    analyses: &terminal_semantics::ModuleAnalyses<'_>,
    machine: &TerminalMachine,
    operation: &Operation,
    previous: Option<&Operation>,
) -> Result<(), CodecError> {
    let module = analyses.module();
    let OperationKind::ElementViewSubslice { source, length, .. } = &operation.kind else {
        unreachable!("dispatched validate_element_view_subslice")
    };
    let Some(result) = operation.result.structural() else {
        return malformed("element-view subslice requires a structural result");
    };
    if !matches!(
        result.multiplicity,
        terminal_psi::nonlinear_multiplicity_pair_pattern!()
    ) || !element_view_result_place(module, machine, operation, result, result.multiplicity)
    {
        return malformed("element-view subslice requires its exact borrowed result place");
    }
    if source.access == terminal_psi::StructuralAccess::WriteOnlyBorrow {
        return malformed("element subslice requires readable descriptor access");
    }
    let Some(root) = structural_place_type(machine, source.place) else {
        return malformed("element subslice has no source declaration");
    };
    let selected = validate_structural_path(module, root, &source.path)?;
    if result.multiplicity == StructuralMultiplicity::Affine
        && !matches!(
            source.access,
            terminal_psi::StructuralAccess::Owned | terminal_psi::StructuralAccess::MutableBorrow
        )
    {
        return malformed("element subslice must preserve its selected descriptor and access");
    }
    let same_element = module
        .structural_type(selected)
        .zip(module.structural_type(result.structural_type))
        .is_some_and(|(source, result)| {
            matches!((&source.shape, &result.shape),
            (StructuralTypeShape::ElementView { element: source, .. },
             StructuralTypeShape::ElementView { element: result, .. }) if source == result)
        });
    if !same_element {
        return malformed("element subslice must preserve its selected descriptor and access");
    }
    if !is_element_view_measurement(previous, source, *length) {
        return malformed("element-view subslice length does not measure its exact descriptor");
    }
    if !result.projected_qualifications.is_empty() {
        validate_element_memberships(analyses, machine, operation, result)?;
    }
    Ok(())
}

/// A fixed-array reference to a whole view: a shared reference to
/// `[T; extent]` whose element is the view's, measured from its exact
/// descriptor just before.
pub(crate) fn validate_element_view_fixed_array(
    module: &TerminalModule,
    machine: &TerminalMachine,
    operation: &Operation,
    previous: Option<&Operation>,
) -> Result<(), CodecError> {
    let OperationKind::ElementViewFixedArray {
        source,
        length,
        extent,
        ..
    } = &operation.kind
    else {
        unreachable!("dispatched validate_element_view_fixed_array")
    };
    let Some(result) = operation.result.structural() else {
        return malformed("element-view fixed array requires a structural result");
    };
    if result.multiplicity != StructuralMultiplicity::Affine
        || !result.qualifications.is_empty()
        || !result.projected_qualifications.is_empty()
        || !result.claims.is_empty()
    {
        return malformed(
            "element-view fixed array requires one affine unqualified reference carrier",
        );
    }
    if source.access != terminal_psi::StructuralAccess::SharedBorrow {
        return malformed("element-view fixed array requires shared descriptor access");
    }
    let Some(root) = structural_place_type(machine, source.place) else {
        return malformed("element-view fixed array has no source declaration");
    };
    let selected = validate_structural_path(module, root, &source.path)?;
    let element = match module.structural_type(selected).map(|row| &row.shape) {
        Some(StructuralTypeShape::ElementView { element, .. }) => Some(*element),
        Some(shape) if shape.is_borrowed_byte_view() => None,
        _ => {
            return malformed("element-view fixed array requires an element or byte view source");
        }
    };
    let Some(StructuralTypeShape::Reference {
        referent,
        access: terminal_psi::StructuralAccess::SharedBorrow,
    }) = module
        .structural_type(result.structural_type)
        .map(|row| &row.shape)
    else {
        return malformed("element-view fixed array requires a shared reference result");
    };
    let byte = IntegerType::new(IntegerSign::Unsigned, 8).expect("u8 is valid");
    if !module
        .structural_type(*referent)
        .is_some_and(|row| match &row.shape {
            StructuralTypeShape::FixedArray {
                element: array_element,
                length: array_length,
            } => {
                array_length.literal() == Some(*extent)
                    && match element {
                        Some(element) => *array_element == element,
                        None => module.structural_type(*array_element).is_some_and(|row| {
                            row.shape
                                == StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(byte))
                        }),
                    }
            }
            _ => false,
        })
    {
        return malformed(
            "element-view fixed array requires the view's element at its stated extent",
        );
    }
    let measured = if element.is_some() {
        is_element_view_measurement(previous, source, *length)
    } else {
        previous.is_some_and(|measurement| {
            measurement
                .result
                .scalar_ref()
                .is_some_and(|result| result.id == *length)
                && matches!(
                    &measurement.kind,
                    OperationKind::ByteSequenceLength { source: observed }
                        if terminal_semantics::same_descriptor_coordinate(observed, source)
                )
        })
    };
    if !measured {
        return malformed("element-view fixed array length does not measure its exact descriptor");
    }
    Ok(())
}

pub(crate) fn validate_element_view_length(
    module: &TerminalModule,
    machine: &TerminalMachine,
    operation: &Operation,
) -> Result<(), CodecError> {
    let OperationKind::ElementViewLength { source } = &operation.kind else {
        unreachable!("dispatched validate_element_view_length")
    };
    if source.access == terminal_psi::StructuralAccess::WriteOnlyBorrow {
        return malformed("element-view length requires readable descriptor access");
    }
    let Some(root) = structural_place_type(machine, source.place) else {
        return malformed("element-view length has no source declaration");
    };
    let selected = validate_structural_path(module, root, &source.path)?;
    if !module.structural_type(selected).is_some_and(|declaration| {
        matches!(declaration.shape, StructuralTypeShape::ElementView { .. })
    }) {
        return malformed("element-view length requires the exact selected element descriptor");
    }
    super::validate_unsigned_result(
        operation,
        64,
        "element-view length requires an unsigned 64-bit scalar result",
    )
}

pub(crate) fn validate_element_view_read(
    module: &TerminalModule,
    machine: &TerminalMachine,
    operation: &Operation,
    previous: Option<&Operation>,
) -> Result<(), CodecError> {
    let OperationKind::ElementViewRead {
        source,
        path,
        length,
        ..
    } = &operation.kind
    else {
        unreachable!("dispatched validate_element_view_read")
    };
    if source.access != terminal_psi::StructuralAccess::SharedBorrow {
        return malformed("element-view read requires shared observation access");
    }
    let Some(root) = structural_place_type(machine, source.place) else {
        return malformed("element-view read has an undeclared source place");
    };
    let source_type = validate_structural_path(module, root, &source.path)?;
    if !is_element_view_measurement(previous, source, *length) {
        return malformed("element-view read length does not measure its exact descriptor");
    }
    let Some(StructuralTypeShape::ElementView { element, .. }) =
        module.structural_type(source_type).map(|row| &row.shape)
    else {
        return malformed("element-view read requires an element-view source");
    };
    let Some(expected) = element_view_read_scalar(&module.types.structural_types, *element, path)
    else {
        return malformed("element-view read requires a static scalar leaf of a copyable element");
    };
    if operation
        .result
        .scalar()
        .is_none_or(|result| result.scalar_type != expected)
    {
        return malformed("element-view read requires the element leaf's scalar result");
    }
    Ok(())
}

fn validate_element_memberships(
    analyses: &terminal_semantics::ModuleAnalyses<'_>,
    machine: &TerminalMachine,
    operation: &Operation,
    result: &terminal_psi::StructuralOperationResult,
) -> Result<(), CodecError> {
    let module = analyses.module();
    let Some(StructuralTypeShape::ElementView { element, .. }) = module
        .structural_type(result.structural_type)
        .map(|row| &row.shape)
    else {
        return malformed("universal membership requires an element-view carrier");
    };
    let source = match &operation.kind {
        OperationKind::EstablishElementView { source, .. }
        | OperationKind::EstablishMutableElementView { source, .. }
        | OperationKind::ElementViewSubslice { source, .. } => source,
        _ => return malformed("universal membership has no view introduction"),
    };
    let position = machine
        .blocks
        .iter()
        .find_map(|block| {
            block
                .operations
                .iter()
                .position(|row| row.id == operation.id)
                .and_then(|ordinal| {
                    u32::try_from(ordinal)
                        .ok()
                        .map(|ordinal| (block.id, ordinal))
                })
        })
        .ok_or(CodecError::MalformedStructuralFoundation(
            "view introduction position is absent",
        ))?;
    // A body whose closure has an incomplete row gets an empty
    // analysis, which proves no source payload.
    let rows = analyses
        .descriptor_closure(DescriptorSlotKind::Views, [machine.id])
        .unwrap_or(DescriptorRows::Owned(Vec::new()));
    let mut analysis = analyses.analysis(DescriptorSlotKind::Views, &rows);
    let evidence = element_payload_memberships(
        &module.types.structural_types,
        &module.types.structural_domains,
        machine,
        &mut analysis,
        position,
        source,
        *element,
    )
    .ok_or(CodecError::MalformedStructuralFoundation(
        "view element memberships have unknown source payloads",
    ))?;
    let ElementPayloadMemberships::Present(contract) = evidence else {
        return Ok(());
    };
    let (whole, projected) = terminal_psi::StructuralPathQualification::select(
        &[],
        &result.projected_qualifications,
        &[terminal_psi::StructuralPathSegment::AllElements],
    );
    if whole
        .iter()
        .any(|domain| !contract.qualifications.contains(domain))
        || projected
            .iter()
            .any(|row| !contract.projected_qualifications.contains(row))
    {
        return malformed("view element memberships do not hold for every actual source element");
    }
    Ok(())
}
