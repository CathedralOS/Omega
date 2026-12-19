// Support module for `abstract_lowering::operations::storage`: lowers structural leaf copies, checking copyability, read access, package/quotient/descriptor adaptations, and raw byte-carrier reinterpretation.

use abstract_operations::{AbstractOperation, StructuralCopyPath};
use semantic_vocabulary::{
    IntegerSign, IntegerType, PlaceId, ScalarType, StructuralPlaceKind, StructuralTypeId,
};
use terminal_psi::{
    Operation, StructuralAccess, StructuralMultiplicity, StructuralPathSegment,
    StructuralTypeDeclaration, StructuralTypeShape, TerminalMachine,
};

use crate::abstract_lowering::operations::LoweringError;

use super::borrowed_windows::source_signature;

pub(crate) fn lower(
    operation: &Operation,
    machine: &TerminalMachine,
    module: &terminal_psi::TerminalModule,
    structural_types: &[StructuralTypeDeclaration],
    packages: &terminal_semantics::packages::CheckedPackageSites,
    source: PlaceId,
    path: StructuralCopyPath,
) -> Result<AbstractOperation, LoweringError> {
    let invalid = |reason| LoweringError::InvalidStructuralLeafCopy {
        machine: machine.id,
        operation: operation.id,
        reason,
    };
    let result = operation
        .result
        .structural()
        .ok_or_else(|| invalid("copy has no structural result"))?;
    let signature = source_signature(machine, source)
        .ok_or_else(|| invalid("copy source has no retained signature"))?;
    // Affine results are normally uncopyable, except copyable shared-descriptor carriers that duplicate without violating affinity.
    let shared_descriptor_copy = result.multiplicity == StructuralMultiplicity::Affine
        && terminal_semantics::is_copyable_carrier(structural_types.iter(), result.structural_type);
    if (result.multiplicity != StructuralMultiplicity::Unrestricted && !shared_descriptor_copy)
        || !result.qualification_establishments.is_empty()
        || !result.claims.is_empty()
        || !matches!(
            machine.structural_place(result.place)
                .map(|place| place.kind),
            Some(StructuralPlaceKind::OperationResult {
                producer,
                structural_type,
            }) if producer == operation.id && structural_type == result.structural_type
        )
    {
        return Err(invalid("copy result is not a fresh copyable occurrence"));
    }
    if signature.access() == StructuralAccess::WriteOnlyBorrow {
        return Err(invalid("copy source is write-only"));
    }
    let selected_type = match &path {
        StructuralCopyPath::Ordinary(path) => terminal_semantics::runtime_structural_copy_type(
            structural_types.iter(),
            signature.structural_type,
            path,
            Some(result.structural_type),
        ),
        StructuralCopyPath::Case(path) => terminal_semantics::canonical_case_leaf_type(
            structural_types.iter(),
            signature.structural_type,
            path,
        ),
    }
    .ok_or_else(|| invalid("copy path does not select a readable declared leaf"))?;
    let expected_type = result.structural_type;
    let package_storage_type =
        if let Some(field) = packages.projected_field(machine.id, operation.id) {
            if packages
                .field_type(machine.id, operation.id, field)
                .and_then(terminal_psi::StructuralFieldType::as_structural)
                != Some(expected_type)
            {
                return Err(invalid(
                    "copy result differs from its checked package projection",
                ));
            }
            (selected_type != expected_type).then_some(selected_type)
        } else {
            None
        };
    let occurrence_access = match &path {
        StructuralCopyPath::Ordinary(path) if path.is_empty() => {
            Some(signature.descriptor_access(structural_types))
        }
        StructuralCopyPath::Ordinary(_) | StructuralCopyPath::Case(_) => None,
    };
    if selected_type != expected_type
        && package_storage_type.is_none()
        && !terminal_semantics::shared_descriptor_copy_matches(
            structural_types.iter(),
            selected_type,
            occurrence_access,
            expected_type,
            result.multiplicity,
        )
        && terminal_semantics::quotients::quotient_copy_adaptation(module, machine, operation)
            .is_none()
    {
        if !byte_carrier_leaf_copy(
            structural_types,
            signature.structural_type,
            &path,
            expected_type,
        ) {
            return Err(invalid("copy result type does not match the selected leaf"));
        }
        // This operation copies the entire byte window without decoding its fields.
        if !result.is_unrestricted_plain()
            || !result.additional_input_qualifications.is_empty()
            || !terminal_semantics::all_bit_patterns_are_valid(
                structural_types,
                &module.types.scalar_qualifications,
                expected_type,
            )
            .map_err(invalid)?
        {
            return Err(invalid(
                "raw bytes do not establish the record's required values",
            ));
        }
    }
    Ok(AbstractOperation::StructuralLeafCopy {
        psi_operation: operation.id,
        result: result.clone(),
        source,
        path,
        package_storage_type,
    })
}

// Allows reading a scalar-layout record directly from a literal-length `u8` fixed array at a fixed index, provided the layout fits within the array bounds.
fn byte_carrier_leaf_copy(
    structural_types: &[StructuralTypeDeclaration],
    root: StructuralTypeId,
    path: &StructuralCopyPath,
    expected: StructuralTypeId,
) -> bool {
    let StructuralCopyPath::Ordinary(path) = path else {
        return false;
    };
    let Some((StructuralPathSegment::FixedIndex(index), prefix)) = path.split_last() else {
        return false;
    };
    let Some(parent) = terminal_semantics::runtime_structural_copy_type(
        structural_types.iter(),
        root,
        prefix,
        None,
    ) else {
        return false;
    };
    let Some(declaration) = terminal_psi::find_structural_type(structural_types, parent) else {
        return false;
    };
    let StructuralTypeShape::FixedArray {
        element,
        length: terminal_psi::ArrayExtent::Literal(length),
    } = &declaration.shape
    else {
        return false;
    };
    let byte_type =
        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).expect("u8 is valid"));
    if !terminal_psi::find_structural_type(structural_types, *element)
        .is_some_and(|candidate| candidate.shape == StructuralTypeShape::PrimitiveScalar(byte_type))
    {
        return false;
    }
    let Some(layout) =
        terminal_semantics::byte_carrier_scalar_layout(structural_types.iter(), expected)
    else {
        return false;
    };
    layout.fits_at(*index, *length)
}
