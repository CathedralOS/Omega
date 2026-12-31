// Validates descriptor projections, measured-length provenance, and
// collection-backing compatibility shared by byte-view and element-view
// lowering.

use super::element_views::ElementViewBackings;
use crate::target_lowering::LoweringError;
use crate::target_lowering::control_flow::scalar_sources::runtime_indices;
use crate::target_lowering::dense_id_map::DenseIdMap;
use crate::target_lowering::structural_layout::reference_projection_regions;
use crate::target_lowering::structural_layout::runtime_descriptor_projection;
use crate::target_lowering::structural_type_lookup::StructuralTypeLookup;
use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType, StructuralTypeId};
use target_operations::TargetIntegerExpression;
use terminal_psi::{
    StructuralAccess, StructuralArgument, StructuralParameterDeclaration, StructuralPathSegment,
    StructuralTypeShape,
};
use terminal_semantics::collection_backing;

pub(crate) fn descriptor_projection(
    function: &optimization_unit::PsiOptimizationFunction,
    structural_types: &StructuralTypeLookup<'_>,
    backings: ElementViewBackings<'_>,
    source: &StructuralArgument,
) -> Result<
    (
        semantic_vocabulary::StructuralTypeId,
        Vec<target_operations::TargetStructuralRuntimeIndex>,
    ),
    LoweringError,
> {
    descriptor_projection_access(function, structural_types, backings, source, false)
}

pub(crate) fn descriptor_metadata_projection(
    function: &optimization_unit::PsiOptimizationFunction,
    structural_types: &StructuralTypeLookup<'_>,
    backings: ElementViewBackings<'_>,
    source: &StructuralArgument,
) -> Result<
    (
        semantic_vocabulary::StructuralTypeId,
        Vec<target_operations::TargetStructuralRuntimeIndex>,
    ),
    LoweringError,
> {
    descriptor_projection_access(function, structural_types, backings, source, true)
}

fn descriptor_projection_access(
    function: &optimization_unit::PsiOptimizationFunction,
    structural_types: &StructuralTypeLookup<'_>,
    backings: ElementViewBackings<'_>,
    source: &StructuralArgument,
    metadata: bool,
) -> Result<
    (
        semantic_vocabulary::StructuralTypeId,
        Vec<target_operations::TargetStructuralRuntimeIndex>,
    ),
    LoweringError,
> {
    let invalid = || refusal(function, &(source, backings.homes.get(&source.place)));
    // Write-only borrows may only be inspected for metadata (such as length),
    // never dereferenced through a `Referent` segment or read for element
    // contents.
    if !matches!(
        source.access,
        StructuralAccess::Owned | StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow
    ) && !(metadata && source.access == StructuralAccess::WriteOnlyBorrow)
    {
        return Err(invalid());
    }
    if source.access == StructuralAccess::WriteOnlyBorrow
        && source
            .path
            .iter()
            .any(|segment| matches!(segment, StructuralPathSegment::Referent))
    {
        return Err(invalid());
    }
    let (root, access, multiplicity) = function
        .arrival_parameter(source.place)
        .map(|parameter| {
            (
                parameter.structural_type,
                parameter.access,
                parameter.multiplicity,
            )
        })
        .or_else(|| {
            backings
                .homes
                .get(&source.place)
                .map(|home| (home.structural_type(), home.access(), home.multiplicity()))
        })
        .or_else(|| {
            backings.view_result(function, source.place).map(|result| {
                (
                    result.structural_type,
                    StructuralAccess::Owned,
                    result.multiplicity,
                )
            })
        })
        .or_else(|| {
            function.operations().find_map(|operation| {
                let abstract_operations::AbstractOperation::EstablishByteSequenceLiteral {
                    place,
                    structural_type,
                    ..
                } = operation
                else {
                    return None;
                };
                (place.id == source.place
                    && structural_type.shape.is_borrowed_byte_view()
                    && structural_types.get(structural_type.id).copied() == Some(structural_type)
                    && matches!(
                        place.kind,
                        semantic_vocabulary::StructuralPlaceKind::ByteSequenceLiteral {
                            structural_type: identity,
                            ..
                        } if identity == structural_type.id
                    ))
                .then_some((
                    structural_type.id,
                    StructuralAccess::SharedBorrow,
                    terminal_psi::StructuralMultiplicity::Unrestricted,
                ))
            })
        })
        .ok_or_else(invalid)?;
    if !(access == source.access
        || access == StructuralAccess::Owned
        || access == StructuralAccess::MutableBorrow
            && source.access == StructuralAccess::SharedBorrow)
    {
        return Err(invalid());
    }
    let requested = if source.access == StructuralAccess::Owned {
        StructuralAccess::SharedBorrow
    } else {
        source.access
    };
    let accessible = if source.access == StructuralAccess::WriteOnlyBorrow {
        terminal_semantics::reference_source_projection_accessible(
            structural_types.declarations(),
            root,
            multiplicity,
            access,
            &source.path,
            requested,
        )
    } else {
        terminal_semantics::descriptor_source_projection_accessible(
            structural_types.declarations(),
            root,
            multiplicity,
            access,
            &source.path,
            requested,
        )
    };
    if !accessible {
        return Err(invalid());
    }
    if source.path.is_empty() {
        return Ok((root, Vec::new()));
    }
    let regions =
        reference_projection_regions(root, &source.path, structural_types).ok_or_else(invalid)?;
    let (selected, _, _, leaf_indices) =
        runtime_descriptor_projection(regions.root, regions.path, structural_types)?;
    let indices = regions.selector_runs(leaf_indices);
    let indices = runtime_indices(indices, function, &backings.selectors, structural_types)?;
    Ok((selected, indices))
}

pub(crate) fn observes_count(
    function: &optimization_unit::PsiOptimizationFunction,
    values: &crate::target_lowering::control_flow::observations::ScalarValues<'_>,
    length: semantic_vocabulary::ValueId,
    source: &StructuralArgument,
    bytes: bool,
) -> bool {
    let Some(super::KnownScalar::Integer { scalar_type, .. }) = values.get(&length) else {
        return false;
    };
    if scalar_type.sign() != semantic_vocabulary::IntegerSign::Unsigned
        || scalar_type.bits() != Some(64)
    {
        return false;
    }
    function.operations().any(|operation| {
        matches!(
            operation,
            abstract_operations::AbstractOperation::ByteSequenceLength {
                result,
                source: observed,
                ..
            } if bytes && result.value == length && matches_descriptor(observed, source, bytes)
        ) || matches!(
            operation,
            abstract_operations::AbstractOperation::ElementViewLength {
                result,
                source: observed,
                ..
            } if !bytes && result.value == length && matches_descriptor(observed, source, bytes)
        )
    })
}

pub(crate) fn observes_measured_length(
    values: &crate::target_lowering::control_flow::observations::ScalarValues<'_>,
    lengths: &DenseIdMap<semantic_vocabulary::ValueId, StructuralArgument>,
    length: semantic_vocabulary::ValueId,
    source: &StructuralArgument,
    bytes: bool,
) -> bool {
    let Some(super::KnownScalar::Integer { scalar_type, value }) = values.get(&length) else {
        return false;
    };
    if scalar_type.sign() != semantic_vocabulary::IntegerSign::Unsigned
        || scalar_type.bits() != Some(64)
    {
        return false;
    }
    match &value {
        super::KnownInteger::Runtime(TargetIntegerExpression::ByteSequenceLength {
            source: observed,
            source_value,
            ..
        }) if bytes => *source_value == length && matches_descriptor(observed, source, bytes),
        super::KnownInteger::Runtime(TargetIntegerExpression::ElementViewLength {
            source: observed,
            source_value,
            ..
        }) if !bytes => *source_value == length && matches_descriptor(observed, source, bytes),
        super::KnownInteger::Runtime(TargetIntegerExpression::ScalarHome(home)) => {
            home.source_value == length
                && home.scalar_type == ScalarType::Integer(scalar_type)
                && lengths
                    .get(&length)
                    .is_some_and(|observed| matches_descriptor(observed, source, bytes))
        }
        super::KnownInteger::Immediate(_)
        | super::KnownInteger::WideImmediate(_)
        | super::KnownInteger::Runtime(_) => false,
    }
}

fn matches_descriptor(
    observed: &StructuralArgument,
    source: &StructuralArgument,
    _bytes: bool,
) -> bool {
    // A length read borrows the descriptor shared while a write mutates it;
    // both name the same descriptor slot when place and path match.
    observed.place == source.place
        && observed.access != StructuralAccess::WriteOnlyBorrow
        && observed.path.len() == source.path.len()
        && observed
            .path
            .iter()
            .zip(&source.path)
            .all(|(left, right)| match (left, right) {
                (
                    StructuralPathSegment::RuntimeIndex { index: left, .. },
                    StructuralPathSegment::RuntimeIndex { index: right, .. },
                ) => left == right,
                _ => left == right,
            })
}

pub(crate) fn storage_backs_view_parameter(
    collection: StructuralTypeId,
    path: &[StructuralPathSegment],
    parameter: &StructuralParameterDeclaration,
    structural_types: &StructuralTypeLookup<'_>,
) -> bool {
    if !terminal_semantics::view_descriptor_parameter(parameter, structural_types.declarations()) {
        return false;
    }
    let Some(declaration) = structural_types.get(parameter.structural_type).copied() else {
        return false;
    };
    let view_element = match &declaration.shape {
        StructuralTypeShape::ElementView { element, .. } => Some(*element),
        shape if shape.is_borrowed_byte_carrier() => None,
        StructuralTypeShape::Opaque
        | StructuralTypeShape::BorrowingOpaque { .. }
        | StructuralTypeShape::Reference { .. }
        | StructuralTypeShape::PrimitiveScalar(_)
        | StructuralTypeShape::ByteSequence(_)
        | StructuralTypeShape::Record { .. }
        | StructuralTypeShape::FixedArray { .. }
        | StructuralTypeShape::Sum { .. }
        | StructuralTypeShape::Mixed { .. }
        | StructuralTypeShape::TargetSum { .. }
        | StructuralTypeShape::AtomicCell(_)
        | StructuralTypeShape::TypeParameter => return false,
    };
    let element = view_element.or_else(|| {
        structural_types
            .leaf_types()
            .iter()
            .copied()
            .find_map(|declaration| {
                (declaration.scalar_restriction.is_none()
                    && matches!(declaration.shape,
                StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(integer))
                if Ok(integer) == IntegerType::new(IntegerSign::Unsigned, 8)))
                .then_some(declaration.id)
                .filter(|element| {
                    collection_backing(structural_types.declarations(), collection, *element)
                        .is_some()
                })
            })
    });
    let Some(element) = element else {
        return false;
    };
    let Some(backing) = terminal_semantics::collection_backing(
        structural_types.declarations(),
        collection,
        element,
    ) else {
        return false;
    };
    terminal_semantics::collection_view_descriptor(
        &declaration.shape,
        Some(backing.extent),
        terminal_psi::ElementViewRegion::WholeCollection,
        path,
        structural_types.get(element).copied(),
    )
    .is_some()
}

#[track_caller]
pub(crate) fn refusal(
    function: &optimization_unit::PsiOptimizationFunction,
    context: &impl std::fmt::Debug,
) -> LoweringError {
    if std::env::var_os("OMEGA_COMPILER_CHECK_SITES").is_some() {
        let site = std::panic::Location::caller();
        eprintln!(
            "descriptor lowering refusal {:?} at {}:{}: {context:?}",
            function.machine,
            site.file(),
            site.line()
        );
    }
    LoweringError::UnsupportedOperationInScalarFunction(function.machine)
}
