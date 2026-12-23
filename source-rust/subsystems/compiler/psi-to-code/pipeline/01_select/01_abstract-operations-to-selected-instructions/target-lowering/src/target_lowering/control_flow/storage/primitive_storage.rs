// Lowers primitive local establishment and stores, scalar and byte-sequence
// field reads, and storage-location observations.

use super::{LiveDefinitions, RowSite};
use crate::target_lowering::LoweringError;
use crate::target_lowering::function_signature::PreparedFunctionSignature;
use crate::target_lowering::structural_layout::primitive_read_projection;
use crate::target_lowering::unit::known_integers::insert_scalar_home;
use abstract_operations::AbstractOperation;
use calling_conventions::ValueShape;
use calling_conventions::terminal_layout::StructuralLayouts;
use semantic_vocabulary::{IntegerSign, IntegerType, OperationId, ScalarType, StructuralTypeId};
use target_operations::{TargetStructuralHomeLayout, TargetStructuralHomeRequirement};
use target_operations::{TargetUnitOperation, TargetUnitScalarHomeRequirement};
use terminal_psi::{
    StructuralAccess, StructuralFieldType, StructuralMultiplicity, StructuralTypeShape,
};
use terminal_semantics::observed_field_declaration;
use terminal_semantics::projected_field_declaration;

pub(crate) fn is_primitive_reference(
    parameter: &terminal_psi::StructuralParameterDeclaration,
    types: &StructuralLayouts<'_>,
) -> bool {
    parameter.qualifications.is_empty()
        && parameter.projected_qualifications.is_empty()
        && is_primitive_referent(parameter, types)
}

/// A borrowed formal whose referent is one native primitive scalar, whatever
/// domains it names. Domains are checked memberships with no representation,
/// so a qualified formal still lends the scalar's own storage.
pub(crate) fn is_primitive_referent(
    parameter: &terminal_psi::StructuralParameterDeclaration,
    types: &StructuralLayouts<'_>,
) -> bool {
    parameter.multiplicity == StructuralMultiplicity::Unrestricted
        && parameter.access != StructuralAccess::Owned
        && types
            .get(parameter.structural_type)
            .is_some_and(|declaration| {
                matches!(declaration.shape, StructuralTypeShape::PrimitiveScalar(scalar)
            if native_shape(scalar).is_some())
            })
}

pub(crate) fn shape(
    scalar: abstract_operations::AbstractResult,
) -> Result<ValueShape, LoweringError> {
    native_shape(scalar.scalar_type).ok_or(LoweringError::ValueTypeMismatch(scalar.value))
}

pub(crate) fn native_shape(scalar: ScalarType) -> Option<ValueShape> {
    // A local occupies its full memory layout, including multiword integers.
    calling_conventions::terminal_layout::scalar_shape(scalar).ok()
}

fn unsigned(
    function: &optimization_unit::PsiOptimizationFunction,
    bits: u16,
) -> Result<ScalarType, LoweringError> {
    Ok(ScalarType::Integer(
        IntegerType::new(IntegerSign::Unsigned, bits)
            .map_err(|_| LoweringError::unsupported_control_flow(function.machine))?,
    ))
}

pub(crate) fn byte_field_observation(
    function: &optimization_unit::PsiOptimizationFunction,
    types: &crate::target_lowering::structural_type_lookup::StructuralTypeLookup<'_>,
    prepared: &PreparedFunctionSignature,
    live: &LiveDefinitions,
    source: semantic_vocabulary::PlaceId,
    path: &[terminal_psi::StructuralPathSegment],
    field: semantic_vocabulary::StructuralFieldId,
    observation: terminal_semantics::SequenceFieldObservation,
) -> Result<terminal_psi::StructuralArgument, LoweringError> {
    let (structural_type, access) = field_root(function, types, prepared, live, source)?;
    let selected = projected_field_declaration(types.declarations(), structural_type, path, field)
        .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
    if !terminal_semantics::sequence_field_allows_observation(
        types.declarations(),
        &selected.field_type,
        observation,
    ) {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    Ok(terminal_psi::StructuralArgument {
        place: source,
        access,
        path: path.to_vec(),
    })
}

pub(crate) fn field_root(
    function: &optimization_unit::PsiOptimizationFunction,
    types: &crate::target_lowering::structural_type_lookup::StructuralTypeLookup<'_>,
    prepared: &PreparedFunctionSignature,
    live: &LiveDefinitions,
    place: semantic_vocabulary::PlaceId,
) -> Result<(StructuralTypeId, StructuralAccess), LoweringError> {
    let structural_type = live
        .views
        .get(&place)
        .map(|(_, identity)| *identity)
        .or_else(|| {
            live.structural_homes
                .get(&place)
                .map(|home| home.structural_type())
        })
        .or_else(|| {
            function
                .arrival_parameter(place)
                .map(|parameter| parameter.structural_type)
        })
        .ok_or(LoweringError::unsupported_control_flow(function.machine))?;
    if matches!(
        types
            .get(structural_type)
            .map(|declaration| &declaration.shape),
        Some(StructuralTypeShape::ElementView { .. })
    ) {
        let values = super::observations::scalar_values(live, &prepared.scalar_parameters, types)?;
        let (_, resolved_type, access) =
            crate::target_lowering::scalar::element_views::resolve_element_view(
                function,
                types,
                &prepared.parameters,
                live.element_view_backings(),
                &values,
                &live.lengths,
                place,
                &mut Vec::new(),
            )?;
        if resolved_type != structural_type {
            return Err(LoweringError::unsupported_control_flow(function.machine));
        }
        return Ok((structural_type, access));
    }
    if live.structural_homes.contains_key(&place) {
        return Ok((structural_type, StructuralAccess::Owned));
    }
    let parameter = function
        .arrival_parameter(place)
        .ok_or(LoweringError::unsupported_control_flow(function.machine))?;
    Ok((structural_type, parameter.access))
}

pub(crate) fn field_indices(
    function: &optimization_unit::PsiOptimizationFunction,
    types: &crate::target_lowering::structural_type_lookup::StructuralTypeLookup<'_>,
    prepared: &PreparedFunctionSignature,
    live: &LiveDefinitions,
    argument: &terminal_psi::StructuralArgument,
) -> Result<Vec<target_operations::TargetStructuralRuntimeIndex>, LoweringError> {
    let (root, _) = field_root(function, types, prepared, live, argument.place)?;
    let carrier_path = match argument.path.split_last() {
        Some((terminal_psi::StructuralPathSegment::Case(_), prefix)) => prefix,
        _ => &argument.path,
    };
    let runs = crate::target_lowering::structural_layout::reference_formation_indices(
        root,
        function.arrival_parameter(argument.place),
        carrier_path,
        types,
    )?;
    super::scalar_sources::runtime_indices(
        runs,
        function,
        &super::scalar_sources::ScalarSources::from(live),
        types,
    )
}

pub(crate) fn retain_result(
    operation: OperationId,
    result: abstract_operations::AbstractResult,
    live: &mut LiveDefinitions,
) -> Result<TargetUnitScalarHomeRequirement, LoweringError> {
    let home = TargetUnitScalarHomeRequirement {
        defining_operation: operation,
        source_value: result.value,
        scalar_type: result.scalar_type,
        shape: ValueShape::for_internal_scalar(result.scalar_type)
            .ok_or(LoweringError::ValueTypeMismatch(result.value))?,
    };
    insert_scalar_home(&mut live.integers, &mut live.scalar_homes, home)?;
    Ok(home)
}

pub(crate) fn lower(
    operation: &AbstractOperation,
    site: &mut RowSite<'_>,
    prepared: &PreparedFunctionSignature,
) -> Result<(), LoweringError> {
    let (function, types, live, operations, provenance) = site.parts();
    let scalar_matches = |identity, scalar_type| {
        types.get(identity).is_some_and(|declaration|
        matches!(declaration.shape, StructuralTypeShape::PrimitiveScalar(expected) if expected == scalar_type))
    };
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 100+ variant operation catalog"
    )]
    let (identity, lowered) = match operation {
        AbstractOperation::StructuralByteSequenceFieldLength {
            psi_operation,
            result,
            source,
            path,
            field,
        } => {
            if result.scalar_type != unsigned(function, 64)? {
                return Err(LoweringError::unsupported_control_flow(function.machine));
            }
            let source = byte_field_observation(
                function,
                types,
                prepared,
                live,
                *source,
                path,
                *field,
                terminal_semantics::SequenceFieldObservation::Length,
            )?;
            let indices = field_indices(function, types, prepared, live, &source)?;
            retain_result(*psi_operation, *result, live)?;
            (
                *psi_operation,
                TargetUnitOperation::StructuralByteSequenceFieldLength {
                    psi_operation: *psi_operation,
                    result: *result,
                    source,
                    field: *field,
                    indices,
                },
            )
        }
        AbstractOperation::StructuralByteSequenceFieldRead {
            psi_operation,
            result,
            source,
            path,
            field,
            index,
            length,
            obligation,
        } => {
            let argument = byte_field_observation(
                function,
                types,
                prepared,
                live,
                *source,
                path,
                *field,
                terminal_semantics::SequenceFieldObservation::Contents,
            )?;
            if argument.access == StructuralAccess::WriteOnlyBorrow
            || result.scalar_type != unsigned(function, 8)?
            || !function.operations().any(|operation| matches!(operation,
                AbstractOperation::StructuralByteSequenceFieldLength { source: measured, path: measured_path, field: measured_field, result: measured_result, .. }
                if measured == source && terminal_semantics::structural_paths_select_same_location(measured_path, path) && measured_field == field && measured_result.value == *length))
        {
            return Err(LoweringError::unsupported_control_flow(function.machine));
        }
            let index_value = *live
                .integers
                .get(index)
                .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
            let length_value = live
                .integers
                .get(length)
                .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
            if ScalarType::Integer(index_value.scalar_type()) != unsigned(function, 64)?
                || ScalarType::Integer(length_value.scalar_type()) != unsigned(function, 64)?
            {
                return Err(LoweringError::unsupported_control_flow(function.machine));
            }
            let indices = field_indices(function, types, prepared, live, &argument)?;
            retain_result(*psi_operation, *result, live)?;
            (
                *psi_operation,
                TargetUnitOperation::StructuralByteSequenceFieldRead {
                    psi_operation: *psi_operation,
                    result: *result,
                    source: argument,
                    field: *field,
                    indices,
                    index: index_value.into_target_source(*index),
                    length: *length,
                    obligation: *obligation,
                },
            )
        }
        AbstractOperation::StructuralScalarFieldRead {
            psi_operation,
            result,
            source,
            path,
            field,
        } => {
            let (psi_operation, result, place, field) = (*psi_operation, *result, *source, *field);
            let mut through_reference = false;
            let (structural_type, access) =
                if let Some((_, structural_type)) = live.views.get(&place) {
                    (*structural_type, StructuralAccess::SharedBorrow)
                } else if let Some(descriptor) =
                    live.references
                        .get(&(place, Vec::new()))
                        .and_then(|descriptor| {
                            match types
                                .get(descriptor.carrier_type)
                                .map(|declaration| &declaration.shape)
                            {
                                Some(StructuralTypeShape::Reference {
                                    access: terminal_psi::reading_borrow_pair_pattern!(),
                                    ..
                                }) => Some(descriptor),
                                _ => None,
                            }
                        })
                {
                    let (referent, access) = match types
                        .get(descriptor.carrier_type)
                        .map(|declaration| &declaration.shape)
                    {
                        Some(StructuralTypeShape::Reference { referent, access }) => {
                            (*referent, *access)
                        }
                        _ => return Err(LoweringError::unsupported_control_flow(function.machine)),
                    };
                    let home = live
                        .structural_homes
                        .get(&place)
                        .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
                    if descriptor.carrier_type != home.structural_type()
                        || descriptor.referent != referent
                        || home.has_claims()
                        || home.multiplicity() == StructuralMultiplicity::Linear
                        || !home.qualifications().is_empty()
                        || !home.projected_qualifications().is_empty()
                    {
                        return Err(LoweringError::unsupported_control_flow(function.machine));
                    }
                    through_reference = true;
                    (referent, access)
                } else if let Some(home) = live.structural_homes.get(&place) {
                    (home.structural_type(), StructuralAccess::Owned)
                } else {
                    let source = function
                        .structural_parameters
                        .iter()
                        .chain(
                            function
                                .block_structural_parameters()
                                .filter(|parameter| live.address_joins.contains(parameter.place)),
                        )
                        .find(|parameter| parameter.place == place)
                        .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
                    if !matches!(
                        source.access,
                        StructuralAccess::Owned | terminal_psi::borrowed_access_pair_pattern!()
                    ) {
                        return Err(LoweringError::unsupported_control_flow(function.machine));
                    }
                    (source.structural_type, source.access)
                };
            let access = terminal_semantics::observed_field_backing_access(
                types.declarations(),
                structural_type,
                path,
                access,
            )
            .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
            let declaration =
                observed_field_declaration(types.declarations(), structural_type, path, field)
                    .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
            // Reading an atomic field non-atomically is only sound when we hold
            // exclusive access (owned or mutable borrow); shared borrows must
            // go through explicit atomic access operations.
            if matches!(
                declaration.field_type,
                StructuralFieldType::Atomic(_) | StructuralFieldType::AtomicBoundedInteger(_)
            ) && !matches!(access, terminal_psi::mutating_access_pair_pattern!())
            {
                return Err(LoweringError::unsupported_control_flow(function.machine));
            }
            if declaration.field_type.scalar_type() != Some(result.scalar_type) {
                return Err(LoweringError::unsupported_control_flow(function.machine));
            }
            let (carrier_path, case) = match path.split_last() {
                Some((semantic_vocabulary::CanonicalStructuralPathSegment::Case(case), prefix)) => {
                    (prefix, Some(*case))
                }
                _ => (path.as_slice(), None),
            };
            let runtime_path = terminal_semantics::canonical_structural_storage_path(
                types.declarations(),
                structural_type,
                carrier_path,
            )
            .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
            let runtime_path = if through_reference {
                std::iter::once(terminal_psi::StructuralPathSegment::Referent)
                    .chain(runtime_path)
                    .collect()
            } else {
                runtime_path
            };
            retain_result(psi_operation, result, live)?;
            (
                psi_operation,
                TargetUnitOperation::StructuralScalarFieldRead {
                    psi_operation,
                    result,
                    source: terminal_psi::StructuralArgument {
                        place,
                        access,
                        path: runtime_path,
                    },
                    case,
                    field,
                },
            )
        }
        AbstractOperation::EstablishPrimitiveLocal {
            psi_operation,
            result,
            value,
            ..
        } => {
            if result.multiplicity != terminal_psi::StructuralMultiplicity::Unrestricted
                || !result.projected_qualifications.is_empty()
                || !result.claims.is_empty()
                || !result.qualification_establishments.is_empty()
                || !scalar_matches(result.structural_type, value.scalar_type)
                || super::scalar_sources::source(value.value, function, live)?.scalar_type()
                    != value.scalar_type
            {
                return Err(LoweringError::unsupported_control_flow(function.machine));
            }
            let shape = shape(*value)?;
            if live
                .structural_homes
                .insert(
                    result.place,
                    std::sync::Arc::new(TargetStructuralHomeRequirement {
                        origin: target_operations::TargetStructuralHomeOrigin::OperationResult {
                            operation: *psi_operation,
                            result: result.clone(),
                        },
                        layout: TargetStructuralHomeLayout::Aggregate(shape),
                    }),
                )
                .is_some()
            {
                return Err(LoweringError::unsupported_control_flow(function.machine));
            }
            (
                *psi_operation,
                TargetUnitOperation::EstablishPrimitiveLocal {
                    psi_operation: *psi_operation,
                    result: result.clone(),
                    value: *value,
                    shape,
                },
            )
        }
        AbstractOperation::PrimitiveLocalStore {
            psi_operation,
            destination,
            value,
        } => {
            let home = live
                .structural_homes
                .get(destination)
                .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
            if !scalar_matches(home.structural_type(), value.scalar_type)
                || super::scalar_sources::source(value.value, function, live)?.scalar_type()
                    != value.scalar_type
            {
                return Err(LoweringError::unsupported_control_flow(function.machine));
            }
            (
                *psi_operation,
                TargetUnitOperation::PrimitiveLocalStore {
                    psi_operation: *psi_operation,
                    destination: *destination,
                    value: *value,
                },
            )
        }
        AbstractOperation::ObserveStorageLocation {
            query,
            psi_operation,
            result,
            source,
            path,
        } => {
            let formal = function.arrival_parameter(*source);
            let identity = live
                .structural_homes
                .get(source)
                .map(|home| home.structural_type())
                .or_else(|| live.views.get(source).map(|(_, identity)| *identity))
                .or_else(|| formal.map(|parameter| parameter.structural_type))
                .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
            let runs = crate::target_lowering::structural_layout::storage_address_indices(
                identity, formal, path, types,
            )?;
            let indices = super::scalar_sources::runtime_indices(
                runs,
                function,
                &super::scalar_sources::ScalarSources::from(&*live),
                types,
            )?;
            retain_result(*psi_operation, *result, live)?;
            (
                *psi_operation,
                TargetUnitOperation::ObserveStorageLocation {
                    query: *query,
                    psi_operation: *psi_operation,
                    result: *result,
                    source: *source,
                    path: path.clone(),
                    indices,
                },
            )
        }
        AbstractOperation::PrimitiveScalarRead {
            storage_scalar,
            psi_operation,
            result,
            source,
            path,
        } => {
            let identity = if let Some(home) = live.structural_homes.get(source) {
                home.structural_type()
            } else {
                function
                    .structural_parameters
                    .iter()
                    .chain(function.block_structural_parameters().filter(|parameter| {
                        live.address_joins.contains(parameter.place)
                            || live.block_views.contains(parameter.place)
                    }))
                    .find(|parameter| {
                        parameter.place == *source
                            && (matches!(
                                parameter.access,
                                terminal_psi::reading_borrow_pair_pattern!()
                            ) || parameter.access == StructuralAccess::Owned)
                    })
                    .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?
                    .structural_type
            };
            let projection = primitive_read_projection(identity, path, types)
                .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
            if projection.scalar != *storage_scalar {
                return Err(LoweringError::unsupported_control_flow(function.machine));
            }
            let runs = projection.selector_runs();
            let indices = super::scalar_sources::runtime_indices(
                runs,
                function,
                &super::scalar_sources::ScalarSources::from(&*live),
                types,
            )?;
            retain_result(*psi_operation, *result, live)?;
            (
                *psi_operation,
                TargetUnitOperation::PrimitiveScalarRead {
                    storage_scalar: *storage_scalar,
                    psi_operation: *psi_operation,
                    result: *result,
                    source: *source,
                    path: path.clone(),
                    indices,
                },
            )
        }
        _ => return Err(LoweringError::unsupported_control_flow(function.machine)),
    };
    operations.push(lowered);
    provenance.operations.push(identity);
    Ok(())
}
