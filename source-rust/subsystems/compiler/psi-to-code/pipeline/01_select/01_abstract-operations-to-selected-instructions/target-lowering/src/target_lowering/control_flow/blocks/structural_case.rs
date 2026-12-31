// Lowers `StructuralCaseMembership` tag tests (`observe`) and `StructuralCase` terminators (`lower`), including pointer-chase slot spans, payload offsets, and per-case reference re-homing.

use super::aggregate_results::lookup_home_layout;
use super::terminator::plain_home_cleanup;
use super::{LiveDefinitions, RowSite};
use crate::target_lowering::LoweringError;
use crate::target_lowering::structural_layout::{
    RuntimeIndex, parameter_storage_shape, structural_shape,
};
use crate::target_lowering::structural_type_lookup::StructuralTypeLookup;
use abstract_operations::AbstractOperation;
use legalized_operations::structural_inputs::structural_reference_input::descriptor_source_geometry_at;
use semantic_vocabulary::{PlaceId, StructuralTypeId};
use target_operations::TargetUnitOperation;
use target_operations::{
    TargetControlCasePayload, TargetControlCaseSuccessor, TargetControlTerminator,
    TargetScalarBlockValue, TargetStructuralCaseSource, TargetStructuralParameter,
};
use terminal_psi::StructuralPathSegment;
use terminal_psi::{StructuralAccess, StructuralParameterDeclaration};

fn case_layout(
    structural_type: StructuralTypeId,
    types: &StructuralTypeLookup<'_>,
) -> Result<std::sync::Arc<calling_conventions::ConventionalSumLayout>, LoweringError> {
    let target_operations::TargetStructuralHomeLayout::Sum(layout) =
        lookup_home_layout(structural_type, types)?
    else {
        return Err(LoweringError::UnsupportedStructuralSum(structural_type));
    };
    Ok(layout)
}

pub(crate) fn observe(
    operation: &AbstractOperation,
    site: &mut RowSite<'_, '_>,
) -> Result<(), LoweringError> {
    let (function, types, live, operations, provenance) = site.parts();
    let AbstractOperation::StructuralCaseMembership {
        psi_operation,
        result,
        source,
        path,
        case,
    } = operation
    else {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    };
    let identity = live
        .structural_observation_type(function, *source)
        .ok_or(LoweringError::unsupported_control_flow(function.machine))?;
    let projection = case_projection(function, *source, identity, path, types)?;
    let identity = projection.selected;
    let invalid = || LoweringError::UnknownStructuralType(identity);
    let declaration = types.get(identity).ok_or_else(invalid)?;
    let cases = declaration.shape.sum_cases().ok_or_else(invalid)?;
    let layout = case_layout(identity, types)?;
    let tag_byte_size = u8::try_from(layout.tag_shape.byte_size).map_err(|_| invalid())?;
    let tag_byte_offset = projection
        .byte_offset
        .checked_add(layout.tag_byte_offset)
        .ok_or_else(invalid)?;
    let case_tag = cases
        .iter()
        .position(|candidate| candidate.id == *case)
        .and_then(|ordinal| layout.case_selector(ordinal))
        .ok_or_else(invalid)?;
    if !result.scalar_type.is_boolean() {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    let indices = super::scalar_sources::runtime_indices(
        projection.elements,
        function,
        &super::scalar_sources::ScalarSources::from(&*live),
        types,
    )?;
    super::primitive_storage::retain_result(*psi_operation, *result, live)?;
    operations.push(TargetUnitOperation::StructuralCaseMembership {
        psi_operation: *psi_operation,
        result: *result,
        source: *source,
        path: std::sync::Arc::from(path.as_slice()),
        tag_byte_offset,
        tag_byte_size,
        discriminant: layout.discriminant,
        case: *case,
        case_tag,
        indices: indices.into(),
        pointer_slots: projection.pointer_slots.into(),
    });
    provenance.operations.push(*psi_operation);
    Ok(())
}

pub(crate) fn parameter_root(
    prepared: &crate::target_lowering::function_signature::PreparedFunctionSignature,
    source: PlaceId,
) -> Option<&TargetStructuralParameter> {
    prepared
        .parameter(source)
        .filter(|parameter| parameter.access != StructuralAccess::WriteOnlyBorrow)
}

fn case_source(
    function: &optimization_unit::PsiOptimizationFunction,
    prepared: &crate::target_lowering::function_signature::PreparedFunctionSignature,
    live: &LiveDefinitions<'_>,
    structural_types: &StructuralTypeLookup<'_>,
    source: PlaceId,
) -> Result<TargetStructuralCaseSource, LoweringError> {
    if let Some(home) = live.structural_homes.get(&source) {
        return Ok(TargetStructuralCaseSource::Home(
            home.to_requirement(structural_types)?,
        ));
    }
    if live.address_joins.contains(source) || live.block_views.contains(source) {
        let parameter = function
            .block_structural_parameter(source)
            .ok_or(LoweringError::unsupported_control_flow(function.machine))?;
        let borrowed = matches!(
            parameter.access,
            terminal_psi::reading_borrow_pair_pattern!()
        );
        if !borrowed {
            return Err(LoweringError::unsupported_control_flow(function.machine));
        }
        let layout = case_parameter_layout(parameter, structural_types)?;
        return Ok(TargetStructuralCaseSource::BorrowedBlockParameter {
            parameter: parameter.clone(),
            layout,
        });
    }
    let parameter = parameter_root(prepared, source)
        .ok_or(LoweringError::unsupported_control_flow(function.machine))?;
    let declaration = function
        .structural_parameter(source)
        .ok_or(LoweringError::unsupported_control_flow(function.machine))?;
    let borrowed = matches!(
        declaration.access,
        terminal_psi::reading_borrow_pair_pattern!()
    );
    if (!borrowed && declaration.access != StructuralAccess::Owned)
        || parameter.access != declaration.access
        || parameter.multiplicity != declaration.multiplicity
        || parameter.structural_type != declaration.structural_type
    {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    let layout = case_parameter_layout(declaration, structural_types)?;
    if borrowed {
        if parameter.shape.class != calling_conventions::ValueClass::BorrowedReference {
            return Err(LoweringError::unsupported_control_flow(function.machine));
        }
        return Ok(TargetStructuralCaseSource::BorrowedParameter {
            parameter: parameter.clone(),
            layout,
        });
    }
    if layout.shape() != parameter.shape {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    Ok(TargetStructuralCaseSource::Parameter {
        parameter: parameter.clone(),
        layout,
    })
}

fn case_parameter_layout(
    parameter: &StructuralParameterDeclaration,
    types: &StructuralTypeLookup<'_>,
) -> Result<target_operations::TargetStructuralHomeLayout, LoweringError> {
    if types
        .get(parameter.structural_type)
        .is_some_and(|declaration| {
            calling_conventions::terminal_layout::borrowed_slice_element(
                &declaration.shape,
                parameter.access,
            )
            .is_some()
        })
    {
        return Ok(target_operations::TargetStructuralHomeLayout::Aggregate(
            parameter_storage_shape(parameter, types)?,
        ));
    }
    lookup_home_layout(parameter.structural_type, types)
}

struct CaseProjection {
    selected: StructuralTypeId,
    region_root: StructuralTypeId,
    region_element_end: Option<u32>,
    byte_offset: u32,
    elements: Vec<RuntimeIndex>,
    pointer_slots: Vec<target_operations::TargetCasePointerSlot>,
}

// Membership tests and dispatch must cross the same descriptors and consume
// the same index operands before reading the discriminant.
fn case_projection(
    function: &optimization_unit::PsiOptimizationFunction,
    source: PlaceId,
    identity: StructuralTypeId,
    path: &[StructuralPathSegment],
    types: &StructuralTypeLookup<'_>,
) -> Result<CaseProjection, LoweringError> {
    let invalid = || LoweringError::UnknownStructuralType(identity);
    let formal = function
        .structural_parameter(source)
        .or_else(|| function.block_structural_parameter(source));
    let projection = descriptor_source_geometry_at(identity, formal, path, types.projections())
        .filter(|projection| projection.readable)
        .ok_or_else(invalid)?;
    let pointer_slots = projection
        .pointer_slots
        .into_iter()
        .map(|slot| {
            if slot.scalar_descriptor {
                return Err(invalid());
            }
            Ok(target_operations::TargetCasePointerSlot {
                byte_offset: slot.byte_offset,
                index_start: u32::try_from(slot.indices.start).map_err(|_| invalid())?,
                index_end: u32::try_from(slot.indices.end).map_err(|_| invalid())?,
                scalar_descriptor: false,
            })
        })
        .collect::<Result<_, LoweringError>>()?;
    Ok(CaseProjection {
        selected: projection.selected,
        region_root: projection.region_root,
        region_element_end: projection.region_element_end,
        byte_offset: projection.byte_offset,
        elements: projection.elements,
        pointer_slots,
    })
}

pub(crate) fn lower(
    operation: &AbstractOperation,
    function: &optimization_unit::PsiOptimizationFunction,
    prepared: &crate::target_lowering::function_signature::PreparedFunctionSignature,
    live: &mut LiveDefinitions<'_>,
    structural_types: &StructuralTypeLookup<'_>,
    provenance: &mut crate::target_lowering::control_flow::row::ProvenanceBuilder,
) -> Result<TargetControlTerminator, LoweringError> {
    let AbstractOperation::StructuralCase {
        psi_block,
        source,
        path,
        cases,
    } = operation
    else {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    };
    let home = case_source(function, prepared, live, structural_types, *source)?;
    let CaseProjection {
        selected: selected_type,
        region_root,
        region_element_end,
        byte_offset,
        elements,
        pointer_slots,
    } = case_projection(
        function,
        *source,
        home.structural_type(),
        path,
        structural_types,
    )?;
    let indices = super::scalar_sources::runtime_indices(
        elements,
        function,
        &super::scalar_sources::ScalarSources::from(&*live),
        structural_types,
    )?;
    let declaration = structural_types
        .get(selected_type)
        .ok_or(LoweringError::unsupported_control_flow(function.machine))?;
    let Some(declared_cases) = declaration.shape.sum_cases() else {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    };
    let layout = case_layout(selected_type, structural_types)?;
    // Bound the sum by its enclosing storage. After crossing a slice,
    // that is the selected element, even if the descriptor is smaller.
    let region_byte_size = if let Some(end) = region_element_end {
        end
    } else if region_root == selected_type {
        layout.shape.byte_size
    } else {
        structural_shape(region_root, structural_types)?.byte_size
    };
    if byte_offset
        .checked_add(layout.shape.byte_size)
        .is_none_or(|end| end > region_byte_size)
    {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    if cases.len() != declared_cases.len() || cases.len() != layout.cases.len() {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    let mut lowered = Vec::with_capacity(cases.len());
    let all_cases_trivial = cases
        .iter()
        .all(|case| case.structural_bindings.is_empty() && case.cleanup_actions.is_empty());
    let mut reference_exits = if all_cases_trivial {
        Vec::new()
    } else {
        Vec::with_capacity(cases.len())
    };
    let mut fields = Vec::new();
    for (case_ordinal, (case, declared)) in cases.iter().zip(declared_cases).enumerate() {
        let target = function
            .block(case.target)
            .ok_or(LoweringError::unsupported_control_flow(function.machine))?;
        if case.case != declared.id
            || target.structural_parameters.len() != case.structural_bindings.len()
            || case.payloads.len() != target.parameters.len()
        {
            return Err(LoweringError::unsupported_control_flow(function.machine));
        }
        let structural_indices = if case.structural_bindings.is_empty() {
            std::sync::Arc::from([])
        } else {
            super::binding_indices(
                &case.structural_bindings,
                function,
                structural_types,
                prepared,
                live,
            )?
        };
        if !all_cases_trivial {
            if case.structural_bindings.is_empty() && case.cleanup_actions.is_empty() {
                reference_exits.push(live.reference_edge_exit(case.target));
            } else {
                let ((), exit) = live.with_edge_scope(case.target, |edge_live| {
                    super::transfers::re_home_bound_references(
                        function,
                        structural_types,
                        &case.structural_bindings,
                        &target.structural_parameters,
                        edge_live,
                    )?;
                    plain_home_cleanup(function, edge_live, structural_types, &case.cleanup_actions)
                })?;
                reference_exits.push(exit);
            }
        }
        let mut payloads = Vec::with_capacity(case.payloads.len());
        if case.payloads.is_empty() {
            let non_erased_count = declared
                .fields
                .iter()
                .filter(|field| !field.relevance.is_erased())
                .count();
            if non_erased_count != layout.cases[case_ordinal].fields.len() {
                return Err(LoweringError::unsupported_control_flow(function.machine));
            }
        } else {
            fields.clear();
            fields.extend(
                declared
                    .fields
                    .iter()
                    .filter(|field| !field.relevance.is_erased()),
            );
            if fields.len() != layout.cases[case_ordinal].fields.len() {
                return Err(LoweringError::unsupported_control_flow(function.machine));
            }
            for (payload, parameter) in case.payloads.iter().zip(&target.parameters) {
                let field_ordinal = fields
                    .iter()
                    .position(|field| field.id == payload.field)
                    .ok_or(LoweringError::unsupported_control_flow(function.machine))?;
                let field = fields[field_ordinal];
                let shape = crate::target_lowering::scalar_abi::fixed_native_scalar_shape(
                    payload.scalar_type,
                )
                .or_else(|| {
                    match semantic_vocabulary::ClosedScalarType::try_from(payload.scalar_type)
                        .ok()?
                    {
                        semantic_vocabulary::ClosedScalarType::Integer(integer)
                            if (integer.bits() <= 64 || integer.bits() == 128)
                                && integer.carrier()
                                    == semantic_vocabulary::IntegerCarrier::Fixed =>
                        {
                            Some(calling_conventions::ValueShape::field_integer(integer))
                        }
                        semantic_vocabulary::ClosedScalarType::UnsizedBoolean
                        | semantic_vocabulary::ClosedScalarType::BooleanBits(_)
                        | semantic_vocabulary::ClosedScalarType::Integer(_)
                        | semantic_vocabulary::ClosedScalarType::IeeeFloat(_)
                        | semantic_vocabulary::ClosedScalarType::Callable(_) => None,
                    }
                })
                .ok_or(LoweringError::unsupported_control_flow(function.machine))?;
                let field_layout = layout.cases[case_ordinal].fields[field_ordinal];
                if field.field_type.scalar_type() != Some(payload.scalar_type)
                    || field_layout.shape != shape
                    || parameter.value != payload.parameter
                    || parameter.scalar_type != payload.scalar_type
                {
                    return Err(LoweringError::unsupported_control_flow(function.machine));
                }
                payloads.push(TargetControlCasePayload {
                    field: payload.field,
                    field_byte_offset: byte_offset
                        .checked_add(field_layout.byte_offset)
                        .ok_or(LoweringError::unsupported_control_flow(function.machine))?,
                    parameter: TargetScalarBlockValue {
                        block: target.id,
                        value: parameter.value,
                        scalar_type: parameter.scalar_type,
                    },
                });
            }
        }
        lowered.push(TargetControlCaseSuccessor {
            psi_edge: case.psi_edge,
            case: case.case,
            case_tag: layout
                .case_selector(case_ordinal)
                .ok_or(LoweringError::unsupported_control_flow(function.machine))?,
            target: case.target,
            payloads: payloads.into(),
            structural_bindings: std::sync::Arc::from(case.structural_bindings.as_slice()),
            structural_indices,
            work: std::sync::Arc::from([]),
            cleanup_actions: std::sync::Arc::from(case.cleanup_actions.as_slice()),
        });
    }
    if !all_cases_trivial {
        live.finish_reference_edges(reference_exits);
    }
    provenance
        .edges
        .extend(cases.iter().map(|case| case.psi_edge));
    Ok(TargetControlTerminator::StructuralCase {
        psi_block: *psi_block,
        source: home,
        path: std::sync::Arc::from(path.as_slice()),
        indices: indices.into(),
        byte_offset,
        layout,
        pointer_slots: pointer_slots.into(),
        region_byte_size,
        cases: lowered.into(),
    })
}
