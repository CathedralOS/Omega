// Lowers `StructuralCaseMembership` tag tests (`observe`) and `StructuralCase` terminators (`lower`), including pointer-chase slot spans, payload offsets, and per-case reference re-homing.

use super::aggregate_results::value_home_layout;
use super::terminator::plain_home_cleanup;
use super::{LiveDefinitions, RowSite};
use crate::target_lowering::LoweringError;
use crate::target_lowering::structural_layout::reference_projection_regions;
use crate::target_lowering::structural_type_lookup::StructuralTypeLookup;
use abstract_operations::{AbstractFunction, AbstractOperation};
use legalized_operations::structural_inputs::structural_reference_input::descriptor_source_geometry_at;
use semantic_vocabulary::{PlaceId, ScalarType, StructuralTypeId};
use target_operations::{
    TargetControlCasePayload, TargetControlCaseSuccessor, TargetControlTerminator,
    TargetScalarBlockValue, TargetStructuralCaseSource, TargetStructuralParameter,
};
use target_operations::{TargetUnitOperation, TerminalPsiProvenance};
use terminal_psi::StructuralAccess;
use terminal_psi::StructuralPathSegment;

pub(crate) fn observe(
    operation: &AbstractOperation,
    site: &mut RowSite<'_>,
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
    let (tag_byte_offset, tag_byte_size, discriminant, case_tag, runs, pointer_slots) =
        case_projection(
            identity,
            function
                .structural_parameter(*source)
                .or_else(|| function.block_structural_parameter(*source)),
            path,
            *case,
            types,
        )?;
    if result.scalar_type != ScalarType::Boolean {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    let indices = super::scalar_sources::runtime_indices(
        runs,
        function,
        &super::scalar_sources::ScalarSources::from(&*live),
        types,
    )?;
    super::primitive_storage::retain_result(*psi_operation, *result, live)?;
    operations.push(TargetUnitOperation::StructuralCaseMembership {
        psi_operation: *psi_operation,
        result: *result,
        source: *source,
        path: path.clone(),
        tag_byte_offset,
        tag_byte_size,
        discriminant,
        case: *case,
        case_tag,
        indices,
        pointer_slots,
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
    function: &AbstractFunction,
    prepared: &crate::target_lowering::function_signature::PreparedFunctionSignature,
    live: &LiveDefinitions,
    structural_types: &StructuralTypeLookup<'_>,
    source: PlaceId,
) -> Result<TargetStructuralCaseSource, LoweringError> {
    if let Some(home) = live.structural_homes.get(&source) {
        return Ok(TargetStructuralCaseSource::Home(home.clone()));
    }
    if let Some(parameter) = super::transfers::address_parameter(function, live, source) {
        let borrowed = matches!(
            parameter.access,
            terminal_psi::reading_borrow_pair_pattern!()
        );
        if !borrowed {
            return Err(LoweringError::unsupported_control_flow(function.machine));
        }
        let layout = value_home_layout(parameter.structural_type, structural_types)?;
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
    let layout =
        super::aggregate_results::value_home_layout(parameter.structural_type, structural_types)?;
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

fn case_projection(
    identity: StructuralTypeId,
    formal: Option<&terminal_psi::StructuralParameterDeclaration>,
    path: &[StructuralPathSegment],
    case: semantic_vocabulary::StructuralCaseId,
    types: &StructuralTypeLookup<'_>,
) -> Result<
    (
        u32,
        u8,
        calling_conventions::SumDiscriminantEncoding,
        u64,
        Vec<crate::target_lowering::structural_layout::RuntimeIndex>,
        Vec<target_operations::TargetCasePointerSlot>,
    ),
    LoweringError,
> {
    let invalid = || LoweringError::UnknownStructuralType(identity);
    let projection = descriptor_source_geometry_at(identity, formal, path, &types.projections)
        .ok_or_else(invalid)?;
    if !projection.readable {
        return Err(invalid());
    }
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
    let identity = projection.selected;
    let declaration = types.get(identity).ok_or_else(invalid)?;
    let Some(cases) = declaration.shape.sum_cases() else {
        return Err(invalid());
    };
    let layout = crate::target_lowering::structural_layout::structural_sum_layout(identity, types)?;
    let tag_byte_size = u8::try_from(layout.tag_shape.byte_size).map_err(|_| invalid())?;
    let tag_byte_offset = projection
        .byte_offset
        .checked_add(layout.tag_byte_offset)
        .ok_or_else(invalid)?;
    let case_tag = cases
        .iter()
        .position(|candidate| candidate.id == case)
        .and_then(|ordinal| layout.case_selector(ordinal))
        .ok_or_else(invalid)?;
    Ok((
        tag_byte_offset,
        tag_byte_size,
        layout.discriminant,
        case_tag,
        projection.elements,
        pointer_slots,
    ))
}

fn prepared_pointer_slots(
    slots: &[crate::target_lowering::structural_layout::StorageProjection],
) -> Option<Vec<target_operations::TargetCasePointerSlot>> {
    let mut end = 0u32;
    let mut prepared = Vec::with_capacity(slots.len());
    for slot in slots {
        if slot.scalar_descriptor {
            return None;
        }
        let start = end;
        let count = u32::try_from(slot.indices.len()).ok()?;
        end = start.checked_add(count)?;
        prepared.push(target_operations::TargetCasePointerSlot {
            byte_offset: slot.byte_offset,
            index_start: start,
            index_end: end,
            scalar_descriptor: false,
        });
    }
    Some(prepared)
}

pub(crate) fn lower(
    operation: &AbstractOperation,
    function: &AbstractFunction,
    prepared: &crate::target_lowering::function_signature::PreparedFunctionSignature,
    live: &mut LiveDefinitions,
    structural_types: &StructuralTypeLookup<'_>,
    provenance: &mut TerminalPsiProvenance,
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
    let regions = reference_projection_regions(home.structural_type(), path, structural_types)
        .ok_or(LoweringError::unsupported_control_flow(function.machine))?;
    if !regions.readable {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    let pointer_slots = prepared_pointer_slots(&regions.pointer_slots)
        .ok_or(LoweringError::unsupported_control_flow(function.machine))?;
    let (selected_type, _, byte_offset, leaf_indices) =
        crate::target_lowering::structural_layout::runtime_projection(
            regions.root,
            regions.path,
            structural_types,
        )?;
    let region_root = regions.root;
    let indices = super::scalar_sources::runtime_indices(
        regions.selector_runs(leaf_indices),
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
    let layout = crate::target_lowering::structural_layout::structural_sum_layout(
        selected_type,
        structural_types,
    )?;
    // The chase addresses `regions.root`. That is the sum itself only
    // when the path never leaves the sum's own storage. A pointer chase
    // or a sum stored in a larger record addresses the outer region,
    // and the target row has to carry that size: selection no longer
    // walks the type to recover it.
    let region_byte_size = if pointer_slots.is_empty() && region_root == selected_type {
        layout.shape.byte_size
    } else {
        crate::target_lowering::structural_layout::structural_shape(region_root, structural_types)?
            .byte_size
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
            Vec::new()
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
                        semantic_vocabulary::ClosedScalarType::Boolean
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
                        block: target.block,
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
            payloads,
            structural_bindings: case.structural_bindings.clone(),
            structural_indices,
            work: Vec::new(),
            cleanup_actions: case.cleanup_actions.clone(),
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
        path: path.clone(),
        indices,
        byte_offset,
        layout,
        pointer_slots,
        region_byte_size,
        cases: lowered,
    })
}
