// Validates owned structural value inputs and builds or publishes
// `TargetStructuralHomeRequirement` layouts (`Aggregate` or `Sum`) for
// operation results and owned block parameters.

use crate::target_lowering::LoweringError;
use crate::target_lowering::structural_layout::structural_sum_layout;
use crate::target_lowering::structural_type_lookup::StructuralTypeLookup;
use calling_conventions::terminal_layout::StructuralLayouts;
use semantic_vocabulary::{OperationId, StructuralTypeId};
use target_operations::{TargetStructuralHomeLayout, TargetStructuralHomeRequirement};
use terminal_semantics::canonical_static_projection;

pub(crate) fn value_input(
    function: &abstract_operations::AbstractFunction,
    types: &StructuralTypeLookup<'_>,
    live: &super::LiveDefinitions,
    argument: &terminal_psi::StructuralArgument,
) -> Result<(StructuralTypeId, terminal_psi::StructuralMultiplicity), LoweringError> {
    let invalid = |reason| LoweringError::InvalidStructuralValueInput {
        machine: function.machine,
        place: argument.place,
        reason,
    };
    if argument.access != terminal_psi::StructuralAccess::Owned {
        return Err(invalid(
            "a value input must transfer or copy its descriptor, not borrow it",
        ));
    }
    let (root, multiplicity) = if let Some(home) = live.structural_homes.get(&argument.place) {
        if home.access() != terminal_psi::StructuralAccess::Owned {
            return Err(invalid("the live home does not own the selected value"));
        }
        (home.structural_type(), home.multiplicity())
    } else if live.views.contains_key(&argument.place) {
        let (structural_type, multiplicity, _) = live
            .element_view_backings()
            .view_declaration(function, argument.place)
            .map_err(invalid)?;
        (structural_type, multiplicity)
    } else {
        let parameter = function.arrival_parameter(argument.place).ok_or_else(|| {
            invalid("the value has no live home, descriptor or arrival declaration")
        })?;
        if parameter.access != terminal_psi::StructuralAccess::Owned
            && (!argument.path.is_empty()
                || !structural_storage_queries::address_joins::is_descriptor_join(
                    parameter,
                    |identity| types.get(identity).copied(),
                )
                || live.structural_observation_type(function, argument.place)
                    != Some(parameter.structural_type))
        {
            return Err(invalid(
                "a borrowed arrival can supply only its live whole view descriptor",
            ));
        }
        (parameter.structural_type, parameter.multiplicity)
    };
    let selected = canonical_static_projection(types.declarations(), root, &argument.path)
        .map(|(_, declaration)| declaration.id)
        .ok_or_else(|| invalid("the value projection does not select a declared owned child"))?;
    Ok((selected, multiplicity))
}

fn sum_layout(
    structural_type: StructuralTypeId,
    types: &StructuralLayouts<'_>,
) -> Result<calling_conventions::ConventionalSumLayout, LoweringError> {
    let invalid = || LoweringError::UnsupportedStructuralSum(structural_type);
    let declaration = types.get(structural_type).ok_or_else(invalid)?;
    if !matches!(
        declaration.shape,
        terminal_psi::sum_or_mixed_shape_pattern!()
    ) {
        return Err(invalid());
    }
    structural_sum_layout(structural_type, types)
}

pub(crate) fn block_home(
    block: semantic_vocabulary::BlockId,
    declaration: &terminal_psi::StructuralParameterDeclaration,
    types: &StructuralTypeLookup<'_>,
) -> Result<TargetStructuralHomeRequirement, LoweringError> {
    if !super::owned_arguments::is_owned_parameter(declaration, types) {
        return Err(LoweringError::UnsupportedStructuralSum(
            declaration.structural_type,
        ));
    }
    let result = terminal_psi::StructuralResultDeclaration {
        reference_sources: Vec::new(),
        place: declaration.place,
        structural_type: declaration.structural_type,
        multiplicity: declaration.multiplicity,
        qualifications: declaration.qualifications.clone(),
        projected_qualifications: declaration.projected_qualifications.clone(),
    };
    Ok(TargetStructuralHomeRequirement {
        origin: target_operations::TargetStructuralHomeOrigin::BlockParameter {
            block,
            declaration: declaration.clone(),
        },
        layout: result_home_layout(&result, types)?,
    })
}

pub(crate) fn result_home_layout(
    result: &terminal_psi::StructuralResultDeclaration,
    types: &StructuralTypeLookup<'_>,
) -> Result<TargetStructuralHomeLayout, LoweringError> {
    value_home_layout(result.structural_type, types)
}

pub(crate) fn value_home_layout(
    structural_type: StructuralTypeId,
    types: &StructuralLayouts<'_>,
) -> Result<TargetStructuralHomeLayout, LoweringError> {
    let declaration = types
        .get(structural_type)
        .ok_or(LoweringError::UnknownStructuralType(structural_type))?;
    if matches!(
        declaration.shape,
        terminal_psi::sum_or_mixed_shape_pattern!()
    ) {
        return Ok(TargetStructuralHomeLayout::Sum(sum_layout(
            structural_type,
            types,
        )?));
    }
    Ok(TargetStructuralHomeLayout::Aggregate(
        crate::target_lowering::structural_layout::structural_shape(structural_type, types)?,
    ))
}

pub(crate) fn home(
    operation: OperationId,
    result: &terminal_psi::StructuralOperationResult,
    types: &StructuralTypeLookup<'_>,
) -> Result<TargetStructuralHomeRequirement, LoweringError> {
    let declaration = terminal_psi::StructuralResultDeclaration {
        reference_sources: Vec::new(),
        place: result.place,
        structural_type: result.structural_type,
        multiplicity: result.multiplicity,
        qualifications: result.qualifications.clone(),
        projected_qualifications: result.projected_qualifications.clone(),
    };
    Ok(TargetStructuralHomeRequirement {
        origin: target_operations::TargetStructuralHomeOrigin::OperationResult {
            operation,
            result: result.clone(),
        },
        layout: result_home_layout(&declaration, types)?,
    })
}

pub(crate) fn publish_home(
    live: &mut super::LiveDefinitions,
    operation_id: OperationId,
    result: &terminal_psi::StructuralOperationResult,
    types: &StructuralTypeLookup<'_>,
) -> Result<Option<TargetStructuralHomeRequirement>, LoweringError> {
    let result_home = home(operation_id, result, types)?;
    Ok(live
        .structural_homes
        .insert(result.place, result_home.clone())
        .is_none()
        .then_some(result_home))
}

pub(crate) fn established_home(
    live: &mut super::LiveDefinitions,
    operation_id: OperationId,
    result: &terminal_psi::StructuralOperationResult,
    types: &StructuralTypeLookup<'_>,
    machine: semantic_vocabulary::MachineId,
) -> Result<TargetStructuralHomeRequirement, LoweringError> {
    publish_home(live, operation_id, result, types)?
        .ok_or_else(|| LoweringError::unsupported_control_flow(machine))
}
