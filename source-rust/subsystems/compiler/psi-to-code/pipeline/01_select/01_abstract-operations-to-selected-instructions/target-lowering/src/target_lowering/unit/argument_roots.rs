// Resolve a structural call argument's root place to its declaration, backing shape, and transport source across parameters, local homes, and block joins.

use crate::target_lowering::LoweringError;
use crate::target_lowering::structural_layout::parameter_storage_shape;
use crate::target_lowering::structural_type_lookup::StructuralTypeLookup;
use calling_conventions::ValueShape;
use semantic_vocabulary::PlaceId;
use structural_storage_queries::address_joins::is_address_join;
use target_operations::{TargetStructuralArgumentSource, TargetStructuralParameter};
use terminal_psi::StructuralParameterDeclaration;

pub(crate) struct StructuralArgumentRoot {
    pub declaration: StructuralParameterDeclaration,
    pub backing_shape: ValueShape, // Full backing storage shape used to bounds-check projected sub-slices.
    pub source: TargetStructuralArgumentSource,
}

pub(crate) fn resolve<'parameter>(
    place: PlaceId,
    function: &optimization_unit::PsiOptimizationFunction,
    parameters: impl IntoIterator<Item = &'parameter TargetStructuralParameter>,
    live: &crate::target_lowering::control_flow::LiveDefinitions,
    types: &StructuralTypeLookup<'_>,
) -> Result<StructuralArgumentRoot, LoweringError> {
    let unknown = || LoweringError::UnknownStructuralArgumentPlace {
        machine: function.machine,
        place,
    };
    if let Some(parameter) = parameters
        .into_iter()
        .find(|parameter| parameter.place == place)
    {
        let declaration = function.structural_parameter(place).ok_or_else(unknown)?;
        if declaration.structural_type != parameter.structural_type
            || declaration.access != parameter.access
        {
            return Err(unknown());
        }
        return Ok(StructuralArgumentRoot {
            declaration: declaration.clone(),
            backing_shape: parameter_storage_shape(declaration, types)?,
            source: parameter.placement.clone().into(),
        });
    }
    if let Some(home) = live.structural_homes.get(&place) {
        let declaration = match &home.origin {
            crate::target_lowering::control_flow::LiveStructuralHomeOrigin::OperationResult {
                result,
                ..
            } => StructuralParameterDeclaration {
                place: result.place,
                position: 0,
                structural_type: result.structural_type,
                access: terminal_psi::StructuralAccess::Owned,
                multiplicity: result.multiplicity,
                qualifications: result.qualifications.clone(),
                projected_qualifications: result.projected_qualifications.clone(),
                additional_input_qualifications: result.additional_input_qualifications.clone(),
            },
            crate::target_lowering::control_flow::LiveStructuralHomeOrigin::OwnedOperationResult {
                result,
                ..
            } => StructuralParameterDeclaration {
                place: result.place,
                position: 0,
                structural_type: result.structural_type,
                access: terminal_psi::StructuralAccess::Owned,
                multiplicity: result.multiplicity,
                qualifications: result.qualifications.clone(),
                projected_qualifications: result.projected_qualifications.clone(),
                additional_input_qualifications: result.additional_input_qualifications.clone(),
            },
            crate::target_lowering::control_flow::LiveStructuralHomeOrigin::BlockParameter {
                declaration,
                ..
            } => (*declaration).clone(),
        };
        return Ok(StructuralArgumentRoot {
            declaration,
            backing_shape: home.shape,
            source: home.argument_source(),
        });
    }
    let is_join_place = live.address_joins.contains(place);
    if is_join_place || live.block_views.contains(place) {
        let (block, declaration) = function
            .blocks
            .iter()
            .find_map(|entry| {
                entry
                    .structural_parameter(place)
                    .map(|parameter| (entry.id, parameter))
            })
            .ok_or_else(unknown)?;
        if is_join_place && !is_address_join(declaration, |identity| types.get(identity).copied()) {
            return Err(unknown());
        }
        return Ok(StructuralArgumentRoot {
            declaration: declaration.clone(),
            backing_shape: parameter_storage_shape(declaration, types)?,
            source: TargetStructuralArgumentSource::BlockParameter { block, place },
        });
    }
    Err(unknown())
}
