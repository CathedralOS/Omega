// Resolves live scalar `ValueId`s and lowers runtime array-index selectors for
// structural projections.

use super::LiveDefinitions;
use crate::target_lowering::LoweringError;
use crate::target_lowering::dense_id_map::DenseIdMap;
use crate::target_lowering::unit::known_integers::KnownUnitInteger;
use semantic_vocabulary::{OperationId, ValueId};
use target_operations::{
    TargetStructuralRuntimeIndex, TargetUnitScalarArgumentSource, TargetUnitScalarHomeRequirement,
};

#[derive(Clone, Copy)]
pub(crate) struct ScalarSources<'a> {
    pub integers: &'a DenseIdMap<ValueId, KnownUnitInteger>, // Known integer constants, params, and homes.
    pub scalar_homes: &'a DenseIdMap<ValueId, TargetUnitScalarHomeRequirement>, // Materialized scalar homes.
    pub booleans: &'a DenseIdMap<ValueId, (OperationId, bool, semantic_vocabulary::ScalarType)>, // Known boolean immediates.
    pub ieee_float_constants:
        &'a DenseIdMap<ValueId, (OperationId, semantic_vocabulary::IeeeFloatValue)>, // Known IEEE float immediates.
    pub scalar_block_parameters: &'a DenseIdMap<ValueId, target_operations::TargetScalarBlockValue>, // Dominating block params.
}

impl<'a> From<&'a LiveDefinitions<'_>> for ScalarSources<'a> {
    fn from(live: &'a LiveDefinitions<'_>) -> Self {
        Self {
            integers: &live.integers,
            scalar_homes: &live.scalar_homes,
            booleans: &live.booleans,
            ieee_float_constants: &live.ieee_float_constants,
            scalar_block_parameters: &live.scalar_block_parameters,
        }
    }
}

pub(crate) fn source(
    value: ValueId,
    function: &optimization_unit::PsiOptimizationFunction,
    live: &LiveDefinitions<'_>,
) -> Result<TargetUnitScalarArgumentSource, LoweringError> {
    resolved_source(value, function, &ScalarSources::from(live))
}

pub(crate) fn resolved_source(
    value: ValueId,
    function: &optimization_unit::PsiOptimizationFunction,
    sources: &ScalarSources<'_>,
) -> Result<TargetUnitScalarArgumentSource, LoweringError> {
    if let Some(known) = sources.integers.get(&value) {
        return Ok(known.into_target_source(value));
    }
    if let Some(home) = sources.scalar_homes.get(&value) {
        return Ok(TargetUnitScalarArgumentSource::Home(*home));
    }
    if let Some((defining_operation, immediate, scalar_type)) = sources.booleans.get(&value) {
        return Ok(TargetUnitScalarArgumentSource::BooleanImmediate {
            scalar_type: *scalar_type,
            defining_operation: *defining_operation,
            source_value: value,
            value: *immediate,
        });
    }
    if let Some((defining_operation, immediate)) = sources.ieee_float_constants.get(&value) {
        return Ok(TargetUnitScalarArgumentSource::IeeeFloatImmediate {
            defining_operation: *defining_operation,
            source_value: value,
            value: *immediate,
        });
    }
    if let Some(parameter) = sources.scalar_block_parameters.get(&value) {
        return Ok(TargetUnitScalarArgumentSource::BlockParameter(*parameter));
    }
    let (position, parameter) = function
        .parameters
        .iter()
        .enumerate()
        .find(|(_, parameter)| parameter.value == value)
        .ok_or(LoweringError::UnknownValue(value))?;
    Ok(TargetUnitScalarArgumentSource::Parameter {
        parameter_index: u32::try_from(position).map_err(|_| LoweringError::UnknownValue(value))?,
        source_value: value,
        scalar_type: parameter.scalar_type,
    })
}

pub(crate) fn runtime_indices(
    runs: Vec<crate::target_lowering::structural_layout::RuntimeIndex>,
    function: &optimization_unit::PsiOptimizationFunction,
    sources: &ScalarSources<'_>,
    types: &crate::target_lowering::structural_type_lookup::StructuralTypeLookup<'_>,
) -> Result<Vec<TargetStructuralRuntimeIndex>, LoweringError> {
    if runs.is_empty() {
        return Ok(Vec::new());
    }
    let mut resolved = Vec::with_capacity(runs.len());
    for selector in runs {
        let operand = resolved_source(selector.index, function, sources)?;
        if !matches!(
            types.closed_scalar(operand.scalar_type()),
            Some(semantic_vocabulary::ClosedScalarType::Integer(integer))
                if integer.bits() <= 64
        ) {
            return Err(LoweringError::ValueTypeMismatch(selector.index));
        }
        resolved.push(TargetStructuralRuntimeIndex {
            operand,
            stride: selector.stride,
            extent: selector.extent,
            obligation: selector.obligation,
        });
    }
    Ok(resolved)
}

/// Retain selector geometry while the producer still owns the storage types.
pub(crate) fn projection_indices(
    function: &optimization_unit::PsiOptimizationFunction,
    types: &crate::target_lowering::structural_type_lookup::StructuralTypeLookup<'_>,
    live: &LiveDefinitions<'_>,
    argument: &terminal_psi::StructuralArgument,
) -> Result<Vec<TargetStructuralRuntimeIndex>, LoweringError> {
    if !argument
        .path
        .iter()
        .any(|segment| segment.runtime_index().is_some())
    {
        return Ok(Vec::new());
    }
    let root = live
        .structural_homes
        .get(&argument.place)
        .map(|home| home.structural_type())
        .or_else(|| {
            live.views
                .get(&argument.place)
                .map(|(_, structural_type)| *structural_type)
        })
        .or_else(|| {
            live.trivial_affine_locals
                .get(&argument.place)
                .map(|(_, structural_type)| *structural_type)
        })
        .or_else(|| {
            function
                .arrival_parameter(argument.place)
                .map(|parameter| parameter.structural_type)
        })
        .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
    let regions = crate::target_lowering::structural_layout::reference_projection_regions(
        root,
        &argument.path,
        types,
    )
    .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
    let (_, _, _, leaf_indices) =
        crate::target_lowering::structural_layout::runtime_storage_projection(
            regions.root,
            regions.path,
            types,
        )?;
    runtime_indices(
        regions.selector_runs(leaf_indices),
        function,
        &ScalarSources::from(live),
        types,
    )
}

pub(crate) fn argument_indices<const COUNT: usize>(
    function: &optimization_unit::PsiOptimizationFunction,
    types: &crate::target_lowering::structural_type_lookup::StructuralTypeLookup<'_>,
    live: &LiveDefinitions<'_>,
    arguments: [&terminal_psi::StructuralArgument; COUNT],
) -> Result<[std::sync::Arc<[TargetStructuralRuntimeIndex]>; COUNT], LoweringError> {
    let mut indices = std::array::from_fn(|_| std::sync::Arc::from([]));
    for (argument, indices) in arguments.into_iter().zip(&mut indices) {
        *indices = projection_indices(function, types, live, argument)?.into();
    }
    Ok(indices)
}
