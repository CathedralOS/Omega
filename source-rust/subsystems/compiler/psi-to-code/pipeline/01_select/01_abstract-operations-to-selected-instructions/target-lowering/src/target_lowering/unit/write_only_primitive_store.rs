// Lower whole-root and projected write-only primitive stores after checking custody preservation, leaf projection geometry, and dominating scalar sources.

use super::known_integers::KnownUnitInteger;
use crate::target_lowering::LoweringError;
use crate::target_lowering::control_flow::PendingInstructions;
use crate::target_lowering::control_flow::scalar_sources::runtime_indices;
use crate::target_lowering::dense_id_map::DenseIdMap;
use crate::target_lowering::structural_type_lookup::StructuralTypeLookup;
use abstract_operations::AbstractOperation;
use semantic_vocabulary::IeeeFloatValue;
use semantic_vocabulary::{OperationId, PlaceId, ScalarType, ValueId};
use target_operations::TargetStructuralArgumentSource;
use target_operations::TargetUnitScalarArgumentSource;
use target_operations::{
    TargetStructuralParameter, TargetUnitOperation, TargetUnitScalarHomeRequirement,
};
use terminal_psi::StructuralAccess;

pub(crate) fn lower_write_only_primitive_store(
    operation: &AbstractOperation,
    function: &optimization_unit::PsiOptimizationFunction,
    structural_types: &StructuralTypeLookup<'_>,
    parameters_by_place: &DenseIdMap<PlaceId, &TargetStructuralParameter>,
    structural_homes: &DenseIdMap<
        PlaceId,
        crate::target_lowering::control_flow::LiveStructuralHome<'_>,
    >,
    scalar_values: &DenseIdMap<ValueId, KnownUnitInteger>,
    boolean_constants: &DenseIdMap<ValueId, (OperationId, bool, semantic_vocabulary::ScalarType)>,
    ieee_float_constants: &DenseIdMap<ValueId, (OperationId, IeeeFloatValue)>,
    scalar_homes: &DenseIdMap<ValueId, TargetUnitScalarHomeRequirement>,
    block_value: Option<target_operations::TargetScalarBlockValue>,
    scalar_sources: &crate::target_lowering::control_flow::scalar_sources::ScalarSources<'_>,
    operations: &mut PendingInstructions,
    provenance: &mut crate::target_lowering::control_flow::row::ProvenanceBuilder,
) -> Result<(), LoweringError> {
    let AbstractOperation::WriteOnlyPrimitiveStore {
        psi_operation,
        destination,
        path,
        value,
        ..
    } = operation
    else {
        unreachable!("whole-root store lowering receives only primitive stores")
    };
    let invalid = || LoweringError::UnsupportedWriteOnlyPrimitiveStore {
        machine: function.machine,
        operation: *psi_operation,
    };
    let destination_storage = match destination {
        abstract_operations::StructuralScalarStoreDestination::Parameter(parameter) => {
            if !terminal_semantics::primitive_store_preserves_custody(
                parameter.multiplicity,
                false,
                path,
            ) || !matches!(
                parameter.access,
                terminal_psi::StructuralAccess::Owned
                    | terminal_psi::StructuralAccess::MutableBorrow
                    | terminal_psi::StructuralAccess::WriteOnlyBorrow
            ) {
                return Err(invalid());
            }
            let block_entry = if matches!(
                parameter.access,
                StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow
            ) {
                function
                    .blocks
                    .iter()
                    .find(|entry| entry.structural_parameters.contains(parameter))
            } else {
                None
            };
            if let Some(entry) = block_entry {
                target_operations::TargetStructuralArgumentSource::BlockParameter {
                    block: entry.id,
                    place: parameter.place,
                }
            } else {
                let target_parameter = parameters_by_place
                    .get(&parameter.place)
                    .copied()
                    .filter(|target| {
                        function.structural_parameters.contains(parameter)
                            && target.structural_type == parameter.structural_type
                            && target.multiplicity == parameter.multiplicity
                            && target.access == parameter.access
                            && target.projected_qualifications.as_ref()
                                == parameter.projected_qualifications.as_slice()
                    })
                    .ok_or_else(invalid)?;
                let root_shape = super::super::structural_layout::structural_shape(
                    parameter.structural_type,
                    structural_types,
                )?;
                let expected_shape =
                    crate::target_lowering::structural_signature::StructuralCallSignature::parameter_shape(
                        crate::target_lowering::structural_signature::ParameterLane::Internal,
                        parameter.structural_type,
                        root_shape,
                        parameter.access,
                        structural_types,
                    );
                if target_parameter.shape != expected_shape
                    || target_parameter.placement.shape != expected_shape
                {
                    return Err(invalid());
                }
                TargetStructuralArgumentSource::Placement(target_parameter.placement.clone())
            }
        }
        abstract_operations::StructuralScalarStoreDestination::OwnedResult { producer, result } => {
            let home = structural_homes
                .get(&result.place)
                .filter(|home| home.operation_result() == Some((*producer, result)))
                .ok_or_else(invalid)?;
            if !terminal_semantics::primitive_store_preserves_custody(
                home.multiplicity(),
                home.has_claims(),
                path,
            ) {
                return Err(invalid());
            }
            target_operations::TargetStructuralArgumentSource::StructuralHome {
                psi_operation: *producer,
            }
        }
        abstract_operations::StructuralScalarStoreDestination::OwnedBlockParameter {
            block,
            parameter,
        } => {
            let home = super::owned_store_home::block_home(structural_homes, *block, parameter)
                .ok_or_else(invalid)?;
            if !terminal_semantics::primitive_store_preserves_custody(
                home.multiplicity(),
                home.has_claims(),
                path,
            ) {
                return Err(invalid());
            }
            target_operations::TargetStructuralArgumentSource::BlockParameter {
                block: *block,
                place: parameter.place,
            }
        }
    };
    let destination_type = structural_types
        .get(destination.structural_type())
        .copied()
        .ok_or_else(invalid)?;
    let projection = super::super::structural_layout::primitive_leaf_projection(
        destination.structural_type(),
        path,
        structural_types,
    )
    .ok_or_else(invalid)?;
    if projection.scalar != value.scalar_type {
        return Err(invalid());
    }
    let byte_offset = projection.leaf.byte_offset;
    let runs = projection.selector_runs();
    let indices =
        runtime_indices(runs, function, scalar_sources, structural_types).map_err(|_| invalid())?;
    let stored = calling_conventions::terminal_layout::scalar_shape(value.scalar_type)
        .ok()
        .filter(|shape| u8::try_from(shape.byte_size).is_ok())
        .ok_or_else(invalid)?;
    let source = if let Some(block_value) = block_value {
        if block_value.value != value.value || block_value.scalar_type != value.scalar_type {
            return Err(invalid());
        }
        TargetUnitScalarArgumentSource::BlockParameter(block_value)
    } else {
        match value.scalar_type {
            ScalarType::Integer(integer_type) => {
                let Some(known_value) = scalar_values.get(&value.value).copied() else {
                    return Err(invalid());
                };
                if known_value.scalar_type() != integer_type {
                    return Err(invalid());
                }
                match known_value {
                    KnownUnitInteger::Parameter {
                        parameter_index,
                        scalar_type,
                    } => TargetUnitScalarArgumentSource::Parameter {
                        parameter_index,
                        source_value: value.value,
                        scalar_type: ScalarType::Integer(scalar_type),
                    },
                    KnownUnitInteger::Immediate {
                        defining_operation,
                        scalar_type,
                        value: immediate,
                    } => TargetUnitScalarArgumentSource::IntegerImmediate {
                        defining_operation,
                        source_value: value.value,
                        scalar_type,
                        value: immediate,
                    },
                    KnownUnitInteger::Home(home) => TargetUnitScalarArgumentSource::Home(home),
                    KnownUnitInteger::BlockParameter {
                        block,
                        value: source_value,
                        scalar_type,
                    } => {
                        if source_value != value.value {
                            return Err(invalid());
                        }
                        TargetUnitScalarArgumentSource::BlockParameter(
                            target_operations::TargetScalarBlockValue {
                                block,
                                value: source_value,
                                scalar_type: ScalarType::Integer(scalar_type),
                            },
                        )
                    }
                }
            }
            ScalarType::UnsizedBoolean => return Err(invalid()),
            scalar_type @ ScalarType::BooleanBits(_)
            | scalar_type @ ScalarType::IeeeFloat(_)
            | scalar_type @ ScalarType::Callable(_) => {
                if let Some((parameter_index, _)) =
                    function
                        .parameters
                        .iter()
                        .enumerate()
                        .find(|(_, parameter)| {
                            parameter.value == value.value && parameter.scalar_type == scalar_type
                        })
                {
                    TargetUnitScalarArgumentSource::Parameter {
                        parameter_index: u32::try_from(parameter_index).map_err(|_| invalid())?,
                        source_value: value.value,
                        scalar_type,
                    }
                } else if let Some(home) = scalar_homes.get(&value.value) {
                    if home.source_value != value.value
                        || home.scalar_type != scalar_type
                        || Some(home.shape)
                            != calling_conventions::ValueShape::for_internal_scalar(scalar_type)
                    {
                        return Err(invalid());
                    }
                    TargetUnitScalarArgumentSource::Home(*home)
                } else {
                    match scalar_type {
                        ScalarType::UnsizedBoolean => return Err(invalid()),
                        ScalarType::BooleanBits(_) => {
                            let (defining_operation, immediate, declared) = boolean_constants
                                .get(&value.value)
                                .copied()
                                .ok_or_else(invalid)?;
                            if declared != scalar_type {
                                return Err(invalid());
                            }
                            TargetUnitScalarArgumentSource::BooleanImmediate {
                                scalar_type,
                                defining_operation,
                                source_value: value.value,
                                value: immediate,
                            }
                        }
                        ScalarType::IeeeFloat(format) => {
                            let (defining_operation, immediate) = ieee_float_constants
                                .get(&value.value)
                                .copied()
                                .ok_or_else(invalid)?;
                            if immediate.format() != format {
                                return Err(invalid());
                            }
                            TargetUnitScalarArgumentSource::IeeeFloatImmediate {
                                defining_operation,
                                source_value: value.value,
                                value: immediate,
                            }
                        }
                        ScalarType::Callable(_) | ScalarType::Integer(_) => {
                            return Err(invalid());
                        }
                    }
                }
            }
        }
    };
    operations.push(TargetUnitOperation::WriteOnlyPrimitiveStore {
        psi_operation: *psi_operation,
        destination: destination.clone(),
        path: std::sync::Arc::from(path.as_slice()),
        destination_type: destination_type.clone(),
        destination_storage,
        source,
        byte_offset,
        byte_size: stored.byte_size,
        indices: indices.into(),
    });
    provenance.operations.push(*psi_operation);
    Ok(())
}
