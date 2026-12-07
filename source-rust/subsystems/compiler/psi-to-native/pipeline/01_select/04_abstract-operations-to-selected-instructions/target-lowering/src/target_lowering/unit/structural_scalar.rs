use crate::target_lowering::LoweringError;
use crate::target_lowering::dense_id_map::DenseIdMap;
use crate::target_lowering::structural_type_lookup::StructuralTypeLookup;
use abstract_operations::{AbstractFunction, AbstractOperation};
use semantic_vocabulary::PlaceId;
use target_operations::{
    TargetStructuralParameter, TargetUnitOperation, TargetUnitScalarArgumentSource,
    TerminalPsiProvenance,
};
use terminal_psi::StructuralAccess;

use super::super::scalar::scalar_shape;
use super::super::structural_layout::{
    direct_scalar_field_geometry, runtime_projection, static_field_geometry,
};
use crate::target_lowering::control_flow::scalar_sources::{resolved_source, runtime_indices};
use abstract_operations::StructuralScalarStoreDestination;
use target_operations::TargetStructuralArgumentSource;

#[allow(clippy::too_many_arguments)]
pub(crate) fn lower_field_store(
    operation: &AbstractOperation,
    function: &AbstractFunction,
    structural_types: &StructuralTypeLookup<'_>,
    parameters_by_place: &DenseIdMap<PlaceId, &TargetStructuralParameter>,
    structural_homes: &DenseIdMap<PlaceId, target_operations::TargetStructuralHomeRequirement>,
    reference_destination: Option<
        crate::target_lowering::control_flow::references::ReferentProjection,
    >,
    scalar_sources: &crate::target_lowering::control_flow::scalar_sources::ScalarSources<'_>,

    operations: &mut Vec<TargetUnitOperation>,
    provenance: &mut TerminalPsiProvenance,
) -> Result<(), LoweringError> {
    let AbstractOperation::StructuralScalarFieldStore {
        psi_operation,
        destination,
        path,
        field,
        opened_callable,
        value,
        ..
    } = operation
    else {
        unreachable!("projected field-store lowering receives only field stores")
    };
    let unsupported = |reason| LoweringError::InvalidStructuralValueInput {
        machine: function.machine,
        place: destination.place(),
        reason,
    };
    let (destination, path, destination_storage) = match destination {
        abstract_operations::StructuralScalarStoreDestination::Parameter(destination) => {
            if function.arrival_parameter(destination.place) != Some(destination)
                || !matches!(
                    destination.access,
                    StructuralAccess::Owned
                        | StructuralAccess::MutableBorrow
                        | StructuralAccess::WriteOnlyBorrow
                )
            {
                return Err(unsupported(
                    "scalar field parameter access or unaffected membership does not match its declaration",
                ));
            }
            if function.structural_parameters.contains(destination) {
                let parameter = parameters_by_place
                    .get(&destination.place)
                    .copied()
                    .filter(|parameter| {
                        parameter.structural_type == destination.structural_type
                            && parameter.multiplicity == destination.multiplicity
                            && parameter.access == destination.access
                            && parameter.projected_qualifications
                                == destination.projected_qualifications
                    })
                    .ok_or(unsupported(
                        "scalar field parameter has no matching native placement",
                    ))?;
                (
                    StructuralScalarStoreDestination::Parameter(destination.clone()),
                    path.clone(),
                    TargetStructuralArgumentSource::Placement(parameter.placement.clone()),
                )
            } else {
                let block = function
                    .blocks
                    .iter()
                    .find(|block| block.structural_parameters.contains(destination))
                    .ok_or(unsupported(
                        "scalar field parameter has no matching block declaration",
                    ))?;
                (
                    StructuralScalarStoreDestination::Parameter(destination.clone()),
                    path.clone(),
                    target_operations::TargetStructuralArgumentSource::BlockParameter {
                        block: block.block,
                        place: destination.place,
                    },
                )
            }
        }
        abstract_operations::StructuralScalarStoreDestination::OwnedResult { producer, result } => {
            if let Some(resolved) = reference_destination.as_ref() {
                if resolved.carrier_type != result.structural_type
                    || !structural_homes
                        .get(&result.place)
                        .is_some_and(|home| home.operation_result() == Some((*producer, result)))
                {
                    return Err(unsupported(
                        "returned reference has no matching declared carrier home",
                    ));
                }
                (
                    destination.clone(),
                    path.clone(),
                    target_operations::TargetStructuralArgumentSource::StructuralHome {
                        psi_operation: *producer,
                    },
                )
            } else {
                structural_homes
                    .get(&result.place)
                    .filter(|home| home.operation_result() == Some((*producer, result)))
                    .ok_or(unsupported(
                        "scalar field result has no matching storage home",
                    ))?;
                (
                    destination.clone(),
                    path.clone(),
                    target_operations::TargetStructuralArgumentSource::StructuralHome {
                        psi_operation: *producer,
                    },
                )
            }
        }
        abstract_operations::StructuralScalarStoreDestination::OwnedBlockParameter {
            block,
            parameter,
        } => {
            super::owned_store_home::block_home(structural_homes, *block, parameter)
                .ok_or_else(|| unsupported("owned scalar arrival has no matching storage home"))?;
            (
                destination.clone(),
                path.clone(),
                target_operations::TargetStructuralArgumentSource::BlockParameter {
                    block: *block,
                    place: parameter.place,
                },
            )
        }
    };
    let (projection_root, projection_path) = reference_destination
        .as_ref()
        .map(|reference| (reference.referent, reference.path.as_slice()))
        .unwrap_or((destination.structural_type(), path.as_slice()));
    if !terminal_psi::is_structural_scalar_store_path(projection_path) {
        return Err(unsupported(
            "scalar field destination is not an admitted scalar projection",
        ));
    }
    let destination_shape =
        super::super::structural_layout::structural_shape(projection_root, structural_types)?;
    let source = resolved_source(value.value, function, scalar_sources)?;
    scalar_shape(value.value, value.scalar_type, false, structural_types)?;
    let exact_source = match source {
        TargetUnitScalarArgumentSource::BlockParameter(parameter) => {
            function.blocks.iter().any(|entry| {
                entry.block == parameter.block
                    && entry.parameters.iter().any(|declared| {
                        declared.value == parameter.value
                            && declared.scalar_type == parameter.scalar_type
                    })
            })
        }
        TargetUnitScalarArgumentSource::Parameter {
            parameter_index, ..
        } => usize::try_from(parameter_index)
            .ok()
            .and_then(|position| function.parameters.get(position))
            .is_some_and(|parameter| {
                parameter.value == value.value && parameter.scalar_type == value.scalar_type
            }),
        TargetUnitScalarArgumentSource::Home(home) => {
            Some(home.shape)
                == calling_conventions::ValueShape::for_internal_scalar(value.scalar_type)
        }
        TargetUnitScalarArgumentSource::IntegerImmediate { .. }
        | TargetUnitScalarArgumentSource::BooleanImmediate { .. }
        | TargetUnitScalarArgumentSource::IeeeFloatImmediate { .. } => true,
    };
    if !exact_source
        || source.source_value() != value.value
        || source.scalar_type() != value.scalar_type
    {
        return Err(unsupported(
            "scalar field source does not match its exact dominating value",
        ));
    }
    let (carrier_path, namespace) = match projection_path.split_last() {
        Some((terminal_psi::StructuralPathSegment::Case(_), prefix)) => {
            (prefix, &projection_path[projection_path.len() - 1..])
        }
        _ => (projection_path, &[][..]),
    };
    let (carrier_type, _, carrier_byte_offset, runs) =
        runtime_projection(projection_root, carrier_path, structural_types)?;
    let indices = runtime_indices(runs, function, scalar_sources, structural_types)?;
    let storage_scalar = match opened_callable {
        Some(opened) => {
            if value.scalar_type != semantic_vocabulary::ScalarType::Callable(*opened) {
                return Err(unsupported(
                    "stored value differs from the checked package callable",
                ));
            }
            let declared = terminal_semantics::projected_field_declaration(
                structural_types.catalog().as_slice().iter(),
                carrier_type,
                namespace,
                *field,
            )
            .and_then(|declaration| declaration.field_type.scalar_type());
            let Some(stored @ semantic_vocabulary::ScalarType::Callable(_)) = declared else {
                return Err(unsupported("opened store has no declared callable field"));
            };
            stored
        }
        None => value.scalar_type,
    };
    let (scalar_byte_offset, field_byte_size) = if namespace.is_empty() {
        direct_scalar_field_geometry(carrier_type, *field, storage_scalar, structural_types)?
    } else {
        static_field_geometry(
            carrier_type,
            namespace,
            *field,
            storage_scalar,
            structural_types,
        )?
    };
    let destination_is_view = matches!(
        structural_types
            .get(destination.structural_type())
            .map(|declaration| &declaration.shape),
        Some(
            terminal_psi::StructuralTypeShape::ElementView { .. }
                | terminal_psi::StructuralTypeShape::ByteSequence(
                    terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
                )
        )
    );
    let field_byte_offset = carrier_byte_offset
        .checked_add(scalar_byte_offset)
        .filter(|offset| {
            offset
                .checked_add(field_byte_size)
                .is_some_and(|end| destination_is_view || end <= destination_shape.byte_size)
        })
        .ok_or(LoweringError::StructuralTypeTooLarge(
            destination.structural_type(),
        ))?;
    operations.push(TargetUnitOperation::StructuralScalarFieldStore {
        psi_operation: *psi_operation,
        destination,
        path,
        field: *field,
        storage_scalar,
        destination_storage,
        field_byte_offset,
        field_byte_size,
        source,
        indices,
    });
    provenance.operations.push(*psi_operation);
    Ok(())
}
