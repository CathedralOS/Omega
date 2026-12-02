use super::RowSite;
use crate::target_lowering::LoweringError;
use crate::target_lowering::dense_id_map::DenseIdMap;
use crate::target_lowering::unit::known_integers::insert_scalar_home;
use abstract_operations::{AbstractBoundaryResult, AbstractOperation};
use semantic_vocabulary::BoundaryMachineId;
use target_operations::storage::AccessorTransfer;
use target_operations::{
    BoundaryRealization, BoundarySettlementBinding, BoundarySettlementRealization,
    TargetUnitOperation, TargetUnitScalarHomeRequirement,
};
use terminal_psi::{AccessorValue, StructuralAccess, TerminalAccessorKind};

pub(crate) fn lower(
    operation: &AbstractOperation,
    site: &mut RowSite<'_>,
    settlements: &DenseIdMap<BoundaryMachineId, BoundarySettlementBinding>,
) -> Result<(), LoweringError> {
    let (function, types, live, operations, provenance) = site.parts();
    macro_rules! invalid {
        () => {
            LoweringError::unsupported_control_flow(function.machine)
        };
    }
    let AbstractOperation::BoundaryCall {
        psi_operation,
        suspension_crossing,
        boundary,
        arguments,
        structural_arguments,
        result,
        completion_claim_sources: _,
        completion_receipts,
    } = operation
    else {
        return Err(invalid!());
    };
    let binding = settlements.get(boundary).ok_or_else(|| invalid!())?;
    let BoundarySettlementRealization::Builtin(BoundaryRealization::AccessorScalarAccess(
        realization,
    )) = binding.realization
    else {
        return Err(invalid!());
    };
    let demand = realization.demand;
    let Some((argument, replacements)) = structural_arguments.split_first() else {
        return Err(invalid!());
    };
    if suspension_crossing.is_some()
        || argument.access != demand.access
        || super::references::reference_source_type(function, live, types, argument)
            != Some(demand.accessor)
        || !completion_receipts.is_empty()
    {
        return Err(invalid!());
    }
    let location = argument.clone();
    super::references::normalized_source(function, live, types, &location)?;
    let writes = matches!(
        demand.operation,
        TerminalAccessorKind::Write | TerminalAccessorKind::Swap
    );
    let yields_value = demand.operation != TerminalAccessorKind::Write;
    let (transfer, result_home) = match demand.value {
        AccessorValue::Scalar(scalar) => {
            if !replacements.is_empty() {
                return Err(invalid!());
            }
            let replacement = match (writes, arguments.as_slice()) {
                (true, [value]) => {
                    let source = super::scalar_sources::source(*value, function, live)?;
                    if source.scalar_type() != scalar {
                        return Err(invalid!());
                    }
                    Some(source)
                }
                (false, []) => None,
                _ => return Err(invalid!()),
            };
            let home = match (yields_value, result) {
                (true, AbstractBoundaryResult::Scalar(result)) if result.scalar_type == scalar => {
                    let home = TargetUnitScalarHomeRequirement {
                        defining_operation: *psi_operation,
                        source_value: result.value,
                        scalar_type: scalar,
                        shape: crate::target_lowering::scalar_abi::fixed_native_scalar_shape(
                            scalar,
                        )
                        .ok_or_else(|| invalid!())?,
                    };
                    insert_scalar_home(&mut live.integers, &mut live.scalar_homes, home)?;
                    Some(home)
                }
                (false, AbstractBoundaryResult::Unit) => None,
                _ => return Err(invalid!()),
            };
            (AccessorTransfer::Scalar { replacement }, home)
        }
        AccessorValue::Structural(ty) => {
            if !arguments.is_empty() || !demand.uses_stable_observation() {
                return Err(invalid!());
            }
            let replacement = match (writes, replacements) {
                (true, [value])
                    if value.access == StructuralAccess::Owned
                        && super::references::direct_storage_type(function, live, types, value)
                            == Some(ty) =>
                {
                    Some((
                        value.clone(),
                        super::scalar_sources::projection_indices(function, types, live, value)?,
                    ))
                }
                (false, []) => None,
                _ => return Err(invalid!()),
            };
            let displaced = match (yields_value, result) {
                (true, AbstractBoundaryResult::Structural(result))
                    if result.structural_type == ty =>
                {
                    Some(super::aggregate_results::established_home(
                        live,
                        *psi_operation,
                        result,
                        types,
                        function.machine,
                    )?)
                }
                (false, AbstractBoundaryResult::Unit) => None,
                _ => return Err(invalid!()),
            };
            let shape = super::aggregate_results::value_home_layout(ty, types)?.shape();
            (
                AccessorTransfer::Structural {
                    replacement,
                    displaced,
                    shape,
                },
                None,
            )
        }
    };
    operations.push(TargetUnitOperation::AccessorScalarAccess {
        psi_operation: *psi_operation,
        boundary: *boundary,
        realization,
        indices: super::scalar_sources::projection_indices(function, types, live, &location)?,
        location,
        transfer,
        result_home,
    });
    provenance.operations.push(*psi_operation);
    Ok(())
}
