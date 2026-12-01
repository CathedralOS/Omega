use super::RowSite;
use crate::target_lowering::LoweringError;
use crate::target_lowering::dense_id_map::DenseIdMap;
use crate::target_lowering::unit::known_integers::insert_scalar_home;
use abstract_operations::{AbstractBoundaryResult, AbstractOperation};
use semantic_vocabulary::BoundaryMachineId;
use target_operations::{
    BoundaryRealization, BoundarySettlementBinding, BoundarySettlementRealization,
    TargetUnitOperation, TargetUnitScalarHomeRequirement,
};
use terminal_psi::TerminalAccessorKind;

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
    let [argument] = structural_arguments.as_slice() else {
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
    let operand = match (demand.operation, arguments.as_slice()) {
        (TerminalAccessorKind::Read, []) => None,
        (TerminalAccessorKind::Write, [value]) => {
            let source = super::scalar_sources::source(*value, function, live)?;
            if source.scalar_type() != demand.scalar {
                return Err(invalid!());
            }
            Some(source)
        }
        _ => return Err(invalid!()),
    };
    let result_home = match (demand.operation, result) {
        (TerminalAccessorKind::Read, AbstractBoundaryResult::Scalar(result))
            if result.scalar_type == demand.scalar =>
        {
            let home = TargetUnitScalarHomeRequirement {
                defining_operation: *psi_operation,
                source_value: result.value,
                scalar_type: demand.scalar,
                shape: crate::target_lowering::scalar_abi::fixed_native_scalar_shape(demand.scalar)
                    .ok_or_else(|| invalid!())?,
            };
            insert_scalar_home(&mut live.integers, &mut live.scalar_homes, home)?;
            Some(home)
        }
        (TerminalAccessorKind::Write, AbstractBoundaryResult::Unit) => None,
        _ => return Err(invalid!()),
    };
    operations.push(TargetUnitOperation::AccessorScalarAccess {
        psi_operation: *psi_operation,
        boundary: *boundary,
        realization,
        indices: super::scalar_sources::projection_indices(function, types, live, &location)?,
        location,
        operand,
        result_home,
    });
    provenance.operations.push(*psi_operation);
    Ok(())
}
