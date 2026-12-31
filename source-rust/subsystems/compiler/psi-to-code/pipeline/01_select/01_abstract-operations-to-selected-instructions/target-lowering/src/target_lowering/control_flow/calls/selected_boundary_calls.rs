// Rewrites a `BoundaryCall` with an installed provider selection into an
// ordinary `Call`/`CallStructural` and stamps its `NativeCallOrigin` onto the
// lowered call operation.

use crate::target_lowering::selected_boundary_calls::SelectedBoundaryCall;
use crate::target_lowering::{LoweringError, SelectedBoundaryCallErrorKind};
use abstract_operations::{AbstractFunction, AbstractOperation};
use target_operations::TargetUnitOperation;

pub(crate) fn resolve(
    operation: &AbstractOperation,
    installed: &SelectedBoundaryCall,
    candidate: Option<&AbstractFunction>,
) -> Result<(AbstractOperation, target_operations::NativeCallOrigin), LoweringError> {
    let AbstractOperation::BoundaryCall {
        psi_operation,
        boundary,
        result,
        ..
    } = operation
    else {
        return Err(LoweringError::SelectedBoundaryCall {
            machine: installed.caller,
            operation: installed.invocation_site,
            boundary: installed.boundary,
            kind: SelectedBoundaryCallErrorKind::EvidenceMismatch,
        });
    };
    let invalid = || LoweringError::SelectedBoundaryCall {
        machine: installed.caller,
        operation: (*psi_operation).into(),
        boundary: *boundary,
        kind: SelectedBoundaryCallErrorKind::ShapeMismatch,
    };
    if result != &installed.result {
        return Err(invalid());
    }
    let callee = installed.callee;
    let candidate = candidate
        .filter(|candidate| candidate.machine == callee)
        .ok_or_else(invalid)?;
    let resolved =
        verified_optimization_input::checked_call(operation, candidate).ok_or_else(invalid)?;
    let origin = installed.origin.clone();
    Ok((resolved, origin))
}

pub(crate) fn retain_origin(
    operations: &mut [target_operations::TargetInstruction],
    installed: &SelectedBoundaryCall,
    origin: target_operations::NativeCallOrigin,
) -> Result<(), LoweringError> {
    let [
        target_operations::TargetInstruction {
            kind:
                TargetUnitOperation::Call {
                    psi_operation,
                    target,
                    origin: actual,
                    ..
                },
            ..
        },
    ] = operations
    else {
        return Err(LoweringError::SelectedBoundaryCall {
            machine: installed.caller,
            operation: installed.invocation_site,
            boundary: installed.boundary,
            kind: SelectedBoundaryCallErrorKind::ShapeMismatch,
        });
    };
    if semantic_vocabulary::InvocationSite::Operation(*psi_operation) != installed.invocation_site
        || *target != target_operations::AbstractCallTarget::Machine(installed.callee)
        || *actual != target_operations::NativeCallOrigin::Authored
    {
        return Err(LoweringError::SelectedBoundaryCall {
            machine: installed.caller,
            operation: installed.invocation_site,
            boundary: installed.boundary,
            kind: SelectedBoundaryCallErrorKind::EvidenceMismatch,
        });
    }
    *actual = origin;
    Ok(())
}
