// Rewrites a `BoundaryCall` with an installed provider selection into an
// ordinary `Call`/`CallStructural` and stamps its `NativeCallOrigin` onto the
// lowered call operation.

use crate::target_lowering::selected_boundary_calls::SelectedBoundaryCall;
use crate::target_lowering::{LoweringError, SelectedBoundaryCallErrorKind};
use abstract_operations::{
    AbstractFunction, AbstractFunctionResult, AbstractOperation, AbstractStructuralCallResult,
};
use target_operations::TargetUnitOperation;

pub(crate) fn resolve(
    operation: &AbstractOperation,
    installed: &SelectedBoundaryCall,
    candidate: Option<&AbstractFunction>,
) -> Result<(AbstractOperation, target_operations::NativeCallOrigin), LoweringError> {
    let AbstractOperation::BoundaryCall {
        psi_operation,
        suspension_crossing,
        result,
        boundary,
        arguments,
        structural_arguments,
        completion_claim_sources: _,
        completion_receipts,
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
    let build_claim_transfers = || {
        completion_receipts
            .iter()
            .map(|receipt| terminal_psi::ClaimTransfer {
                claim: receipt.claim,
                argument_index: receipt.argument_index,
                path: receipt.path.clone(),
            })
            .collect::<Vec<_>>()
    };
    let resolved = match (result, &candidate.result) {
        (abstract_operations::AbstractBoundaryResult::Unit, AbstractFunctionResult::Unit) => {
            AbstractOperation::CallStructural {
                opening: None,
                psi_operation: *psi_operation,
                suspension_crossing: *suspension_crossing,
                callee: callee.into(),
                arguments: arguments.clone(),
                structural_arguments: structural_arguments.clone(),
                claim_transfers: build_claim_transfers(),
                requirement_obligations: Vec::new(),
                crash_continuations: Vec::new(),
                result: AbstractStructuralCallResult::Unit,
            }
        }
        (
            abstract_operations::AbstractBoundaryResult::Structural(result),
            AbstractFunctionResult::Structural(candidate_result),
        ) if result.structural_type == candidate_result.structural_type
            && result.multiplicity == candidate_result.multiplicity =>
        {
            AbstractOperation::CallStructural {
                opening: None,
                psi_operation: *psi_operation,
                suspension_crossing: *suspension_crossing,
                result: AbstractStructuralCallResult::Structural {
                    result: result.clone(),
                    selected_evidence: Vec::new(),
                },
                callee: callee.into(),
                arguments: arguments.clone(),
                structural_arguments: structural_arguments.clone(),
                claim_transfers: build_claim_transfers(),
                requirement_obligations: Vec::new(),
                crash_continuations: Vec::new(),
            }
        }
        (
            abstract_operations::AbstractBoundaryResult::Scalar(result),
            AbstractFunctionResult::Scalar(candidate_result),
        ) if result.scalar_type == candidate_result.scalar_type => {
            if structural_arguments.is_empty() && completion_receipts.is_empty() {
                AbstractOperation::Call {
                    psi_operation: *psi_operation,
                    suspension_crossing: *suspension_crossing,
                    result: result.value,
                    scalar_type: result.scalar_type,
                    callee,
                    arguments: arguments.clone(),
                    requirement_obligations: Vec::new(),
                    crash_continuations: Vec::new(),
                }
            } else {
                AbstractOperation::CallStructural {
                    opening: None,
                    psi_operation: *psi_operation,
                    suspension_crossing: *suspension_crossing,
                    result: AbstractStructuralCallResult::Scalar(*result),
                    callee: callee.into(),
                    arguments: arguments.clone(),
                    structural_arguments: structural_arguments.clone(),
                    claim_transfers: build_claim_transfers(),
                    requirement_obligations: Vec::new(),
                    crash_continuations: Vec::new(),
                }
            }
        }
        _ => return Err(invalid()),
    };
    let origin = installed.origin.clone();
    Ok((resolved, origin))
}

pub(crate) fn retain_origin(
    operations: &mut [TargetUnitOperation],
    installed: &SelectedBoundaryCall,
    origin: target_operations::NativeCallOrigin,
) -> Result<(), LoweringError> {
    let [
        TargetUnitOperation::Call {
            psi_operation,
            target,
            origin: actual,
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
        || *target != target_operations::NativeCallTarget::Machine(installed.callee)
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
