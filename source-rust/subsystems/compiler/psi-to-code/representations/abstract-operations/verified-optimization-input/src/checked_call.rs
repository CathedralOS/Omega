//! Canonical abstract call for a boundary implemented by a checked machine.
use abstract_operations::{
    AbstractFunction, AbstractFunctionResult, AbstractOperation, AbstractStructuralCallResult,
};

pub fn checked_call(
    operation: &AbstractOperation,
    candidate: &AbstractFunction,
) -> Option<AbstractOperation> {
    let AbstractOperation::BoundaryCall {
        psi_operation,
        suspension_crossing,
        result,
        arguments,
        structural_arguments,
        completion_receipts,
        ..
    } = operation
    else {
        return None;
    };
    let callee = candidate.machine;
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
        _ => return None,
    };
    Some(resolved)
}
