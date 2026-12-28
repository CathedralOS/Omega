// Support module in `machine::operation` that lowers machine-selection, direct/indirect/structural calls, and boundary calls into `AbstractOperation`.

use abstract_operations::{
    AbstractCallTarget, AbstractOperation, AbstractStructuralCallResult, CompletionClaimSource,
};
use terminal_psi::{Operation, OperationKind, TerminalMachine};

use crate::abstract_lowering::operations::LoweringError;

pub(super) fn lower(
    operation: &Operation,
    machine: &TerminalMachine,
    module: &terminal_psi::TerminalModule,
    packages: &terminal_semantics::packages::CheckedPackageSites,
) -> Result<AbstractOperation, LoweringError> {
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 120+ variant PSI OperationKind catalog; parent router is exhaustive"
    )]
    Ok(match &operation.kind {
        OperationKind::SelectMachine { descriptor } => {
            let result = operation
                .result
                .scalar()
                .filter(|result| {
                    matches!(
                        result.scalar_type,
                        semantic_vocabulary::ScalarType::Callable(_)
                    )
                })
                .ok_or(LoweringError::UnsupportedDynamicDispatch(operation.id))?;
            AbstractOperation::SelectMachine {
                psi_operation: operation.id,
                result: result.into(),
                descriptor: *descriptor,
            }
        }
        OperationKind::CallMachine {
            callee,
            contract,
            arguments,
            structural_arguments,
            claim_transfers,
            requirement_obligations,
            crash_continuations,
            ..
        } => {
            let opening = packages
                .invocation_contract(machine.id, operation.id)
                .map(|_| -> Result<_, LoweringError> {
                    let admitted_contracts = packages
                        .admitted_invocation_contracts(module, machine.id, operation.id)
                        .ok_or(LoweringError::UnsupportedDynamicDispatch(operation.id))?;
                    let stored_arguments = (0..structural_arguments.len())
                        .filter_map(|position| {
                            packages
                                .invocation_argument(machine.id, operation.id, position)
                                .map(|ty| (position, ty))
                        })
                        .collect();
                    Ok(abstract_operations::OpenedPackageCall {
                        admitted_contracts,
                        stored_arguments,
                    })
                })
                .transpose()?;
            AbstractOperation::CallStructural {
                opening,
                psi_operation: operation.id,
                suspension_crossing: operation.suspension_crossing,
                callee: AbstractCallTarget::Callable {
                    callee: *callee,
                    contract: *contract,
                },
                arguments: arguments.to_vec(),
                structural_arguments: structural_arguments.to_vec(),
                claim_transfers: claim_transfers.to_vec(),
                requirement_obligations: requirement_obligations.to_vec(),
                crash_continuations: crash_continuations.to_vec(),
                result: match &operation.result {
                    terminal_psi::OperationResult::Unit => AbstractStructuralCallResult::Unit,
                    terminal_psi::OperationResult::Scalar(result) => {
                        AbstractStructuralCallResult::Scalar((*result).into())
                    }
                    terminal_psi::OperationResult::Structural(result) => {
                        AbstractStructuralCallResult::Structural {
                            result: (**result).clone(),
                            selected_evidence: Vec::new(),
                        }
                    }
                },
            }
        }
        OperationKind::CallUnit {
            callee,
            arguments,
            erased_arguments: _,
            erased_proof_arguments: _,
            structural_arguments,
            claim_transfers,
            requirement_obligations,
            crash_continuations,
        } => AbstractOperation::CallStructural {
            opening: None,
            psi_operation: operation.id,
            suspension_crossing: operation.suspension_crossing,
            callee: (*callee).into(),
            arguments: arguments.to_vec(),
            structural_arguments: structural_arguments.to_vec(),
            claim_transfers: claim_transfers.to_vec(),
            requirement_obligations: requirement_obligations.to_vec(),
            crash_continuations: crash_continuations.to_vec(),
            result: AbstractStructuralCallResult::Unit,
        },
        OperationKind::CallStructuralScalar {
            callee,
            arguments,
            erased_arguments: _,
            erased_proof_arguments: _,
            structural_arguments,
            claim_transfers,
            requirement_obligations,
            crash_continuations,
        } => {
            let result = operation.result.expect_scalar();
            AbstractOperation::CallStructural {
                opening: None,
                psi_operation: operation.id,
                suspension_crossing: operation.suspension_crossing,
                result: AbstractStructuralCallResult::Scalar(result.into()),
                callee: (*callee).into(),
                arguments: arguments.to_vec(),
                structural_arguments: structural_arguments.to_vec(),
                claim_transfers: claim_transfers.to_vec(),
                requirement_obligations: requirement_obligations.to_vec(),
                crash_continuations: crash_continuations.to_vec(),
            }
        }
        OperationKind::CallStructural {
            callee,
            structural_arguments,
            claim_transfers,
            requirement_obligations,
            crash_continuations,
            selected_evidence,
        } => {
            let Some(result) = operation.result.structural().cloned() else {
                return Err(LoweringError::UnsupportedStructuralResult(machine.id));
            };
            AbstractOperation::CallStructural {
                opening: None,
                psi_operation: operation.id,
                suspension_crossing: operation.suspension_crossing,
                result: AbstractStructuralCallResult::Structural {
                    result,
                    selected_evidence: selected_evidence.to_vec(),
                },
                callee: (*callee).into(),
                arguments: Vec::new(),
                structural_arguments: structural_arguments.to_vec(),
                claim_transfers: claim_transfers.to_vec(),
                requirement_obligations: requirement_obligations.to_vec(),
                crash_continuations: crash_continuations.to_vec(),
            }
        }
        OperationKind::CallStructuralWithScalarArguments {
            callee,
            arguments,
            structural_arguments,
            claim_transfers,
            requirement_obligations,
            crash_continuations,
            selected_evidence,
            ..
        } => {
            let Some(result) = operation.result.structural().cloned() else {
                return Err(LoweringError::UnsupportedStructuralResult(machine.id));
            };
            AbstractOperation::CallStructural {
                opening: None,
                psi_operation: operation.id,
                suspension_crossing: operation.suspension_crossing,
                result: AbstractStructuralCallResult::Structural {
                    result,
                    selected_evidence: selected_evidence.to_vec(),
                },
                callee: (*callee).into(),
                arguments: arguments.to_vec(),
                structural_arguments: structural_arguments.to_vec(),
                claim_transfers: claim_transfers.to_vec(),
                requirement_obligations: requirement_obligations.to_vec(),
                crash_continuations: crash_continuations.to_vec(),
            }
        }
        OperationKind::BoundaryCall {
            boundary,
            arguments,
            structural_arguments,
            completion_receipts,
            ..
        } => {
            // Merge `entry_claims` and `content_entry_claims` by `ClaimId` and
            // sort so downstream boundary lowering sees a canonical claim table.
            let completion_claim_sources =
                if machine.entry_claims.is_empty() && machine.content_entry_claims.is_empty() {
                    Vec::new()
                } else {
                    let mut completion_claim_sources = Vec::with_capacity(
                        machine.entry_claims.len() + machine.content_entry_claims.len(),
                    );
                    completion_claim_sources.extend(machine.entry_claims.iter().cloned().map(
                        |entry| CompletionClaimSource {
                            claim: entry.claim,
                            entry: Some(entry),
                            content: None,
                        },
                    ));
                    for content in &machine.content_entry_claims {
                        if let Some(source) = completion_claim_sources
                            .iter_mut()
                            .find(|source| source.claim == content.claim)
                        {
                            source.content = Some(content.clone());
                        } else {
                            completion_claim_sources.push(CompletionClaimSource {
                                claim: content.claim,
                                entry: None,
                                content: Some(content.clone()),
                            });
                        }
                    }
                    if !completion_claim_sources.is_sorted() {
                        completion_claim_sources.sort_unstable();
                    }
                    completion_claim_sources
                };
            AbstractOperation::BoundaryCall {
                psi_operation: operation.id,
                suspension_crossing: operation.suspension_crossing,
                result: match &operation.result {
                    terminal_psi::OperationResult::Unit => {
                        abstract_operations::AbstractBoundaryResult::Unit
                    }
                    terminal_psi::OperationResult::Scalar(result) => {
                        abstract_operations::AbstractBoundaryResult::Scalar((*result).into())
                    }
                    terminal_psi::OperationResult::Structural(result) => {
                        abstract_operations::AbstractBoundaryResult::Structural((**result).clone())
                    }
                },
                boundary: *boundary,
                arguments: arguments.to_vec(),
                structural_arguments: structural_arguments.to_vec(),
                completion_claim_sources,
                completion_receipts: completion_receipts.to_vec(),
            }
        }
        OperationKind::Call {
            callee,
            arguments,
            erased_arguments: _,
            erased_proof_arguments: _,
            requirement_obligations,
            crash_continuations,
        } => {
            let result = operation.result.expect_scalar();
            AbstractOperation::CallStructural {
                psi_operation: operation.id,
                suspension_crossing: operation.suspension_crossing,
                callee: (*callee).into(),
                opening: None,
                arguments: arguments.to_vec(),
                structural_arguments: Vec::new(),
                claim_transfers: Vec::new(),
                result: AbstractStructuralCallResult::Scalar(result.into()),
                requirement_obligations: requirement_obligations.to_vec(),
                crash_continuations: crash_continuations.to_vec(),
            }
        }
        _ => unreachable!("call router is exhaustive"),
    })
}
