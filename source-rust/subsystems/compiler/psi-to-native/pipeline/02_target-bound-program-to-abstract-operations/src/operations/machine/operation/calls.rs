use abstract_operations::{
    AbstractCallTarget, AbstractOperation, AbstractStructuralCallResult, CompletionClaimSource,
};
use terminal_psi::{Operation, OperationKind, TerminalMachine};

use crate::operations::LoweringError;

pub(super) fn lower(
    operation: &Operation,
    machine: &TerminalMachine,
    module: &terminal_psi::TerminalModule,
    packages: &terminal_semantics::packages::CheckedPackageSites,
) -> Result<AbstractOperation, LoweringError> {
    Ok(match operation.kind.clone() {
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
                descriptor,
            }
        }
        OperationKind::SelectImplementation { table } => {
            let result = operation.result.scalar()
    .filter(|result| matches!(result.scalar_type, semantic_vocabulary::ScalarType::Integer(integer)
        if integer.sign() == semantic_vocabulary::IntegerSign::Unsigned && integer.bits() == Some(64)))
    .ok_or(LoweringError::UnsupportedDynamicDispatch(operation.id))?;
            AbstractOperation::SelectImplementation {
                psi_operation: operation.id,
                result: result.into(),
                table,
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
        } => AbstractOperation::CallStructural {
            opening: packages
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
                .transpose()?,
            psi_operation: operation.id,
            suspension_crossing: operation.suspension_crossing,
            callee: AbstractCallTarget::Callable { callee, contract },
            arguments,
            structural_arguments,
            claim_transfers,
            requirement_obligations,
            crash_continuations,
            result: match &operation.result {
                terminal_psi::OperationResult::Unit => AbstractStructuralCallResult::Unit,
                terminal_psi::OperationResult::Scalar(result) => {
                    AbstractStructuralCallResult::Scalar((*result).into())
                }
                terminal_psi::OperationResult::Structural(result) => {
                    AbstractStructuralCallResult::Structural {
                        result: result.clone(),
                        selected_evidence: Vec::new(),
                    }
                }
            },
        },
        OperationKind::CallDynamic {
            selector,
            interface,
            slot,
            arguments,
            structural_arguments,
            claim_transfers,
            requirement_obligations,
            crash_continuations,
            ..
        } => AbstractOperation::CallStructural {
            opening: None,
            psi_operation: operation.id,
            suspension_crossing: operation.suspension_crossing,
            callee: AbstractCallTarget::Dynamic {
                selector,
                interface,
                slot,
            },
            arguments,
            structural_arguments,
            claim_transfers,
            requirement_obligations,
            crash_continuations,
            result: match &operation.result {
                terminal_psi::OperationResult::Unit => AbstractStructuralCallResult::Unit,
                terminal_psi::OperationResult::Scalar(result) => {
                    AbstractStructuralCallResult::Scalar((*result).into())
                }
                terminal_psi::OperationResult::Structural(result) => {
                    AbstractStructuralCallResult::Structural {
                        result: result.clone(),
                        selected_evidence: Vec::new(),
                    }
                }
            },
        },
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
            callee: callee.into(),
            arguments,
            structural_arguments,
            claim_transfers,
            requirement_obligations,
            crash_continuations,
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
                callee: callee.into(),
                arguments,
                structural_arguments,
                claim_transfers,
                requirement_obligations,
                crash_continuations,
            }
        }
        OperationKind::CallStructural {
            callee,
            structural_arguments,
            claim_transfers,
            requirement_obligations,
            crash_continuations,
            selected_evidence,
        }
        | OperationKind::CallStructuralWithScalarArguments {
            callee,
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
            let arguments = match &operation.kind {
                OperationKind::CallStructuralWithScalarArguments { arguments, .. } => {
                    arguments.clone()
                }
                _ => Vec::new(),
            };
            AbstractOperation::CallStructural {
                opening: None,
                psi_operation: operation.id,
                suspension_crossing: operation.suspension_crossing,
                result: AbstractStructuralCallResult::Structural {
                    result,
                    selected_evidence,
                },
                callee: callee.into(),
                arguments,
                structural_arguments,
                claim_transfers,
                requirement_obligations,
                crash_continuations,
            }
        }
        OperationKind::BoundaryCall {
            boundary,
            arguments,
            structural_arguments,
            completion_receipts,
            ..
        } => {
            let mut completion_claim_sources = machine
                .entry_claims
                .iter()
                .cloned()
                .map(|entry| CompletionClaimSource {
                    claim: entry.claim,
                    entry: Some(entry),
                    content: None,
                })
                .collect::<Vec<_>>();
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
            completion_claim_sources.sort();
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
                        abstract_operations::AbstractBoundaryResult::Structural(result.clone())
                    }
                },
                boundary,
                arguments,
                structural_arguments,
                completion_claim_sources,
                completion_receipts,
            }
        }
        OperationKind::Call {
            callee,
            arguments,
            erased_arguments: _,
            erased_proof_arguments: _,
            requirement_obligations,
            crash_continuations,
        } => AbstractOperation::Call {
            psi_operation: operation.id,
            suspension_crossing: operation.suspension_crossing,
            result: operation.result.expect_scalar().id,
            scalar_type: operation.result.expect_scalar().scalar_type,
            callee,
            arguments,
            requirement_obligations,
            crash_continuations,
        },
        _ => unreachable!("call router is exhaustive"),
    })
}
