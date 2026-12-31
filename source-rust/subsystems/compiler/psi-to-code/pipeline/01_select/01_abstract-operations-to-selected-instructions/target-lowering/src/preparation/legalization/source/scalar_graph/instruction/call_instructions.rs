// Projects retained direct/indirect calls and normalized foreign calls into legalized scalar instructions, attaching runtime indices, descriptor origins, and native callback arguments.

use super::super::{Error, TargetOperationPlan};
use crate::preparation::LegalizationError;
use crate::preparation::legalization::scalar_graph::normalized_foreign::native_callbacks_at;
use legalized_operations::{
    LegalizedScalarArgument, LegalizedScalarCall, LegalizedScalarInstructionKind,
};
use semantic_vocabulary::OperationId;

fn empty_indices() -> std::sync::Arc<[legalized_operations::LegalizedRuntimeIndexOperand]> {
    thread_local! {
        static EMPTY: std::sync::Arc<[legalized_operations::LegalizedRuntimeIndexOperand]> =
            std::sync::Arc::from([]);
    }
    EMPTY.with(std::sync::Arc::clone)
}

fn empty_descriptor_origins() -> std::sync::Arc<[legalized_operations::LegalizedDescriptorOrigin]> {
    thread_local! {
        static EMPTY: std::sync::Arc<[legalized_operations::LegalizedDescriptorOrigin]> =
            std::sync::Arc::from([]);
    }
    EMPTY.with(std::sync::Arc::clone)
}

pub(crate) fn project_call<'facts>(
    machine: semantic_vocabulary::MachineId,
    facts: impl Into<crate::preparation::legalization::obligations::ObligationFacts<'facts>>,
    targeted: &target_operations::TargetUnitOperation,
) -> Result<LegalizedScalarInstructionKind, LegalizationError> {
    let facts: crate::preparation::legalization::obligations::ObligationFacts<'_> = facts.into();
    let target_operations::TargetUnitOperation::Call {
        psi_operation,
        suspension_crossing,
        origin,
        target,
        call_plan,
        result,
        scalar_arguments,
        arguments,
        access_bindings,
        claim_transfers,
        requirement_obligations,
        crash_continuations,
    } = targeted
    else {
        return Err(Error::custody());
    };
    let mut lowered = Vec::with_capacity(scalar_arguments.len() + arguments.len());
    lowered.extend(scalar_arguments.iter().map(LegalizedScalarArgument::from));
    for argument in arguments.iter() {
        let indices = if argument.indices.is_empty() {
            empty_indices()
        } else {
            crate::preparation::legalization::runtime_indices::retained_operands(
                facts,
                machine,
                *psi_operation,
                &argument.indices,
            )?
            .into()
        };
        lowered.push(LegalizedScalarArgument::Structural {
            indices,
            semantic: terminal_psi::StructuralArgument {
                place: argument.place,
                path: if argument.path.is_empty() {
                    Default::default()
                } else {
                    argument.path.to_vec().into()
                },
                access: argument.access,
            },
            target: argument.clone(),
        });
    }
    let (structural_result, descriptor_origins) = match result {
        target_operations::TargetCallResult::Structural(contract) => {
            let descriptor_origins = if contract.reference_results.is_empty() {
                if contract.descriptor_origins.is_empty() {
                    empty_descriptor_origins()
                } else {
                    std::sync::Arc::from(contract.descriptor_origins.as_ref())
                }
            } else {
                let mut merged = contract.descriptor_origins.to_vec();
                // Reference-typed call results carry their own origin envelopes; fold them into
                // `descriptor_origins` so downstream aliasing/escape checks see one unified list,
                // failing closed to `Opaque` when an origin has no concrete storage envelope.
                merged.extend(contract.reference_results.iter().flat_map(|reference| {
                    reference.origins.iter().map(|origin| {
                        let Some((root, path, exact, indirect)) = origin.storage_envelope() else {
                            return legalized_operations::LegalizedDescriptorOrigin::Opaque;
                        };
                        legalized_operations::LegalizedDescriptorOrigin::Argument {
                            source: terminal_psi::StructuralArgument {
                                place: root,
                                path: path.into(),
                                access: terminal_psi::StructuralAccess::SharedBorrow,
                            },
                            exact,
                            indirect,
                        }
                    })
                }));
                if merged.is_empty() {
                    empty_descriptor_origins()
                } else {
                    merged.into()
                }
            };
            (Some(contract.result.clone()), descriptor_origins)
        }
        target_operations::TargetCallResult::Unit
        | target_operations::TargetCallResult::Scalar(_) => (None, empty_descriptor_origins()),
    };
    Ok(LegalizedScalarInstructionKind::Call(std::sync::Arc::new(
        LegalizedScalarCall {
            suspension_crossing: *suspension_crossing,
            descriptor_origins,
            access_bindings: std::sync::Arc::clone(access_bindings),
            target: *target,
            arguments: lowered.into(),
            structural_result,
            result_placement: call_plan.result.clone(),
            call_plan: call_plan.clone(),
            source: origin.clone(),
            claim_transfers: std::sync::Arc::clone(claim_transfers),
            requirement_obligations: std::sync::Arc::clone(requirement_obligations),
            crash_continuations: std::sync::Arc::clone(crash_continuations),
        },
    )))
}

pub(crate) fn project_normalized_foreign_call<'facts>(
    machine: semantic_vocabulary::MachineId,
    facts: impl Into<crate::preparation::legalization::obligations::ObligationFacts<'facts>>,
    native: &TargetOperationPlan,
    operation: OperationId,
    targeted: &target_operations::TargetUnitOperation,
) -> Result<LegalizedScalarInstructionKind, LegalizationError> {
    let facts: crate::preparation::legalization::obligations::ObligationFacts<'_> = facts.into();
    let target_operations::TargetUnitOperation::NormalizedForeignCall {
        psi_operation,
        suspension_crossing,
        boundary,
        provider_execution,
        binding,
        scalar_arguments,
        structural_arguments,
        result,
        descriptor_input,
    } = targeted
    else {
        return Err(Error::custody());
    };
    if *psi_operation != operation {
        return Err(Error::custody());
    }
    let callbacks = native_callbacks_at(native, machine, operation, &binding.boundary_entry_plan)?
        .into_iter()
        .cloned()
        .collect::<Vec<_>>();
    Ok(LegalizedScalarInstructionKind::NormalizedForeignCall(
        std::sync::Arc::new(legalized_operations::LegalizedNormalizedForeignCall {
            suspension_crossing: *suspension_crossing,
            boundary: *boundary,
            provider_execution: *provider_execution,
            binding: binding.as_ref().clone(),
            scalar_arguments: std::sync::Arc::clone(scalar_arguments),
            structural_indices: structural_arguments
                .iter()
                .map(|argument| {
                    crate::preparation::legalization::runtime_indices::retained_operands(
                        facts,
                        machine,
                        operation,
                        &argument.indices,
                    )
                    .map(Into::into)
                })
                .collect::<Result<Vec<_>, _>>()?
                .into(),
            structural_arguments: std::sync::Arc::clone(structural_arguments),
            result: result.clone(),
            callbacks: callbacks.into(),
            descriptor_input: *descriptor_input,
        }),
    ))
}
