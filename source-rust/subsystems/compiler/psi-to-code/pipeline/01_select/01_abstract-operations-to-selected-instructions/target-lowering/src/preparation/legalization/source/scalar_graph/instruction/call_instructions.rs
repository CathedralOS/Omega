// Projects retained direct/indirect calls and normalized foreign calls into legalized scalar instructions, attaching runtime indices, descriptor origins, and native callback arguments.

use super::super::{Error, TargetOperationPlan};
use crate::preparation::LegalizationError;
use crate::preparation::legalization::scalar_graph::normalized_foreign::native_callbacks_at;
use legalized_operations::{
    LegalizedScalarArgument, LegalizedScalarCall, LegalizedScalarInstructionKind,
};
use semantic_vocabulary::OperationId;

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
    let mut lowered = scalar_arguments
        .iter()
        .map(LegalizedScalarArgument::from)
        .collect::<Vec<_>>();
    for argument in arguments.iter() {
        lowered.push(LegalizedScalarArgument::Structural {
            indices: crate::preparation::legalization::runtime_indices::retained_operands(
                facts,
                machine,
                *psi_operation,
                &argument.indices,
            )?
            .into(),
            semantic: terminal_psi::StructuralArgument {
                place: argument.place,
                path: argument.path.to_vec(),
                access: argument.access,
            },
            target: argument.clone(),
        });
    }
    let structural_result = match result {
        target_operations::TargetCallResult::Structural { result, .. } => Some(result.clone()),
        target_operations::TargetCallResult::Unit
        | target_operations::TargetCallResult::Scalar(_) => None,
    };
    let mut descriptor_origins = match result {
        target_operations::TargetCallResult::Structural {
            descriptor_origins, ..
        } => descriptor_origins.clone(),
        target_operations::TargetCallResult::Unit
        | target_operations::TargetCallResult::Scalar(_) => Vec::new(),
    };
    // Reference-typed call results carry their own origin envelopes; fold them into
    // `descriptor_origins` so downstream aliasing/escape checks see one unified list,
    // failing closed to `Opaque` when an origin has no concrete storage envelope.
    if let target_operations::TargetCallResult::Structural {
        reference_results, ..
    } = result
    {
        descriptor_origins.extend(reference_results.iter().flat_map(|reference| {
            reference.origins.iter().map(|origin| {
                let Some((root, path, exact, indirect)) = origin.storage_envelope() else {
                    return legalized_operations::LegalizedDescriptorOrigin::Opaque;
                };
                legalized_operations::LegalizedDescriptorOrigin::Argument {
                    source: terminal_psi::StructuralArgument {
                        place: root,
                        path,
                        access: terminal_psi::StructuralAccess::SharedBorrow,
                    },
                    exact,
                    indirect,
                }
            })
        }));
    }
    Ok(LegalizedScalarInstructionKind::Call(LegalizedScalarCall {
        suspension_crossing: *suspension_crossing,
        descriptor_origins: descriptor_origins.into(),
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
    }))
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
        legalized_operations::LegalizedNormalizedForeignCall {
            suspension_crossing: *suspension_crossing,
            boundary: *boundary,
            provider_execution: *provider_execution,
            binding: binding.clone(),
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
        },
    ))
}
