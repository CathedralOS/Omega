// Indexes boundary calls and external completions across the abstract plan against admitted program-entry bindings and installed provider call evidence.

use crate::target_lowering::dense_id_map::SortedMap;
use crate::target_lowering::{LoweringError, SelectedBoundaryCallErrorKind};
use abstract_operations::{AbstractBoundaryResult, AbstractOperation, AbstractOperationPlan};
use operation_evidence::provider_calls::InstalledProviderCallEvidence;
use semantic_vocabulary::{BoundaryMachineId, InvocationSite, MachineId};
use target_operations::NativeCallOrigin;

pub(crate) struct SelectedBoundaryCall {
    pub caller: MachineId,
    pub invocation_site: InvocationSite,
    pub boundary: BoundaryMachineId,
    pub callee: MachineId, // Resolved target machine (program entry or installed provider candidate).
    pub result: AbstractBoundaryResult,
    pub origin: NativeCallOrigin, // Provenance carried into `TargetUnitOperation::Call` / `ExternalCompletion`.
}

pub(crate) type SelectedCallsByCall =
    SortedMap<(MachineId, InvocationSite, BoundaryMachineId), SelectedBoundaryCall>;

pub(crate) fn index(
    plan: &AbstractOperationPlan,
    installed: SortedMap<
        (MachineId, InvocationSite, BoundaryMachineId),
        InstalledProviderCallEvidence,
    >,
    input: Option<&verified_optimization_input::AdmittedLoweringFacts>,
) -> Result<SelectedCallsByCall, LoweringError> {
    let mut selected = SelectedCallsByCall::new();
    for function in &plan.functions {
        for operation in function.operations() {
            #[allow(
                clippy::wildcard_enum_match_arm,
                reason = "subset dispatch over full 100+ variant operation catalog"
            )]
            let (invocation_site, boundary, result, completion_claim_sources, completion_receipts) =
                match operation {
                    AbstractOperation::BoundaryCall {
                        psi_operation,
                        boundary,
                        result,
                        completion_claim_sources,
                        completion_receipts,
                        ..
                    } => (
                        (*psi_operation).into(),
                        boundary,
                        result,
                        completion_claim_sources.as_slice(),
                        completion_receipts.as_slice(),
                    ),
                    AbstractOperation::ExternalCompletion {
                        psi_edge, boundary, ..
                    } => (
                        InvocationSite::ExternalCompletion(*psi_edge),
                        boundary,
                        &AbstractBoundaryResult::Unit,
                        &[][..],
                        &[][..],
                    ),
                    _ => continue,
                };
            let key = (function.machine, invocation_site, *boundary);
            let invalid = || LoweringError::SelectedBoundaryCall {
                machine: key.0,
                operation: key.1,
                boundary: key.2,
                kind: SelectedBoundaryCallErrorKind::EvidenceMismatch,
            };
            let installed_call = installed.get(&key);
            let entry_call = input
                .and_then(|input| input.program_entry())
                .filter(|entry| entry.boundary() == *boundary);
            if let (Some(facts), InvocationSite::Operation(operation)) = (input, invocation_site)
                && facts.checked_body(function.machine, operation, *boundary)
                    != entry_call
                        .map(|entry| entry.entry())
                        .or_else(|| installed_call.map(|call| call.provider.candidate))
            {
                return Err(invalid());
            }
            let (callee, origin) = if let Some(entry) = entry_call {
                // A boundary cannot be simultaneously bound as both a program entry
                // and an installed provider, and its entry machine must exist in the plan.
                if installed_call.is_some() || plan.function(entry.entry()).is_none() {
                    return Err(invalid());
                }
                (
                    entry.entry(),
                    NativeCallOrigin::ProgramEntry {
                        boundary: *boundary,
                        entry: entry.entry(),
                        source_signature: entry.source_signature(),
                        completion_claim_sources: completion_claim_sources.to_vec(),
                        completion_receipts: completion_receipts.to_vec(),
                    },
                )
            } else {
                match installed_call {
                    Some(call) => (
                        call.provider.candidate,
                        NativeCallOrigin::InstalledProvider {
                            boundary: *boundary,
                            provider: call.provider.clone(),
                            completion_claim_sources: completion_claim_sources.to_vec(),
                            completion_receipts: completion_receipts.to_vec(),
                        },
                    ),
                    None => continue,
                }
            };
            if selected
                .insert(
                    key,
                    SelectedBoundaryCall {
                        caller: key.0,
                        invocation_site: key.1,
                        boundary: key.2,
                        callee,
                        result: result.clone(),
                        origin,
                    },
                )
                .is_some()
            {
                return Err(LoweringError::SelectedBoundaryCall {
                    machine: key.0,
                    operation: key.1,
                    boundary: key.2,
                    kind: SelectedBoundaryCallErrorKind::Duplicate,
                });
            }
        }
    }
    Ok(selected)
}
