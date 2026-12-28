//! Plan every reachable private native body before physical resource planning begins.
// Support module for `driver::image`: runs target lowering on the root and
// transitively closes all reachable private callback bodies in producer
// occurrence order before physical frame or stack-guard planning starts.
use crate::driver::register::compile_body::NativeBodyPlanningError;
use diagnostics::Diagnostic;
use provider_admission::realization_error;
use provider_correspondence::callbacks::TerminalCallbackOccurrenceProposal;
use std::sync::Arc;
use target_bound_program::PreparedNativeExecution;
use target_bound_proposal::TerminalNativeRealizationProposal;

pub struct NativeProgramPlanningRequest<'request, 'proposal, 'contract> {
    pub(crate) clock: &'request crate::driver::observations::NativeTimings,
    pub proposal: &'proposal TerminalNativeRealizationProposal,
    pub execution: &'contract PreparedNativeExecution,
    pub scalar_applications: Option<&'contract psi_scalar_applications::AdmittedScalarApplications>,
    pub admission: &'request provider_realization::abstract_lowering::NativeAdmissionRequest<
        'contract,
        'contract,
    >,
    pub optimization_selections: &'contract optimization_core::PostTerminalOptimizationSelections,
    pub budget: optimization_core::OptimizationWorkBudget,
    pub retain_native_stage_inputs: bool,
    pub retain_object_readback: bool,
}

pub struct CallableTargetProduct {
    pub target: target_lowering::TargetLoweringOutput,
    pub observation: crate::driver::observations::NativePipelineObservation,
}

pub(super) struct CallableAdmission {
    pub runtime: crate::driver::runtime::TerminalCallableRuntimeProvisions<
        crate::driver::runtime::NativeForeignAdapterRequest,
    >,
    pub authority: provider_admission::AdmittedNativeCallableAuthority,
}

pub(super) fn plan_callable(
    mut admitted: provider_realization::abstract_lowering::AdmittedNativeRealization<'_>,
    admission: provider_realization::abstract_lowering::NativeAdmissionRequest<'_, '_>,
    selections: &optimization_core::PostTerminalOptimizationSelections,
    budget: optimization_core::OptimizationWorkBudget,
    artifact: &terminal_codec::CanonicalTerminalArtifact,
    retain_native_stage_inputs: bool,
    clock: &crate::driver::observations::NativeTimings,
) -> Result<(CallableTargetProduct, CallableAdmission), Vec<Diagnostic>> {
    let mut observation = crate::driver::observations::NativePipelineObservation::new(
        admission.providers.profile,
        crate::driver::observations::NativePipelineUnit::Callable,
    );
    observation.timings = clock.clone();
    admission
        .boundary_application_coverage
        .ok_or_else(|| {
            realization_error(
                "callable physical evidence",
                "callable has no semantic occurrence coverage",
            )
        })?
        .validate_for_terminal(artifact.view().identity())
        .map_err(|reason| realization_error("callable physical evidence", reason))?;
    if admitted.input.plan().psi != artifact.view().identity() {
        return Err(realization_error(
            "callable physical evidence",
            "callable belongs to another program",
        ));
    }
    let callable_entry = admitted.input.plan().entry;
    let host = crate::driver::runtime::plan_host_provisions(
        admitted
            .providers
            .installation
            .as_ref()
            .map(|installation| installation.terminal_selection()),
        admitted
            .providers
            .settlements
            .iter()
            .filter_map(crate::driver::runtime::TerminalRuntimeHostProvision::from_settlement)
            .collect(),
        admitted.input.optimization_input().runtime_input(),
        admission.providers.selected_provider_plans,
        admission.providers.external_binding_rows,
        crate::driver::runtime::NativeBindingRuntimeInputs {
            bindings: admission.providers.native_bindings,
            calling: admission.providers.installed_calling,
        },
    )
    .map_err(|reason| realization_error("callable runtime companions", reason))?;
    let runtime = crate::driver::runtime::TerminalCallableRuntimeProvisions::admit(
        artifact.view(),
        admitted.input.optimization_input().runtime_input(),
        callable_entry,
        admission.providers.profile,
        host,
    )
    .map_err(|reason| realization_error("callable runtime companions", reason))?;
    let authority = admitted.providers.callable_authority().clone();
    let optimized_target = crate::driver::register::compile_body::plan_native_body(
        admitted.input,
        target_lowering::OptimizedTargetLoweringRequest {
            target: admission.providers.target(),
            settlements: &admitted.providers.settlements,
            installation: admitted.providers.installation.take(),
        },
        selections,
        budget,
        &observation,
        retain_native_stage_inputs,
    )
    .map_err(|error| match error {
        NativeBodyPlanningError::AbstractInput(error) => {
            realization_error("callable abstract input", error)
        }
        NativeBodyPlanningError::Target(error) => {
            target_lowering_failed("callable target lowering", error)
        }
    })?;
    Ok((
        CallableTargetProduct {
            target: optimized_target,
            observation,
        },
        CallableAdmission { runtime, authority },
    ))
}

/// Physical planning receives only the selected private targets, their ABI
/// contracts and artifact identities. Source lookup and native lowering end
/// before any body asks for a numeric installed-handler stack guard.
#[derive(Clone, Copy)]
#[non_exhaustive]
pub struct PrivateEntryContract<'a> {
    pub terminal_operation: semantic_vocabulary::OperationId,
    pub placement_index: usize,
    pub callback_function: function_identity::MachineFunctionIdentity,
    pub psi: terminal_psi::TerminalPsiIdentity,
    pub entry: semantic_vocabulary::MachineId,
    pub boundary_entry_plan: &'a calling_conventions::BoundaryEntryPlan,
    pub parameter_formals: &'a [u32],
    pub entry_parameters: &'a [provider_correspondence::callbacks::NativeCallbackEntryParameter],
}
impl<'a> From<&'a TerminalCallbackOccurrenceProposal> for PrivateEntryContract<'a> {
    fn from(row: &'a TerminalCallbackOccurrenceProposal) -> Self {
        let body = row.callback_thunk_artifact();
        Self {
            terminal_operation: row.terminal_operation(),
            placement_index: row.placement_index(),
            callback_function: row.callback_thunk_identity(),
            psi: body.artifact().view().identity(),
            entry: body.entry(),
            boundary_entry_plan: row.boundary_entry_plan(),
            parameter_formals: body.parameter_formals(),
            entry_parameters: row.entry_parameters(),
        }
    }
}

pub struct PlannedNativeProgram<'proposal, 'contract> {
    pub bodies: PlannedProgramBodies<'proposal>,
    pub providers: provider_admission::AdmittedNativeProviders<'contract>,
}

pub fn plan_program<'proposal, 'contract>(
    mut admitted: provider_realization::abstract_lowering::AdmittedNativeRealization<'contract>,
    request: &NativeProgramPlanningRequest<'_, 'proposal, 'contract>,
    observation: &crate::driver::observations::NativePipelineObservation,
) -> Result<PlannedNativeProgram<'proposal, 'contract>, Vec<Diagnostic>> {
    let root = crate::driver::register::compile_body::plan_native_body(
        admitted.input,
        target_lowering::OptimizedTargetLoweringRequest {
            target: request.admission.providers.target(),
            settlements: &admitted.providers.settlements,
            installation: admitted.providers.installation.take(),
        },
        request.optimization_selections,
        request.budget,
        observation,
        request.retain_native_stage_inputs,
    )
    .map_err(|error| match error {
        NativeBodyPlanningError::AbstractInput(error) => {
            realization_error("canonical abstract input", error)
        }
        NativeBodyPlanningError::Target(error) => target_lowering_failed("target lowering", error),
    })?;
    let bodies = PlannedProgramBodies::from_root(
        root,
        request,
        admitted.providers.program_provider_context(),
    )?;
    Ok(PlannedNativeProgram {
        bodies,
        providers: admitted.providers,
    })
}

pub struct PlannedProgramBodies<'contract> {
    root: target_lowering::TargetLoweringOutput,
    placement_count: usize, // Total original callback placements in the proposal (used to size dense tables).
    bodies: Vec<(PrivateEntryContract<'contract>, CallableTargetProduct)>, // Only transitively reachable placements.
}
impl<'contract> PlannedProgramBodies<'contract> {
    pub fn into_parts(
        self,
    ) -> (
        target_lowering::TargetLoweringOutput,
        usize,
        Vec<(PrivateEntryContract<'contract>, CallableTargetProduct)>,
    ) {
        (self.root, self.placement_count, self.bodies)
    }

    fn from_root(
        root: target_lowering::TargetLoweringOutput,
        request: &NativeProgramPlanningRequest<'_, 'contract, '_>,
        program_provider_context: &Arc<provider_admission::AdmittedProgramProviderContext>,
    ) -> Result<Self, Vec<Diagnostic>> {
        let occurrences = &request.proposal.occurrences().callbacks;
        let placement_count = occurrences.len();
        let mut demand = PrivateBodyDemand::new(occurrences)?;
        demand.enqueue(&root.plan)?;
        let mut bodies = Vec::with_capacity(demand.pending.len());
        // Lower a breadth-first frontier concurrently. Only ordered admission
        // can extend the queue, preserving sibling order and first refusal.
        while bodies.len() < demand.pending.len() {
            use worker_budget::prelude::*;
            let outcomes: Vec<_> = demand.pending[bodies.len()..]
                .par_iter()
                .map(|&index| {
                    let occurrence = &occurrences[index as usize];
                    plan_callback_target(request, occurrence, program_provider_context)
                        .map(|target| (PrivateEntryContract::from(occurrence), target))
                })
                .collect();
            for outcome in outcomes {
                let (contract, target) = outcome?;
                demand.enqueue(&target.target.plan)?;
                bodies.push((contract, target));
            }
        }
        Ok(Self {
            root,
            placement_count,
            bodies,
        })
    }
}

/// The proposal has one occurrence per original placement. Each retained body
/// names its direct callees after target lowering, including installed gates.
struct PrivateBodyDemand<'a> {
    occurrences: &'a [TerminalCallbackOccurrenceProposal],
    by_placement: Vec<u32>, // Maps `placement_index -> occurrence index`, or `UNMAPPED_PLACEMENT`.
    queued: Vec<bool>,      // Deduplicates worklist pushes by occurrence index.
    pending: Vec<u32>, // BFS queue of occurrence indices; each sibling batch is sorted by index.
}

const UNMAPPED_PLACEMENT: u32 = u32::MAX;

impl<'a> PrivateBodyDemand<'a> {
    fn new(occurrences: &'a [TerminalCallbackOccurrenceProposal]) -> Result<Self, Vec<Diagnostic>> {
        if occurrences.len() >= UNMAPPED_PLACEMENT as usize {
            return Err(realization_error(
                "callback body closure",
                "callback occurrence count exceeds compact u32 table capacity",
            ));
        }
        let mut by_placement = vec![UNMAPPED_PLACEMENT; occurrences.len()];
        for (index, row) in occurrences.iter().enumerate() {
            let slot = by_placement.get_mut(row.placement_index()).ok_or_else(|| {
                realization_error(
                    "callback body closure",
                    "placement falls outside complete original roster",
                )
            })?;
            if *slot != UNMAPPED_PLACEMENT {
                return Err(realization_error(
                    "callback body closure",
                    "original callback placement is duplicated",
                ));
            }
            *slot = index as u32;
        }
        Ok(Self {
            occurrences,
            by_placement,
            queued: vec![false; occurrences.len()],
            pending: Vec::new(),
        })
    }

    fn enqueue(&mut self, body: &native_body_plan::NativeBodyPlan) -> Result<(), Vec<Diagnostic>> {
        let psi = body.execution_plan().plan().psi;
        let admission = &body.semantic_facts().admission;
        let callbacks = admission.native_callbacks();
        let interrupts = admission.installed_interrupts();
        if callbacks.psi() != psi || interrupts.psi() != psi {
            return Err(realization_error(
                "callback body closure",
                "admitted private entries belong to another program",
            ));
        }
        let references = body.private_references();
        if references.is_empty() {
            return Ok(());
        }
        let first_new = self.pending.len();
        for &identity in references {
            let index_u32 = identity
                .callback_thunk_placement_index()
                .and_then(|placement| self.by_placement.get(placement).copied())
                .filter(|&mapped| mapped != UNMAPPED_PLACEMENT)
                .ok_or_else(|| {
                    realization_error(
                        "callback body closure",
                        "referenced private function has no original placement",
                    )
                })?;
            let index = index_u32 as usize;
            let row = &self.occurrences[index];
            let matches = |operation, placement, function| {
                operation == row.terminal_operation()
                    && placement == row.placement_index()
                    && function == identity
            };
            if identity.caller() != psi
                || identity != row.callback_thunk_identity()
                || !(callbacks.callbacks().iter().any(|callback| {
                    matches(
                        callback.terminal_operation,
                        callback.placement_index,
                        callback.callback_function,
                    )
                }) || interrupts.entries().iter().any(|entry| {
                    matches(
                        entry.operation,
                        entry.placement_index,
                        entry.callback_function,
                    )
                }))
            {
                return Err(realization_error(
                    "callback body closure",
                    "referenced private function differs from its admitted occurrence",
                ));
            }
            if !std::mem::replace(&mut self.queued[index], true) {
                self.pending.push(index_u32);
            }
        }
        // Keep the producer's occurrence order for siblings, including when a
        // proposal lists its placements out of numeric order.
        let added = &mut self.pending[first_new..];
        if added.len() > 1 && !added.is_sorted() {
            added.sort_unstable();
        }
        Ok(())
    }
}

#[cfg(test)]
pub fn inspect_private_body_demand(
    occurrences: &[TerminalCallbackOccurrenceProposal],
    bodies: &[&native_body_plan::NativeBodyPlan],
) -> Result<Vec<usize>, Vec<Diagnostic>> {
    let mut demand = PrivateBodyDemand::new(occurrences)?;
    for body in bodies {
        demand.enqueue(body)?;
    }
    Ok(demand
        .pending
        .into_iter()
        .map(|pending_index| pending_index as usize)
        .collect())
}

fn plan_callback_target(
    request: &NativeProgramPlanningRequest<'_, '_, '_>,
    occurrence: &TerminalCallbackOccurrenceProposal,
    program_provider_context: &Arc<provider_admission::AdmittedProgramProviderContext>,
) -> Result<CallableTargetProduct, Vec<Diagnostic>> {
    let body = occurrence.callback_thunk_artifact();
    let artifact = body.artifact();
    let admission = provider_realization::abstract_lowering::NativeAdmissionRequest {
        private_entry_ram: &[],
        entry: terminal_psi::TargetMachineCallable::Machine(body.entry()),
        providers: provider_admission::ProviderAdmissionRequest {
            program_provider_context: Some(program_provider_context),
            ..request.admission.providers
        },
        ..*request.admission
    };
    let callable =
        provider_realization::bind(provider_realization::CallableExecutionPreparation {
            proposal: request.proposal,
            execution: request.execution,
            artifact,
            entry: admission.entry,
        })?;
    let (input, boundary_coverage) = provider_realization::abstract_lowering::lower(
        provider_realization::abstract_lowering::NativeCallableLowering {
            callable,
            scalars: request.scalar_applications.map(|completed| {
                provider_realization::abstract_lowering::NativeScalarApplications { completed }
            }),
        },
    )?;
    let admission = provider_realization::abstract_lowering::NativeAdmissionRequest {
        boundary_application_coverage: Some(&boundary_coverage),
        ..admission
    };
    let admitted = provider_realization::abstract_lowering::lower(
        provider_realization::abstract_lowering::NativeRealizationAdmission {
            input,
            artifact,
            request: &admission,
        },
    )?;
    plan_callable(
        admitted,
        admission,
        request.optimization_selections,
        request.budget,
        artifact,
        request.retain_native_stage_inputs,
        request.clock,
    )
    .map(|(target, _)| target)
}

fn target_lowering_failed(
    context: &'static str,
    error: target_lowering::LoweringError,
) -> Vec<Diagnostic> {
    match error {
        target_lowering::LoweringError::TargetOptimizationArchitecture { rule, actual, .. } => {
            crate::driver::register::compile_body::unimplemented_optimization(rule, actual)
        }
        error @ target_lowering::LoweringError::Publication { .. } | error @ target_lowering::LoweringError::Preparation(_) | error @ target_lowering::LoweringError::InstructionMetadata { .. } | error @ target_lowering::LoweringError::FunctionContract { .. } | error @ target_lowering::LoweringError::DescriptorCallOrigins { .. } | error @ target_lowering::LoweringError::NativeStructuralLayout(_) | error @ target_lowering::LoweringError::ForeignLoweringFacts(_) | error @ target_lowering::LoweringError::ForeignNativeCallbackCohort | error @ target_lowering::LoweringError::ForeignInstalledInterruptCohort | error @ target_lowering::LoweringError::ReferenceCarrierUnavailable { .. } | error @ target_lowering::LoweringError::BorrowedSourceProjectionMismatch { .. } | error @ target_lowering::LoweringError::InvalidAccessLifecycle { .. } | error @ target_lowering::LoweringError::DescriptorInputGuard { .. } | error @ target_lowering::LoweringError::UnconsumedOptimizationPhase(_) | error @ target_lowering::LoweringError::UnsupportedIeeeFloatFmaRealization(_) | error @ target_lowering::LoweringError::UnsupportedFixedArrayViewReference { .. } | error @ target_lowering::LoweringError::AccessViewInput(_) | error @ target_lowering::LoweringError::AccessCallCustody { .. } | error @ target_lowering::LoweringError::AccessReturnRequiresWholeView { .. } | error @ target_lowering::LoweringError::AccessDynamicCallRequiresBinding { .. } | error @ target_lowering::LoweringError::EntryFunctionMissing(_) | error @ target_lowering::LoweringError::ProviderInstallationIdentityMismatch | error @ target_lowering::LoweringError::SelectedBoundaryCall { .. } | error @ target_lowering::LoweringError::BoundarySettlementOverlapsInstalledProvider(_) | error @ target_lowering::LoweringError::PartialInstalledProviderBoundary { .. } | error @ target_lowering::LoweringError::DuplicateBoundarySettlement(_) | error @ target_lowering::LoweringError::UnknownBoundarySettlement(_) | error @ target_lowering::LoweringError::MissingBoundarySettlement(_) | error @ target_lowering::LoweringError::UnusedBoundarySettlement(_) | error @ target_lowering::LoweringError::BoundaryRealizationMismatch(_) | error @ target_lowering::LoweringError::BoundaryRealizationDetail { .. } | error @ target_lowering::LoweringError::InvalidClaimCompletionOnlyShape { .. } | error @ target_lowering::LoweringError::ProviderExecutionBinding(_) | error @ target_lowering::LoweringError::FixedIntegerScalarAbiPlanMissingResult(_) | error @ target_lowering::LoweringError::UnitFunctionHasScalarParameters(_) | error @ target_lowering::LoweringError::ResultBearingBoundarySettlementRequiresNativeRealization { .. } | error @ target_lowering::LoweringError::ScalarBoundaryArgumentsRequireNativeRealization { .. } | error @ target_lowering::LoweringError::LinuxWriteLineUnsupportedOrInvalid { .. } | error @ target_lowering::LoweringError::InvalidHostedExitProcessShape(_) | error @ target_lowering::LoweringError::UnsupportedOperationInScalarFunction(_) | error @ target_lowering::LoweringError::UnsupportedControlFlow { .. } | error @ target_lowering::LoweringError::UnsupportedOperationInUnitFunction(_) | error @ target_lowering::LoweringError::InvalidStructuralValueInput { .. } | error @ target_lowering::LoweringError::InvalidReferenceResult { .. } | error @ target_lowering::LoweringError::StoredReferenceCall { .. } | error @ target_lowering::LoweringError::NativeCallbackArgument { .. } | error @ target_lowering::LoweringError::InvalidInstalledInterrupt { .. } | error @ target_lowering::LoweringError::UnsupportedWriteOnlyPrimitiveStore { .. } | error @ target_lowering::LoweringError::UnitCallTargetKindMismatch(_) | error @ target_lowering::LoweringError::UnitScalarCallTargetShapeUnsupported(_) | error @ target_lowering::LoweringError::UnitScalarCallIntegerTypeUnsupported(_) | error @ target_lowering::LoweringError::UnitScalarCallResultTypeMismatch { .. } | error @ target_lowering::LoweringError::UnitScalarCallResultPlacementUnsupported { .. } | error @ target_lowering::LoweringError::UnitScalarCallTargetAbiMismatch(_) | error @ target_lowering::LoweringError::StructuralCallArgumentCountMismatch { .. } | error @ target_lowering::LoweringError::UnknownStructuralArgumentPlace { .. } | error @ target_lowering::LoweringError::StructuralCallArgumentTypeMismatch { .. } | error @ target_lowering::LoweringError::StructuralStateBindingMismatch { .. } | error @ target_lowering::LoweringError::DescriptorStateBindingMismatch { .. } | error @ target_lowering::LoweringError::NonDenseStructuralTypes(_) | error @ target_lowering::LoweringError::UnknownStructuralType(_) | error @ target_lowering::LoweringError::RecursiveStructuralType(_) | error @ target_lowering::LoweringError::EmptyStructuralType(_) | error @ target_lowering::LoweringError::UnsupportedStructuralSum(_) | error @ target_lowering::LoweringError::UnsupportedStructuralArray(_) | error @ target_lowering::LoweringError::InvalidOwnedStructuralArgument { .. } | error @ target_lowering::LoweringError::UnsupportedStructuralReference(_) | error @ target_lowering::LoweringError::UnclosedTargetLayout(_) | error @ target_lowering::LoweringError::UnclosedArrayExtent(_) | error @ target_lowering::LoweringError::StructuralTypeTooLarge(_) | error @ target_lowering::LoweringError::DuplicateValue(_) | error @ target_lowering::LoweringError::UnknownCallTarget(_) | error @ target_lowering::LoweringError::CallArgumentCountMismatch { .. } | error @ target_lowering::LoweringError::CallArgumentTypeMismatch { .. } | error @ target_lowering::LoweringError::UnknownValue(_) | error @ target_lowering::LoweringError::ValueTypeMismatch(_) | error @ target_lowering::LoweringError::IntegerConstantHasNonIntegerType(_) | error @ target_lowering::LoweringError::IntegerConstantOutsideType(_) | error @ target_lowering::LoweringError::IntegerOperandTypeMismatch { .. } | error @ target_lowering::LoweringError::ParameterWidthNotNativelySupported { .. } | error @ target_lowering::LoweringError::UnsupportedScalarParameterPlacement(_) | error @ target_lowering::LoweringError::AbiPlan(_) | error @ target_lowering::LoweringError::AbiParameterCountMismatch { .. } => realization_error(context, error),
    }
}
