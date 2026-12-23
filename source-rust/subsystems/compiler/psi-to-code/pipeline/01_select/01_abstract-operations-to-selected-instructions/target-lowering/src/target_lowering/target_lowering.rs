#![forbid(unsafe_code)]

// We own native target-aware lowering of `AbstractOperationPlan` into
// `TargetOperationPlan` and its sealed `PreparedExecutionPlan` handoff
// (`lower_native_body`, `OptimizedTargetLoweringRequest`). The pipeline runs in
// two phases inside `optimized::lower_native_body`: first `require_lowering_context`
// validates that the optimization selections, lowering facts, callback cohort,
// and installed-interrupt cohort all match the target and Psi identity; then
// `coordination` binds boundary settlements and provider evidence once across
// the plan and lowers every function through a dominating-definition control
// graph (`control_flow`, `function_signature`, `structural_layout`, `scalar`,
// and `unit`). Each lowered plan can proceed to roster projection while
// callable reach and emission facts are computed from the same admitted unit.
// `seal_execution_plan` joins these rosters with callable reach before
// instruction selection receives its sealed input.

// We deliberately separate target-wide ABI, calling-convention, and structural
// byte-layout resolution from ISA-specific instruction selection. Nothing here
// picks machine opcodes or physical registers; instead, we resolve every value
// shape, field offset, boundary realization, and retained private callback
// reference up front so instruction selection never re-reads source signatures
// or provider settlements.

// Consumes `OptimizedAbstractProgram` alongside `AdmittedLoweringFacts`,
// `AdmittedBoundarySettlement`s, and optional `AdmittedProviderInstallation`.
// When `retain_original` is set, `target_replay` freezes the exact inputs and
// `TargetOperationPlan` for a later correspondence audit.

mod call_result_origins;
#[path = "control_flow/control_flow.rs"]
pub(crate) mod control_flow;
#[path = "coordination/coordination.rs"]
mod coordination;
pub(crate) mod dense_id_map;
mod function_contract;
#[path = "function_signature/function_signature.rs"]
mod function_signature;
pub(crate) mod model;
mod scalar;
#[path = "structural_layout/structural_layout.rs"]
pub(crate) mod structural_layout;
mod unit;

pub(crate) use function_signature::{scalar_abi, structural_signature, structural_type_lookup};

pub use model::{
    AdmittedBoundaryExecution, AdmittedBoundarySettlement, AdmittedNativeCallbackArgument,
    IntegerOperandMismatchKind, LoweringError, NativeCallbackArgumentErrorKind,
    SelectedBoundaryCallErrorKind,
};
pub(crate) use optimized::lower_native_body;
pub use optimized::{OptimizedTargetLoweringRequest, require_lowering_context};

#[path = "boundaries/boundary_settlements.rs"]
pub(crate) mod boundary_settlements;

#[path = "function/function.rs"]
pub(crate) mod function;

pub(crate) mod optimized {
    use optimization_core::OptimizationExecutionPhase;
    use optimization_unit::OptimizedAbstractProgram;
    use provider_admission::AdmittedProviderInstallation;
    use std::sync::Arc;
    use target::NativeTarget;
    use verified_optimization_input::AdmittedLoweringFacts;

    use crate::preparation::{NativeCallableBindings, PreparedCallableInvocations};
    use crate::target_lowering::{AdmittedBoundarySettlement, LoweringError};

    /// The two ways a target body can name a private function are a retained
    /// foreign call that materializes a callback, and an installed gate that
    /// takes its address. External completion transfers carry no callbacks.
    fn retained_private_references(
        prepared: &legalized_operations::PreparedExecutionPlan,
        facts: &AdmittedLoweringFacts,
    ) -> Vec<function_identity::MachineFunctionIdentity> {
        let plan = prepared.plan();
        let mut references: Vec<_> = plan
            .scalar_functions
            .iter()
            .flat_map(|function| function.instructions())
            .filter_map(|instruction| {
                if let legalized_operations::LegalizedScalarInstructionKind::NormalizedForeignCall(
                    call,
                ) = &instruction.kind
                {
                    Some(&call.callbacks)
                } else {
                    None
                }
            })
            .flatten()
            .map(|callback| callback.callback_function)
            .chain(
                facts
                    .installed_interrupts()
                    .entries()
                    .iter()
                    .filter(|entry| {
                        plan.installation_operations
                            .binary_search(&(entry.machine, entry.operation))
                            .is_ok()
                    })
                    .map(|entry| entry.callback_function),
            )
            .collect();
        if references.len() > 1 {
            if !references.is_sorted_by_key(|identity| identity.to_bytes()) {
                references.sort_unstable_by_key(|identity| identity.to_bytes());
            }
            references.dedup();
        }
        references
    }
    fn boundary_origins<'a>(
        input: &'a AdmittedLoweringFacts,
        installation: Option<&'a AdmittedProviderInstallation>,
    ) -> crate::preparation::BoundaryOriginFacts<'a> {
        crate::preparation::BoundaryOriginFacts::from_lowering(input, installation)
    }

    pub struct OptimizedTargetLoweringRequest<'a> {
        pub target: NativeTarget,
        pub settlements: &'a [AdmittedBoundarySettlement<'a>], // Must cover every boundary call in the plan.
        pub installation: Option<AdmittedProviderInstallation>, // Present when the plan installs provider gates/interrupts.
    }

    pub(crate) fn lower_native_body(
        optimized: OptimizedAbstractProgram,
        mut lowering_facts: AdmittedLoweringFacts,
        request: OptimizedTargetLoweringRequest<'_>,
        retain_original: bool,
        invalidated_machines: &[semantic_vocabulary::MachineId],
    ) -> Result<crate::TargetLoweringOutput, LoweringError> {
        let OptimizedTargetLoweringRequest {
            target,
            settlements,
            installation,
        } = request;
        let target_rules = require_lowering_context(&optimized, &lowering_facts, target)?;
        let bindings =
            super::provider_evidence::bind_provider_executions(optimized.plan(), settlements)
                .map_err(|error| error.with_boundary_context(optimized.plan()))?;
        let allow_scalar_cleanup = target_rules
            .selections()
            .contains(optimization_core::Optimization::TargetScalarCleanup);
        let unit = optimized.unit();
        let evidence = crate::preparation::PreparationEvidence {
            optimization_unit: unit.identity,
            work_schedule: unit.work_schedule,
            accepted_obligation_facts: &unit.accepted_obligation_facts,
        };
        let reusable_reference_graph = lowering_facts.take_reusable_reference_graph();
        let parallel = worker_budget::current_workers() > 1 && unit.functions.len() >= 2;
        let lower = || {
            let mut program =
                super::coordination::lower_to_target_operations_with_settlements_and_installation(
                    optimized.plan(),
                    unit,
                    target,
                    &bindings,
                    installation.as_ref(),
                    lowering_facts.native_callbacks().callbacks(),
                    Some(&lowering_facts),
                    allow_scalar_cleanup,
                )
                .map_err(|error| error.with_boundary_context(optimized.plan()))?;
            let types = crate::preparation::accepted_types(
                lowering_facts.closed_module(),
                program.psi,
                lowering_facts.module(),
            )
            .ok_or_else(|| {
                preparation_error(crate::preparation::TargetOperationAuditError::custody())
            })?;
            NativeCallableBindings::require_target(&lowering_facts, &program).map_err(
                |reason| {
                    preparation_error(
                        crate::preparation::TargetOperationAuditError::CallableBindings { reason },
                    )
                },
            )?;
            // Keep projection errors pending until callable admission succeeds.
            let eliminate_invariants = optimized
                .selections()
                .contains(optimization_core::Optimization::InvariantBlockParameterElimination);
            let origins = boundary_origins(&lowering_facts, installation.as_ref());
            let rosters = if retain_original {
                crate::preparation::prepare_function_rosters(
                    &program,
                    evidence,
                    origins,
                    lowering_facts.installed_interrupts(),
                    lowering_facts.interrupt_helpers(),
                    &types,
                    eliminate_invariants,
                )
            } else {
                crate::preparation::prepare_function_rosters_taking(
                    &mut program,
                    evidence,
                    origins,
                    lowering_facts.installed_interrupts(),
                    lowering_facts.interrupt_helpers(),
                    &types,
                    eliminate_invariants,
                )
            };
            Ok::<_, LoweringError>((program, types, rosters))
        };
        let reach = || {
            PreparedCallableInvocations::new_reusing(
                unit,
                &NativeCallableBindings::from_admission(&lowering_facts),
                reusable_reference_graph,
                invalidated_machines,
            )
        };
        let emit = || crate::emission_facts::project(&optimized, &lowering_facts);
        let ((mut program, types, rosters), invocations, mut facts) = if parallel {
            let ((lowered, invocations), facts) =
                worker_budget::join(|| worker_budget::join(lower, reach), emit);
            (lowered?, invocations, facts)
        } else {
            (lower()?, reach(), emit())
        };
        let invocations = invocations.map_err(|reason| {
            preparation_error(
                crate::preparation::TargetOperationAuditError::CallableValueProvenance { reason },
            )
        })?;
        let rosters = rosters.map_err(preparation_error)?;
        let prepared = Arc::new(
            if retain_original {
                crate::preparation::seal_execution_plan(
                    &program,
                    evidence,
                    rosters,
                    &invocations,
                    &types,
                    optimized.selections().identity(),
                    optimized.budget_per_pass(),
                )
            } else {
                crate::preparation::seal_execution_plan_taking(
                    &mut program,
                    evidence,
                    rosters,
                    &invocations,
                    &types,
                    optimized.selections().identity(),
                    optimized.budget_per_pass(),
                )
            }
            .map_err(preparation_error)?,
        );
        verified_optimization_input::emission_admission::validate_receiver_abi(
            &facts,
            target,
            prepared.plan().profile,
            prepared.plan().function_abi(prepared.plan().entry),
        )
        .map_err(LoweringError::ForeignLoweringFacts)?;
        let private_references = retained_private_references(&prepared, &lowering_facts);
        let selection = legalized_operations::PreparedInstructionSelection {
            plan: Arc::clone(&prepared),
            target_rules,
            selections: optimized.selections().clone(),
            budget_per_pass: optimized.budget_per_pass(),
        };
        let mut descriptors: Vec<_> = optimized
            .plan()
            .callables
            .descriptors
            .iter()
            .map(|descriptor| (descriptor.id, descriptor.machine))
            .collect();
        if !descriptors.is_sorted_by_key(|row| row.0) {
            descriptors.sort_unstable_by_key(|row| row.0);
        }
        let replay = if retain_original {
            Some(
                crate::target_replay::retain_target_operations(
                    &mut facts,
                    optimized,
                    lowering_facts,
                    installation,
                    Arc::new(program),
                    prepared,
                )
                .map_err(|reason| LoweringError::Publication {
                    machine: facts.program.entry,
                    reason: reason.into(),
                })?,
            )
        } else {
            // With no audit archive, release the temporary target graphs
            // alongside the abstract unit as soon as their last readers finish.
            if parallel {
                use worker_budget::prelude::*;
                let optimization_unit::OptimizedAbstractProgram { plan, unit, .. } = optimized;
                // Run the three parallel drops sequentially to avoid nested
                // rayon contention and mimalloc cross-thread free thrashing.
                program
                    .functions
                    .into_par_iter()
                    .with_max_len(16)
                    .for_each(drop);
                unit.functions
                    .into_rows()
                    .into_par_iter()
                    .with_max_len(16)
                    .for_each(drop);
                if let Ok(plan) = Arc::try_unwrap(plan) {
                    plan.functions
                        .into_par_iter()
                        .with_max_len(16)
                        .for_each(drop);
                }
            }
            None
        };
        Ok(crate::TargetLoweringOutput {
            plan: native_body_plan::NativeBodyPlan::from_lowering(
                native_body_plan::issuer::TARGET_LOWERING,
                selection,
                facts,
                private_references,
                descriptors,
            ),
            replay,
        })
    }

    fn preparation_error(error: crate::preparation::TargetOperationAuditError) -> LoweringError {
        LoweringError::Preparation(Box::new(error))
    }

    pub fn require_lowering_context(
        optimized: &OptimizedAbstractProgram,
        lowering_facts: &AdmittedLoweringFacts,
        target: NativeTarget,
    ) -> Result<optimization_core::OptimizationPhaseSelections, LoweringError> {
        use optimization_core::Optimization;
        let phase = OptimizationExecutionPhase::TargetOperations;
        let rules = optimized.selections().project_phase(phase);
        for rule in rules.selections().as_slice() {
            #[allow(
                clippy::wildcard_enum_match_arm,
                reason = "stage-scoped dispatch over full 75+ variant Optimization catalog"
            )]
            match *rule {
                Optimization::UnsignedPowerOfTwoRemainderMask
                | Optimization::LoopFusion
                | Optimization::AutoVectorize
                | Optimization::LoopLengthHoisting
                | Optimization::InvariantBlockParameterElimination
                | Optimization::TargetTailCallOptimization
                | Optimization::TargetInstructionFusion
                | Optimization::TargetScalarCleanup
                | Optimization::SelectedAcyclicCallInlining
                | Optimization::WasmPostLoweringOptimizations => {}
                Optimization::X86ScaledIndexedLoad
                    if target.architecture == target::Architecture::X86_64 => {}
                Optimization::X86ScaledIndexedLoad => {
                    return Err(LoweringError::TargetOptimizationArchitecture {
                        rule: *rule,
                        required: target::Architecture::X86_64,
                        actual: target.architecture,
                    });
                }
                _ => return Err(LoweringError::UnconsumedOptimizationPhase(phase)),
            }
        }
        let plan = optimized.plan();
        lowering_facts
            .require_lowering_context(plan, target)
            .map_err(LoweringError::ForeignLoweringFacts)?;
        optimization_unit::validate_runtime_evidence_context(
            optimized.unit(),
            plan.psi,
            lowering_facts.module(),
        )
        .map_err(LoweringError::ForeignLoweringFacts)?;
        if lowering_facts.native_callbacks().psi() != plan.psi {
            return Err(LoweringError::ForeignNativeCallbackCohort);
        }
        if lowering_facts.installed_interrupts().psi() != plan.psi {
            return Err(LoweringError::ForeignInstalledInterruptCohort);
        }
        Ok(rules)
    }
}

#[path = "boundaries/provider_evidence.rs"]
pub(crate) mod provider_evidence;

#[path = "boundaries/selected_boundary_calls.rs"]
pub(crate) mod selected_boundary_calls;
