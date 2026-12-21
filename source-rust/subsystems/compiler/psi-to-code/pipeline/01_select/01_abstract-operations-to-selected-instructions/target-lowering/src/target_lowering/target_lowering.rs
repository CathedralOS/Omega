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
// and `unit`). In parallel, we compute callable reach from the same admitted
// unit. Finally, `prepare` joins the lowered `TargetOperationPlan` to
// closed module types, callable bindings, and obligation facts into a
// `PreparedExecutionPlan` so instruction selection receives a single sealed
// input.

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
    use target_operations::TargetOperationPlan;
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
        lowering_facts: AdmittedLoweringFacts,
        request: OptimizedTargetLoweringRequest<'_>,
        retain_original: bool,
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
        // Provider admission has already fixed the roots and checked bodies.
        // Callable reach depends on the abstract unit, not on target operations.
        // Consume the results in stage order to preserve refusal precedence.
        let lower = || {
            super::coordination::lower_to_target_operations_with_settlements_and_installation(
                optimized.plan(),
                optimized.unit(),
                target,
                &bindings,
                installation.as_ref(),
                lowering_facts.native_callbacks().callbacks(),
                Some(&lowering_facts),
                allow_scalar_cleanup,
            )
            .map_err(|error| error.with_boundary_context(optimized.plan()))
        };
        let reach = || {
            PreparedCallableInvocations::new(
                optimized.unit(),
                &NativeCallableBindings::from_admission(&lowering_facts),
            )
        };
        let (program, invocations) =
            if worker_budget::current_workers() > 1 && optimized.unit().functions.len() >= 2 {
                let (program, invocations) = worker_budget::join(lower, reach);
                (program?, invocations)
            } else {
                (lower()?, reach())
            };
        let prepared = Arc::new(prepare(
            &optimized,
            &lowering_facts,
            installation.as_ref(),
            &program,
            invocations,
        )?);
        let private_references = retained_private_references(&prepared, &lowering_facts);
        let selection = legalized_operations::PreparedInstructionSelection {
            plan: Arc::clone(&prepared),
            target_rules,
            selections: optimized.selections().clone(),
            budget_per_pass: optimized.budget_per_pass(),
        };
        let mut facts = crate::emission_facts::project(&optimized, &lowering_facts);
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

    /// Finish the stage: join the lowered target operations to the optimized
    /// program's facts, the admitted origins and installations, and the sealed
    /// module's retained types. Everything read here is this stage's own input
    /// or output, so nothing has to reach instruction selection separately.
    fn prepare(
        optimized: &OptimizedAbstractProgram,
        lowering_facts: &AdmittedLoweringFacts,
        installation: Option<&AdmittedProviderInstallation>,
        program: &TargetOperationPlan,
        invocations: Result<PreparedCallableInvocations, &'static str>,
    ) -> Result<legalized_operations::PreparedExecutionPlan, LoweringError> {
        let custody = || {
            LoweringError::Preparation(Box::new(
                crate::preparation::TargetOperationAuditError::custody(),
            ))
        };
        let unit = optimized.unit();
        let types = crate::preparation::accepted_types(
            lowering_facts.closed_module(),
            program.psi,
            lowering_facts.module(),
        )
        .ok_or_else(custody)?;
        NativeCallableBindings::require_target(lowering_facts, program).map_err(|reason| {
            LoweringError::Preparation(Box::new(
                crate::preparation::TargetOperationAuditError::CallableBindings { reason },
            ))
        })?;
        let callable_invocations = invocations.map_err(|reason| {
            LoweringError::Preparation(Box::new(
                crate::preparation::TargetOperationAuditError::CallableValueProvenance { reason },
            ))
        })?;
        crate::preparation::prepare_execution_plan(
            program,
            crate::preparation::PreparationEvidence {
                optimization_unit: unit.identity,
                work_schedule: unit.work_schedule,
                accepted_obligation_facts: &unit.accepted_obligation_facts,
            },
            boundary_origins(lowering_facts, installation),
            &callable_invocations,
            lowering_facts.installed_interrupts(),
            &types,
            optimized.selections().identity(),
            optimized.budget_per_pass(),
            optimized
                .selections()
                .contains(optimization_core::Optimization::InvariantBlockParameterElimination),
        )
        .map_err(|error| LoweringError::Preparation(Box::new(error)))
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
