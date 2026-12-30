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
// and `unit`). Workers consume each graph into its selection input as soon
// as lowering completes. Only an explicit audit retains the original graph.
// The ordered join closes entry ABIs and seals callable reach for selection.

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
pub(crate) use optimized::lower_native_body_admitted;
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

    use crate::preparation::{CallableProjection, NativeCallableBindings};
    use crate::target_lowering::{AdmittedBoundarySettlement, LoweringError};
    use verified_optimization_input::publication::{
        OptimizedProgramProjection, SemanticEmissionFacts,
    };

    /// The two ways a target body can name a private function are a retained
    /// foreign call that materializes a callback, and an installed gate that
    /// takes its address. External completion transfers carry no callbacks.
    fn retained_private_references(
        prepared: &legalized_operations::PreparedExecutionPlan,
        facts: &AdmittedLoweringFacts,
    ) -> Vec<function_identity::MachineFunctionIdentity> {
        let plan = prepared.plan();
        let mut references: Vec<_> = prepared
            .scalar_slabs()
            .iter()
            .flat_map(|function| &function.cold_foreign_calls)
            .flat_map(|call| call.callbacks.iter())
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

    pub(crate) fn lower_native_body_admitted<
        Workers: legalized_operations::function_ranges::FunctionRanges,
    >(
        optimized: OptimizedAbstractProgram,
        mut lowering_facts: AdmittedLoweringFacts,
        request: OptimizedTargetLoweringRequest<'_>,
        retain_original: bool,
        invalidated_machines: &[semantic_vocabulary::MachineId],
        layouts: std::sync::Arc<calling_conventions::terminal_layout::StructuralLayouts<'_>>,
    ) -> Result<crate::TargetLoweringOutput, LoweringError> {
        let OptimizedTargetLoweringRequest {
            target,
            settlements,
            installation,
        } = request;
        // `admit_abstract_body` just built `optimized.unit()` directly from
        // `lowering_facts.module()` and inlining rejects `InvokeOwned` callees,
        // so skip the redundant whole-module digest & cleanup re-hash here
        // while keeping full context checks on `replay::require_lowering_context`.
        let target_rules = require_lowering_context_checked::<Workers>(
            &optimized,
            &lowering_facts,
            target,
            false,
        )?;
        let bindings =
            super::provider_evidence::bind_provider_executions(optimized.plan(), settlements)
                .map_err(|error| error.with_boundary_context(optimized.plan()))?;
        let allow_scalar_cleanup = target_rules
            .selections()
            .contains(optimization_core::Optimization::TargetScalarCleanup);
        let unit = optimized.unit();
        let reusable_reference_graph = lowering_facts.take_reusable_reference_graph();
        let types = crate::preparation::accepted_types(
            lowering_facts.closed_module(),
            optimized.plan().psi,
            lowering_facts.module(),
        )
        .ok_or_else(|| {
            preparation_error(crate::preparation::TargetOperationAuditError::custody())
        })?;
        let roots = NativeCallableBindings::from_admission(&lowering_facts);
        let callable_projection = CallableProjection::new::<Workers>(
            unit,
            &roots,
            reusable_reference_graph,
            invalidated_machines,
        )
        .map_err(|reason| {
            preparation_error(
                crate::preparation::TargetOperationAuditError::CallableValueProvenance { reason },
            )
        })?;
        let projection = OptimizedProgramProjection {
            selection: optimized.selections().identity(),
            terminal: unit.psi,
            final_unit: unit.identity,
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
        // Callable reach, emission provenance and the inliner are the last
        // program-wide readers of the abstract bodies. Only an explicit
        // correspondence request keeps those bodies after projection.
        let OptimizedAbstractProgram {
            plan,
            unit,
            selections,
            budget_per_pass,
        } = optimized;
        let mut archived_unit = None;
        let input = if retain_original {
            std::borrow::Cow::Borrowed(&*archived_unit.insert(unit))
        } else {
            std::borrow::Cow::Owned(unit)
        };
        let (program, prepared, emission) = super::coordination::lower_and_prepare::<Workers>(
            &plan,
            input,
            target,
            super::coordination::TargetLoweringOptions {
                layouts: Some(layouts),
                settlement_bindings: &bindings,
                installation: installation.as_ref(),
                native_callbacks: lowering_facts.native_callbacks().callbacks(),
                verified_input: Some(&lowering_facts),
                allow_scalar_cleanup,
            },
            crate::preparation::ProjectionInputs {
                origins: boundary_origins(&lowering_facts, installation.as_ref()),
                installed_interrupts: lowering_facts.installed_interrupts(),
                helpers: lowering_facts.interrupt_helpers(),
                types: &types,
                eliminate_invariants: selections
                    .contains(optimization_core::Optimization::InvariantBlockParameterElimination),
            },
            callable_projection,
            selections.identity(),
            budget_per_pass,
        )
        .map_err(|error| error.with_boundary_context(&plan))?;
        let mut facts =
            SemanticEmissionFacts::new(lowering_facts.emission_admission(), emission, projection);
        NativeCallableBindings::require_target(&lowering_facts, &program).map_err(|reason| {
            preparation_error(
                crate::preparation::TargetOperationAuditError::CallableBindings {
                    reason: reason.into(),
                },
            )
        })?;
        let private_references = retained_private_references(&prepared, &lowering_facts);
        let mut prepared = prepared;
        if retain_original
            || !matches!(
                target.architecture,
                target::Architecture::X86_64 | target::Architecture::Aarch64
            )
        {
            prepared.materialize_scalar_functions::<Workers>();
        }
        let prepared = Arc::new(prepared);
        verified_optimization_input::emission_admission::validate_receiver_abi(
            &facts,
            target,
            prepared.plan().profile,
            prepared.plan().function_abi(prepared.plan().entry),
        )
        .map_err(LoweringError::ForeignLoweringFacts)?;
        let selection = legalized_operations::PreparedInstructionSelection {
            plan: Arc::clone(&prepared),
            target_rules,
            selections,
            budget_per_pass,
        };
        let replay = if let Some(unit) = archived_unit {
            let optimized = OptimizedAbstractProgram {
                plan,
                unit,
                selections: selection.selections.clone(),
                budget_per_pass,
            };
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
            drop(program);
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

    pub(super) fn preparation_error(
        error: crate::preparation::TargetOperationAuditError,
    ) -> LoweringError {
        LoweringError::Preparation(std::sync::Arc::new(error))
    }

    pub fn require_lowering_context(
        optimized: &OptimizedAbstractProgram,
        lowering_facts: &AdmittedLoweringFacts,
        target: NativeTarget,
    ) -> Result<optimization_core::OptimizationPhaseSelections, LoweringError> {
        require_lowering_context_in::<legalized_operations::function_ranges::SingleRange>(
            optimized,
            lowering_facts,
            target,
        )
    }

    pub(crate) fn require_lowering_context_in<
        Workers: legalized_operations::function_ranges::FunctionRanges,
    >(
        optimized: &OptimizedAbstractProgram,
        lowering_facts: &AdmittedLoweringFacts,
        target: NativeTarget,
    ) -> Result<optimization_core::OptimizationPhaseSelections, LoweringError> {
        require_lowering_context_checked::<Workers>(optimized, lowering_facts, target, true)
    }

    fn require_lowering_context_checked<
        Workers: legalized_operations::function_ranges::FunctionRanges,
    >(
        optimized: &OptimizedAbstractProgram,
        lowering_facts: &AdmittedLoweringFacts,
        target: NativeTarget,
        validate_runtime_evidence: bool,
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
        if validate_runtime_evidence {
            optimization_unit::validate_runtime_evidence_context_in::<Workers>(
                optimized.unit(),
                plan.psi,
                lowering_facts.module(),
            )
            .map_err(LoweringError::ForeignLoweringFacts)?;
        }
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
