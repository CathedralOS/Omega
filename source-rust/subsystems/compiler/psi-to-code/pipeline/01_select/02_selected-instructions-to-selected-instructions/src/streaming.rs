// Streaming per-function Stage 05 (`SelectedInstructions -> OptimizedInstructions`)
// session. Replaces whole-program `SelectedBody` / `SelectedInstructionPlan`
// optimization with:
//   1. `PreparedSelectedOptimization::prepare`: validates structural rewrites,
//      target form support, and pair-rule recovery compatibility once per body.
//   2. Pass-0 summary observation (`Pass0Stage05Observer` / `finalize_pass0`):
//      captures compact `EncodedScalarObservation`, x86 feature-dispatch summaries,
//      and (when x86 AVX / probes are active) `VZeroUpperFunctionSummary` +
//      `use_vex_xmm_saves` (`frame_avx_entries`) without retaining any
//      `SelectedFunction`.
//   3. `optimize_function`: runs baseline addressing normalization, structural
//      rewrites (packed vector promotion, merged or standalone aegraph search,
//      loop optimization, pressure scheduling), `VZeroUpper` insertion,
//      `select_x86_forms`, per-function invariant verification, and optional
//      single-function pair-rule fixed points in place on one `SelectedFunction`
//      at a time.

use std::sync::Arc;

use crate::selected_rewrites::structural_rewrites::{
    StructuralRewrite, require_applicable, selected_structural_rewrites,
};
use crate::selected_rewrites::vector_promotion::{
    BaselineAddressingScratch, EncodedScalarAnalyzeScratch, EncodedScalarObservation,
    EncodedScalarPlan, PackedPromotionConfig, PackedPromotionWorkerScratch,
    VZeroUpperFunctionSummary, VZeroUpperPlan, X86_FORM_FEATURES,
    normalize_baseline_addressing_one, observe_encoded_scalar_function,
    promote_and_simplify_one_function, select_x86_forms_for_function, solve_encoded_scalar_plan,
    summarize_vzeroupper_function, vzeroupper_followup_promotion_indices,
    vzeroupper_sparse_observation_indices,
};
use crate::selected_rewrites::{
    CompactLiveRangeStageError, MachineContexts, SelectedOptimizationInput,
    run_pre_allocation_optimizations, run_selected_lowering_optimizations,
    stage_optimized_live_ranges_compact,
};
use crate::{
    SelectedInstructionOptimizationError, availability_for_phase, compatible_allocation_recovery,
    executed_slice_phases, has_executed_selections, slice_selected,
};
use optimization_core::{
    Optimization, OptimizationExecutionPhase, OptimizationSelections, OptimizationWorkBudget,
};
use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::RegisterClassId;
use selected_instruction_analyses::feature_availability::analyze_feature_availability;
use selected_instruction_analyses::{
    AllocatorAvailabilityRequirement, PreparedAllocationLegality, SelectedOptimizationRecord,
    SelectedProgramView, ValidatedAllocatorAvailability, materialize_availability_for_environment,
    stage_optimized_allocation_legality_for_recovery_with_availability,
};
use selected_instructions::{
    SelectedConstraintKeys, SelectedFunction, SelectedInstruction, SelectedInstructionKind,
    SelectedInstructionPlan, SelectedProgram, SelectedProgramContracts, SelectedValueRanges,
    StagedOptimizedCustodyCore, terminator_instruction,
};
use semantic_vocabulary::MachineId;
use target::{Architecture, CpuFeature, TargetCpuFeaturePolicies, X86FeatureSet, X86TargetFeature};

/// Compact per-function x86 dispatch summary matching `feature_availability::X86DispatchSummary`.
pub struct X86FunctionDispatchSummary {
    machine: MachineId,
    probes: X86FeatureSet,
    entry_proof: bool,
    outgoing: Vec<(MachineId, X86FeatureSet, bool)>,
}

/// Summary captured during Pass 0 for one function, immediately before dropping
/// its `SelectedFunction`.
pub struct Stage05Pass0Summary {
    encoded_scalar: Option<EncodedScalarObservation>,
    x86_pre_dispatch: Option<X86FunctionDispatchSummary>,
    x86_post_avx_dispatch: Option<X86FunctionDispatchSummary>,
    vzeroupper: Option<VZeroUpperFunctionSummary>,
    needs_late_x86: bool,
    promoted_in_pass0: bool,
}

/// Deferred Pass-0 promotion update for one seed or `VZeroUpper` follow-up function.
pub struct Stage05DeferredPromotionUpdate {
    x86_post_avx_dispatch: Option<X86FunctionDispatchSummary>,
    vzeroupper: Option<VZeroUpperFunctionSummary>,
    needs_late_x86: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Pass0X86PromotionMode {
    None,
    /// Baseline SSE2 deployment with local CPUID probes: keep `ContractDeferral`
    /// active during the full Pass-0 scan, then re-select and promote ONLY the
    /// seed functions (local probes / pre-existing wide ops) and any minimal
    /// `VZeroUpper` follow-up subset.
    DeferredUntilSeed,
    /// Deployment already enables AVX globally: materialize contracts and promote
    /// during Pass 0 directly.
    EagerAll,
}

/// Per-worker scratch for Pass 0 observation.
pub struct Stage05Pass0Worker<'a> {
    encoded_scratch: EncodedScalarAnalyzeScratch,
    machines: MachineContexts<'a>,
    promote_scratch: PackedPromotionWorkerScratch,
    emit_rows: Option<crate::aegraph::EmitRows<'a>>,
}

/// Per-worker scratch for Pass 1 streaming Stage 05 optimization.
pub struct SelectedOptWorkerScratch<'a> {
    invariants: selected_instructions::SelectedInvariantScratch,
    baseline: BaselineAddressingScratch,
    machines: MachineContexts<'a>,
    promote: PackedPromotionWorkerScratch,
    aegraph: crate::aegraph::AeGraphBodyScratch,
    emit_rows: Option<crate::aegraph::EmitRows<'a>>,
}

/// Optional audit snapshots captured per function when `retain_stage_inputs` is requested.
pub struct RetainedFunctionStage05Snapshots {
    pub initial: SelectedFunction,
    pub initial_value_ranges: Option<Arc<SelectedValueRanges>>,
    pub after_addressing: SelectedFunction,
    pub after_addressing_value_ranges: Option<Arc<SelectedValueRanges>>,
    pub after_structural: SelectedFunction,
    pub after_structural_value_ranges: Option<Arc<SelectedValueRanges>>,
    // Only pair rewrites can change the structural output before allocation.
    // Keep the result and its own ID space together, even if no proofs remain.
    after_pair_rules: Option<RetainedPairRewrite>,
}

struct RetainedPairRewrite {
    function: Arc<SelectedFunction>,
    ranges: Option<Arc<SelectedValueRanges>>,
}

/// Output of streaming Stage 05 for one function.
pub struct OptimizedFunctionOutput {
    pub function: SelectedFunction,
    pub final_value_ranges: Option<Arc<SelectedValueRanges>>,
    pub instruction_count: u64,
    pub has_structural_changes: bool,
    pub pair_rule_phase: Option<OptimizationExecutionPhase>,
    pub pair_rule_transformations: Vec<register_homes::PostAllocationSelectedTransformation>,
    pub snapshots: Option<RetainedFunctionStage05Snapshots>,
}

struct SolvedX86Features {
    /// Entry features for `PackedVectorPromotion` (`Avx512vl | Avx512f | Avx512bw | Avx512dq | Avx2`).
    promotion_entries: Vec<X86FeatureSet>,
    /// Entry features for late x86 passes (`Avx512f | Avx512bw | Avx2 | Bmi2`).
    late_x86_entries: Vec<X86FeatureSet>,
    /// Entry features for `select_x86_forms` (see `X86_FORM_FEATURES`).
    x86_forms_entries: Vec<X86FeatureSet>,
    /// Entry features for `GraphSearch` (`Avx512vl`).
    graph_search_entries: Vec<X86FeatureSet>,
    /// Entry features for `LoopOptimization` (`Avx2 | Avx512f | Avx512vl | Avx512bw | Avx512dq`).
    loop_opt_entries: Vec<X86FeatureSet>,
    /// Exact `frame_avx_entries` (`use_vex_xmm_saves` / `entry_avx_proven`) per function.
    use_vex_xmm_saves: Vec<bool>,
    run_late_x86: bool,
}

pub struct PreparedSelectedOptimization {
    target: target::NativeTarget,
    psi: terminal_psi::TerminalPsiIdentity,
    entry: MachineId,
    work_schedule: semantic_vocabulary::WorkScheduleIdentity,
    optimization_unit: optimization_core::OptimizationUnitIdentity,
    custody: StagedOptimizedCustodyCore,
    register_environment: ValidatedTargetRegisterEnvironment,
    selections: OptimizationSelections,
    budget_per_pass: OptimizationWorkBudget,
    base_contracts: Arc<SelectedProgramContracts>,
    ordered_machines: Vec<MachineId>,
    rewrites: Vec<StructuralRewrite>,
    has_packed_vector: bool,
    merged_search_policy: Option<crate::aegraph::dp_extract::SearchPolicy>,
    packed_config: Option<PackedPromotionConfig>,
    keys: SelectedConstraintKeys,
    gpr64_class: Option<RegisterClassId>,
    vec256_class: Option<RegisterClassId>,
    run_baseline_addressing: bool,
    normalize_scalar: bool,
    allow_address_offset_fold: bool,
    executed_phase: Option<(
        OptimizationExecutionPhase,
        AllocatorAvailabilityRequirement,
        ValidatedAllocatorAvailability,
    )>,
    x86_policies: Option<TargetCpuFeaturePolicies>,
    has_any_x86_probe: bool,
    pass0_x86_promotion: Pass0X86PromotionMode,
    encoded_scalar_plan: Option<EncodedScalarPlan>,
    x86_features: Option<SolvedX86Features>,
    vzeroupper_plan: Option<VZeroUpperPlan>,
}

impl PreparedSelectedOptimization {
    #[allow(clippy::too_many_arguments)]
    pub fn prepare(
        target: target::NativeTarget,
        psi: terminal_psi::TerminalPsiIdentity,
        entry: MachineId,
        work_schedule: semantic_vocabulary::WorkScheduleIdentity,
        optimization_unit: optimization_core::OptimizationUnitIdentity,
        custody: StagedOptimizedCustodyCore,
        register_environment: ValidatedTargetRegisterEnvironment,
        selections: OptimizationSelections,
        budget_per_pass: OptimizationWorkBudget,
        base_contracts: Arc<SelectedProgramContracts>,
        ordered_machines: Vec<MachineId>,
        has_any_x86_probe: bool,
    ) -> Result<Self, SelectedInstructionOptimizationError> {
        if custody.register_environment != register_environment.identity() {
            return Err(SelectedInstructionOptimizationError::StructuralRewrite(
                crate::StructuralRewriteError::custody_because(
                    "the register environment is not the one selection used",
                ),
            ));
        }
        let rewrites = selected_structural_rewrites(&selections);
        require_applicable(&rewrites, &register_environment)
            .map_err(SelectedInstructionOptimizationError::StructuralRewrite)?;
        if !rewrites.is_empty() && target != register_environment.target() {
            return Err(SelectedInstructionOptimizationError::StructuralRewrite(
                crate::StructuralRewriteError::custody_because(
                    "the register environment names another target",
                ),
            ));
        }

        let has_packed_vector = rewrites.contains(&StructuralRewrite::PackedVectorPromotion)
            && base_contracts.allows_opportunistic_vector_registers();
        let merged_search_policy = has_packed_vector
            .then(|| {
                rewrites.iter().find_map(|rewrite| match *rewrite {
                    StructuralRewrite::GraphSearch(policy) => Some(policy),
                    StructuralRewrite::ScalarCleanup
                    | StructuralRewrite::PackedVectorPromotion
                    | StructuralRewrite::ReductionReassociation
                    | StructuralRewrite::LoopOptimization
                    | StructuralRewrite::PressureAwareScheduling => None,
                })
            })
            .flatten();
        let packed_config = if has_packed_vector {
            Some(
                PackedPromotionConfig::new(&register_environment)
                    .map_err(SelectedInstructionOptimizationError::StructuralRewrite)?,
            )
        } else {
            None
        };

        let keys = register_environment.selected_keys();
        let gpr64_class = register_environment
            .constraint(keys.materialize_i64)
            .and_then(|row| row.operands.first())
            .map(|operand| operand.class);
        let vec256_class = if target.architecture == Architecture::X86_64 {
            register_environment
                .physical()
                .model()
                .view_named("ymm0")
                .map(|view| view.class)
        } else {
            None
        };

        let run_baseline_addressing = selections.contains(Optimization::SelectedScalarCleanup)
            && matches!(
                register_environment.physical().model().architecture,
                Architecture::X86_64 | Architecture::Aarch64
            )
            && !selections.contains(Optimization::SelectedPackedVectorPromotion)
            && gpr64_class.is_some();
        let normalize_scalar = selections.as_slice().iter().all(|rule| {
            matches!(
                rule,
                Optimization::SelectedScalarCleanup
                    | Optimization::SelectedReductionReassociation
                    | Optimization::SelectedPressureAwareScheduling
                    | Optimization::AdvancedSpillRecovery
                    | Optimization::RematerializationAlternatives
                    | Optimization::SimultaneousObstructionCoverage
                    | Optimization::SelectedBoundedExactExtraction
                    | Optimization::SelectedPlacementRevisiting
                    | Optimization::SelectedExtendedSearchBudget
                    | Optimization::SelectedRegionLookback
            )
        });
        let allow_address_offset_fold =
            !selections.contains(Optimization::SelectedAddressOffsetFold);

        let executed_phase = if has_executed_selections(&selections) {
            if !compatible_allocation_recovery(&selections) {
                return Err(SelectedInstructionOptimizationError::UnsupportedComposition);
            }
            let mut executed =
                executed_slice_phases().filter(|phase| slice_selected(&selections, *phase));
            let phase = executed
                .next()
                .expect("executed selections exist past identity check");
            if executed.next().is_some() {
                return Err(SelectedInstructionOptimizationError::UnsupportedComposition);
            }
            let availability_req = availability_for_phase(phase)?;
            let ordinary_availability = materialize_availability_for_environment(
                &register_environment,
                availability_req,
                false,
            )
            .map_err(SelectedInstructionOptimizationError::Legality)?;
            Some((phase, availability_req, ordinary_availability))
        } else {
            None
        };

        let deployment = base_contracts.x86_deployment_features().with_implied();
        let x86_policies = if target.architecture == Architecture::X86_64 {
            let profile = base_contracts
                .profile()
                .unwrap_or(target::TargetProfile::LinuxX64);
            target::target_cpu_feature_policies(profile, deployment, &[])
                .ok()
                .flatten()
        } else {
            None
        };
        let pass0_x86_promotion =
            if target.architecture == Architecture::X86_64 && has_packed_vector {
                if deployment.contains(X86TargetFeature::Avx) {
                    Pass0X86PromotionMode::EagerAll
                } else if has_any_x86_probe {
                    Pass0X86PromotionMode::DeferredUntilSeed
                } else {
                    Pass0X86PromotionMode::None
                }
            } else {
                Pass0X86PromotionMode::None
            };

        Ok(Self {
            target,
            psi,
            entry,
            work_schedule,
            optimization_unit,
            custody,
            register_environment,
            selections,
            budget_per_pass,
            base_contracts,
            ordered_machines,
            rewrites,
            has_packed_vector,
            merged_search_policy,
            packed_config,
            keys,
            gpr64_class,
            vec256_class,
            run_baseline_addressing,
            normalize_scalar,
            allow_address_offset_fold,
            executed_phase,
            x86_policies,
            has_any_x86_probe,
            pass0_x86_promotion,
            encoded_scalar_plan: None,
            x86_features: None,
            vzeroupper_plan: None,
        })
    }

    /// True if Stage 05 needs Pass 0 to observe selected functions before Pass 1 starts.
    pub fn needs_pass0(&self) -> bool {
        self.has_packed_vector
            || (self.target.architecture == Architecture::X86_64 && self.has_any_x86_probe)
    }

    pub fn has_packed_vector(&self) -> bool {
        self.has_packed_vector
    }

    pub fn needs_x86_probe_pass0(&self) -> bool {
        self.target.architecture == Architecture::X86_64 && self.has_any_x86_probe
    }

    /// True when `solve_encoded_scalar_plan` marks every function externally
    /// callable before inspecting call sites, so cross-function parameter
    /// codec propagation is unconditionally `Top` and Pass 0 only needs to
    /// select functions that may emit `LoadEncodedScalar`/`StoreEncodedScalar`
    /// plus their forward `local_passed_to_call` callee closure.
    pub fn encoded_scalar_all_externally_callable(&self) -> bool {
        let Some(execution) = self.base_contracts.execution() else {
            return true;
        };
        execution
            .callable_invocations()
            .invocations
            .iter()
            .any(|reached| !reached.targets_are_resolved())
    }

    /// Synthesizes an exact Pass-0 summary for a function statically proved to
    /// have neither encoded-scalar ops nor local x86 feature probes/wide ops.
    pub fn synthetic_sparse_pass0_summary(
        &self,
        sorted_index: usize,
        direct_callees: &[usize],
        has_indirect_call: bool,
    ) -> Stage05Pass0Summary {
        let machine = self.ordered_machines[sorted_index];
        let encoded_scalar = self.has_packed_vector.then(EncodedScalarObservation::empty);
        let x86_pre_dispatch = (self.target.architecture == Architecture::X86_64
            && self.has_any_x86_probe)
            .then(|| X86FunctionDispatchSummary {
                machine,
                probes: X86FeatureSet::EMPTY,
                entry_proof: false,
                outgoing: direct_callees
                    .iter()
                    .map(|&callee_idx| {
                        (
                            self.ordered_machines[callee_idx],
                            X86FeatureSet::EMPTY,
                            false,
                        )
                    })
                    .collect(),
            });
        let vzeroupper = (self.pass0_x86_promotion == Pass0X86PromotionMode::DeferredUntilSeed)
            .then(|| VZeroUpperFunctionSummary {
                machine,
                directly_dirty: false,
                direct_callees: direct_callees.to_vec(),
                tail_callees: Vec::new(),
                has_indirect_call,
                external_win64: false,
                touches_non_gpr: false,
                saves_xmm_for_call: false,
                has_vzeroupper_barrier_inst: false,
            });
        Stage05Pass0Summary {
            encoded_scalar,
            x86_pre_dispatch,
            x86_post_avx_dispatch: None,
            vzeroupper,
            needs_late_x86: false,
            promoted_in_pass0: false,
        }
    }

    /// One exact fixpoint step of unobserved callees reachable along
    /// `local_passed_to_call -> param_forwarded*` edges from observed
    /// `has_encoded_scalar` functions, keeping `param_mutated_at_8` and
    /// `local_safe` bit-exact without walking unrelated call-graph subtrees.
    pub fn pass0_encoded_scalar_callee_indices(
        &self,
        summaries: &[Stage05Pass0Summary],
        observed: &[bool],
        tracked_callees: &mut [bool],
    ) -> Vec<usize> {
        if !self.has_packed_vector {
            return Vec::new();
        }
        let function_count = summaries.len();
        let mut stack = Vec::new();
        for (index, summary) in summaries.iter().enumerate() {
            if !observed[index] {
                continue;
            }
            let Some(obs) = summary.encoded_scalar.as_ref() else {
                continue;
            };
            obs.direct_local_passed_callees(&mut stack);
            if tracked_callees[index] {
                obs.direct_param_forwarded_callees(&mut stack);
            }
        }
        let mut needed = Vec::new();
        while let Some(callee) = stack.pop() {
            if callee >= function_count || tracked_callees[callee] {
                continue;
            }
            tracked_callees[callee] = true;
            if !observed[callee] {
                needed.push(callee);
            } else if let Some(obs) = summaries[callee].encoded_scalar.as_ref() {
                obs.direct_param_forwarded_callees(&mut stack);
            }
        }
        needed.sort_unstable();
        needed
    }

    /// Exact unobserved functions whose `VZeroUpperFunctionSummary` can still
    /// influence `VZeroUpperPlan::solve` after seed promotion.
    pub fn pass0_sparse_vzeroupper_observation_indices(
        &self,
        summaries: &[Stage05Pass0Summary],
        observed: &[bool],
    ) -> Vec<usize> {
        if self.pass0_x86_promotion != Pass0X86PromotionMode::DeferredUntilSeed {
            return Vec::new();
        }
        if !summaries.iter().any(|summary| {
            summary
                .vzeroupper
                .as_ref()
                .is_some_and(|upper| upper.directly_dirty)
        }) {
            return Vec::new();
        }
        let function_count = summaries.len();
        let mut post_avx_dispatch = Vec::with_capacity(function_count);
        let mut vzu_summaries = Vec::with_capacity(function_count);
        for summary in summaries {
            if let Some(dispatch) = summary
                .x86_post_avx_dispatch
                .as_ref()
                .or(summary.x86_pre_dispatch.as_ref())
            {
                post_avx_dispatch.push(dispatch);
            }
            let Some(vzu) = summary.vzeroupper.as_ref() else {
                return Vec::new();
            };
            vzu_summaries.push(vzu);
        }
        let deployment = self.base_contracts.x86_deployment_features().with_implied();
        let entry_avx_proven = if deployment.contains(X86TargetFeature::Avx) {
            vec![true; function_count]
        } else {
            let after = DispatchProofs::new(&post_avx_dispatch, &self.base_contracts);
            if after.graph.entry_vector.is_empty() {
                vec![false; function_count]
            } else {
                after.into_frame_avx()
            }
        };
        let owned_summaries: Vec<VZeroUpperFunctionSummary> = vzu_summaries
            .into_iter()
            .map(|summary| VZeroUpperFunctionSummary {
                machine: summary.machine,
                directly_dirty: summary.directly_dirty,
                direct_callees: summary.direct_callees.clone(),
                tail_callees: summary.tail_callees.clone(),
                has_indirect_call: summary.has_indirect_call,
                external_win64: summary.external_win64,
                touches_non_gpr: summary.touches_non_gpr,
                saves_xmm_for_call: summary.saves_xmm_for_call,
                has_vzeroupper_barrier_inst: summary.has_vzeroupper_barrier_inst,
            })
            .collect();
        vzeroupper_sparse_observation_indices(
            &owned_summaries,
            observed,
            &entry_avx_proven,
            Some(&self.base_contracts),
        )
    }

    /// True if the initial whole-body Pass 0 scan needs materialized
    /// provenance/structural contracts. Baseline SSE2 deployments with CPUID
    /// probes defer Stage 05 promotion to the tiny seed/follow-up re-selection
    /// pass so the whole-body Pass 0 scan keeps contract deferral enabled.
    pub fn pass0_needs_materialized_contracts(&self) -> bool {
        self.pass0_x86_promotion == Pass0X86PromotionMode::EagerAll
    }

    /// True if Pass 0 deferred x86 Stage-05 promotion to targeted re-selection
    /// of probe/wide seeds and any minimal `VZeroUpper` follow-up subset.
    pub fn needs_deferred_pass0_x86_promotion(&self) -> bool {
        self.pass0_x86_promotion == Pass0X86PromotionMode::DeferredUntilSeed
    }

    pub fn has_structural_rewrites(&self) -> bool {
        !self.rewrites.is_empty()
    }

    pub fn executed_phase(&self) -> Option<OptimizationExecutionPhase> {
        self.executed_phase.as_ref().map(|(phase, _, _)| *phase)
    }

    pub fn new_pass0_worker(&self) -> Stage05Pass0Worker<'_> {
        let arch = self.register_environment.target().architecture;
        let emit_rows = matches!(arch, Architecture::Aarch64 | Architecture::X86_64)
            .then(|| {
                crate::aegraph::EmitRows::resolve(&self.register_environment, &self.keys, arch)
            })
            .flatten();
        Stage05Pass0Worker {
            encoded_scratch: EncodedScalarAnalyzeScratch::default(),
            machines: MachineContexts::new(&self.base_contracts, &self.register_environment),
            promote_scratch: PackedPromotionWorkerScratch::default(),
            emit_rows,
        }
    }

    pub fn new_worker_scratch(&self) -> SelectedOptWorkerScratch<'_> {
        let arch = self.register_environment.target().architecture;
        let emit_rows = matches!(arch, Architecture::Aarch64 | Architecture::X86_64)
            .then(|| {
                crate::aegraph::EmitRows::resolve(&self.register_environment, &self.keys, arch)
            })
            .flatten();
        SelectedOptWorkerScratch {
            invariants: selected_instructions::SelectedInvariantScratch::new(),
            baseline: BaselineAddressingScratch::default(),
            machines: MachineContexts::new(&self.base_contracts, &self.register_environment),
            promote: PackedPromotionWorkerScratch::default(),
            aegraph: crate::aegraph::AeGraphBodyScratch::default(),
            emit_rows,
        }
    }

    /// Observes one Pass-0 selected function, extracting tiny summaries and
    /// immediately discarding any temporary rewritten copy.
    pub fn observe_pass0_function(
        &self,
        worker: &mut Stage05Pass0Worker<'_>,
        _sorted_index: usize,
        mut function: SelectedFunction,
        mut selected_value_ranges: Option<Arc<SelectedValueRanges>>,
    ) -> Result<Stage05Pass0Summary, SelectedInstructionOptimizationError> {
        let encoded_scalar = self.has_packed_vector.then(|| {
            observe_encoded_scalar_function(
                &function,
                &self.ordered_machines,
                &mut worker.encoded_scratch,
            )
        });

        let x86_pre_dispatch =
            if self.target.architecture == Architecture::X86_64 && self.has_any_x86_probe {
                Some(summarize_x86_dispatch(&function, self.x86_policies, None))
            } else {
                None
            };

        let mut x86_post_avx_dispatch = None;
        let mut vzeroupper = None;
        let mut needs_late_x86 = false;
        let mut promoted_in_pass0 = false;
        match self.pass0_x86_promotion {
            Pass0X86PromotionMode::None => {}
            Pass0X86PromotionMode::DeferredUntilSeed => {
                // Capture the pre-promotion `VZeroUpper` summary without running
                // Stage 05 promotion yet; seed and follow-up indices are promoted
                // afterward with materialized contracts.
                let external_win64 = worker.machines.calling_policy(&function)
                    == Some(calling_conventions::CallingPolicy::MicrosoftX64);
                vzeroupper = summarize_vzeroupper_function(
                    &function,
                    &self.ordered_machines,
                    external_win64,
                    &self.register_environment,
                    &self.keys,
                );
            }
            Pass0X86PromotionMode::EagerAll => {
                if let Some(config) = &self.packed_config {
                    let deployment = self.base_contracts.x86_deployment_features().with_implied();
                    let outcome = promote_and_simplify_one_function(
                        &mut function,
                        X86FeatureSet::EMPTY,
                        X86FeatureSet::EMPTY,
                        deployment.contains(X86TargetFeature::Avx512f)
                            || deployment.contains(X86TargetFeature::Avx2)
                            || deployment.contains(X86TargetFeature::Bmi2),
                        &self.base_contracts,
                        &mut selected_value_ranges,
                        config,
                        &self.register_environment,
                        self.merged_search_policy,
                        worker.emit_rows.as_ref(),
                        &mut worker.machines,
                        &mut worker.promote_scratch,
                        None,
                    )
                    .map_err(SelectedInstructionOptimizationError::StructuralRewrite)?;
                    needs_late_x86 = outcome.late_x86_rewrites;
                    x86_post_avx_dispatch = Some(summarize_x86_dispatch(
                        &function,
                        self.x86_policies,
                        self.vec256_class,
                    ));
                    vzeroupper = summarize_vzeroupper_function(
                        &function,
                        &self.ordered_machines,
                        outcome.external_win64,
                        &self.register_environment,
                        &self.keys,
                    );
                    promoted_in_pass0 = true;
                }
            }
        }

        Ok(Stage05Pass0Summary {
            encoded_scalar,
            x86_pre_dispatch,
            x86_post_avx_dispatch,
            vzeroupper,
            needs_late_x86,
            promoted_in_pass0,
        })
    }

    /// Returns the sorted function indices that carry a local x86 CPUID probe or
    /// pre-existing wide vector operation and therefore require Pass-0 Stage-05
    /// promotion with materialized contracts.
    pub fn pass0_seed_promotion_indices(&self, summaries: &[Stage05Pass0Summary]) -> Vec<usize> {
        if self.pass0_x86_promotion != Pass0X86PromotionMode::DeferredUntilSeed {
            return Vec::new();
        }
        summaries
            .iter()
            .enumerate()
            .filter_map(|(index, summary)| {
                if summary.promoted_in_pass0 {
                    return None;
                }
                let has_local_probe = summary
                    .x86_pre_dispatch
                    .as_ref()
                    .is_some_and(|dispatch| !dispatch.probes.is_empty());
                let already_dirty = summary
                    .vzeroupper
                    .as_ref()
                    .is_some_and(|upper| upper.directly_dirty);
                (has_local_probe || already_dirty).then_some(index)
            })
            .collect()
    }

    /// After seed promotion has finished, returns the exact minimal set of
    /// remaining unpromoted functions whose local `touches_non_gpr` or barrier
    /// flags could still affect `VZeroUpperPlan::solve`.
    pub fn pass0_vzeroupper_followup_indices(
        &self,
        summaries: &[Stage05Pass0Summary],
    ) -> Vec<usize> {
        if self.pass0_x86_promotion != Pass0X86PromotionMode::DeferredUntilSeed {
            return Vec::new();
        }
        if !summaries.iter().any(|summary| {
            summary
                .vzeroupper
                .as_ref()
                .is_some_and(|upper| upper.directly_dirty)
        }) {
            return Vec::new();
        }
        let function_count = summaries.len();
        let mut post_avx_dispatch = Vec::with_capacity(function_count);
        let mut vzu_summaries = Vec::with_capacity(function_count);
        let mut promoted = Vec::with_capacity(function_count);
        for summary in summaries {
            if let Some(dispatch) = summary
                .x86_post_avx_dispatch
                .as_ref()
                .or(summary.x86_pre_dispatch.as_ref())
            {
                post_avx_dispatch.push(dispatch);
            }
            let Some(vzu) = summary.vzeroupper.as_ref() else {
                return Vec::new();
            };
            vzu_summaries.push(vzu);
            promoted.push(summary.promoted_in_pass0);
        }
        let deployment = self.base_contracts.x86_deployment_features().with_implied();
        let entry_avx_proven = if deployment.contains(X86TargetFeature::Avx) {
            vec![true; function_count]
        } else {
            let after = DispatchProofs::new(&post_avx_dispatch, &self.base_contracts);
            if after.graph.entry_vector.is_empty() {
                vec![false; function_count]
            } else {
                after.into_frame_avx()
            }
        };
        let owned_summaries: Vec<VZeroUpperFunctionSummary> = vzu_summaries
            .into_iter()
            .map(|summary| VZeroUpperFunctionSummary {
                machine: summary.machine,
                directly_dirty: summary.directly_dirty,
                direct_callees: summary.direct_callees.clone(),
                tail_callees: summary.tail_callees.clone(),
                has_indirect_call: summary.has_indirect_call,
                external_win64: summary.external_win64,
                touches_non_gpr: summary.touches_non_gpr,
                saves_xmm_for_call: summary.saves_xmm_for_call,
                has_vzeroupper_barrier_inst: summary.has_vzeroupper_barrier_inst,
            })
            .collect();
        vzeroupper_followup_promotion_indices(
            &owned_summaries,
            &promoted,
            &entry_avx_proven,
            Some(&self.base_contracts),
        )
    }

    /// Runs Pass-0 Stage-05 promotion on one re-selected seed or follow-up
    /// function (with materialized contracts) and returns its updated summaries.
    pub fn promote_pass0_function(
        &self,
        worker: &mut Stage05Pass0Worker<'_>,
        _sorted_index: usize,
        mut function: SelectedFunction,
        mut selected_value_ranges: Option<Arc<SelectedValueRanges>>,
    ) -> Result<Stage05DeferredPromotionUpdate, SelectedInstructionOptimizationError> {
        let Some(config) = &self.packed_config else {
            return Ok(Stage05DeferredPromotionUpdate {
                x86_post_avx_dispatch: None,
                vzeroupper: None,
                needs_late_x86: false,
            });
        };
        let deployment = self.base_contracts.x86_deployment_features().with_implied();
        let outcome = promote_and_simplify_one_function(
            &mut function,
            X86FeatureSet::EMPTY,
            X86FeatureSet::EMPTY,
            deployment.contains(X86TargetFeature::Avx512f)
                || deployment.contains(X86TargetFeature::Avx2)
                || deployment.contains(X86TargetFeature::Bmi2),
            &self.base_contracts,
            &mut selected_value_ranges,
            config,
            &self.register_environment,
            self.merged_search_policy,
            worker.emit_rows.as_ref(),
            &mut worker.machines,
            &mut worker.promote_scratch,
            None,
        )
        .map_err(SelectedInstructionOptimizationError::StructuralRewrite)?;
        let x86_post_avx_dispatch = Some(summarize_x86_dispatch(
            &function,
            self.x86_policies,
            self.vec256_class,
        ));
        let vzeroupper = summarize_vzeroupper_function(
            &function,
            &self.ordered_machines,
            outcome.external_win64,
            &self.register_environment,
            &self.keys,
        );
        Ok(Stage05DeferredPromotionUpdate {
            x86_post_avx_dispatch,
            vzeroupper,
            needs_late_x86: outcome.late_x86_rewrites,
        })
    }

    /// Applies deferred Pass-0 promotion updates in place before `finalize_pass0`.
    pub fn apply_pass0_promotion_updates(
        &self,
        summaries: &mut [Stage05Pass0Summary],
        updates: Vec<(usize, Stage05DeferredPromotionUpdate)>,
    ) {
        for (sorted_index, update) in updates {
            let slot = &mut summaries[sorted_index];
            slot.x86_post_avx_dispatch = update.x86_post_avx_dispatch;
            slot.vzeroupper = update.vzeroupper;
            slot.needs_late_x86 = update.needs_late_x86;
            slot.promoted_in_pass0 = true;
        }
    }

    /// Solves global Pass-0 summaries (`EncodedScalarPlan`, x86 entry feature
    /// proofs, `use_vex_xmm_saves`, and `VZeroUpperPlan`) once before Pass 1.
    pub fn finalize_pass0(&mut self, mut summaries: Vec<Stage05Pass0Summary>) {
        let function_count = self.ordered_machines.len();
        let mut encoded_obs = Vec::with_capacity(if self.has_packed_vector {
            summaries.len()
        } else {
            0
        });
        let mut pre_dispatch = Vec::new();
        let mut post_avx_dispatch = Vec::new();
        let mut vzu_summaries = Vec::new();
        let mut any_late_x86 = false;
        let mut changed_dispatch = false;
        for summary in &mut summaries {
            if let Some(obs) = summary.encoded_scalar.take() {
                encoded_obs.push(obs);
            }
            if let Some(dispatch) = summary.x86_pre_dispatch.as_ref() {
                pre_dispatch.push(dispatch);
            }
            changed_dispatch |= summary.x86_post_avx_dispatch.is_some();
            if let Some(dispatch) = summary
                .x86_post_avx_dispatch
                .as_ref()
                .or(summary.x86_pre_dispatch.as_ref())
            {
                post_avx_dispatch.push(dispatch);
            }
            if let Some(vzu) = summary.vzeroupper.take() {
                vzu_summaries.push(vzu);
            }
            any_late_x86 |= summary.needs_late_x86;
        }

        if self.has_packed_vector
            && !encoded_obs.is_empty()
            && let Some(config) = &self.packed_config
        {
            self.encoded_scalar_plan = solve_encoded_scalar_plan(
                encoded_obs,
                &self.ordered_machines,
                Some(&self.base_contracts),
                &self.register_environment,
                &config.keys,
                config.gpr64_class,
            );
        }

        if self.target.architecture == Architecture::X86_64 {
            let deployment = self.base_contracts.x86_deployment_features().with_implied();
            let run_late_x86 = any_late_x86
                || deployment.contains(X86TargetFeature::Avx512f)
                || deployment.contains(X86TargetFeature::Avx2)
                || deployment.contains(X86TargetFeature::Bmi2);

            // Only promotion can change the graph between these consumers.
            // A stage without new summaries reuses the previous graph's proofs.
            let vector_features = &[
                X86TargetFeature::Avx512vl,
                X86TargetFeature::Avx512f,
                X86TargetFeature::Avx512bw,
                X86TargetFeature::Avx512dq,
                X86TargetFeature::Avx2,
            ];
            let late_features: &[X86TargetFeature] = if run_late_x86 {
                &[
                    X86TargetFeature::Avx512f,
                    X86TargetFeature::Avx512bw,
                    X86TargetFeature::Avx2,
                    X86TargetFeature::Bmi2,
                ]
            } else {
                &[]
            };
            let mut before = DispatchProofs::new(&pre_dispatch, &self.base_contracts);
            let promotion_entries = before.entries(vector_features, function_count);
            let graph_search_entries =
                before.entries(&[X86TargetFeature::Avx512vl], function_count);
            let mut after = if !changed_dispatch {
                before
            } else {
                DispatchProofs::new(&post_avx_dispatch, &self.base_contracts)
            };
            let late_x86_entries = after.entries(late_features, function_count);
            let x86_forms_entries = after.entries(X86_FORM_FEATURES, function_count);
            let loop_opt_entries = after.entries(vector_features, function_count);
            // The frame also accepts unconditionally executed AVX instructions,
            // even when no explicit run-time feature probe is present.
            let use_vex_xmm_saves = if deployment.contains(X86TargetFeature::Avx) {
                vec![true; function_count]
            } else if after.graph.entry_vector.is_empty() {
                vec![false; function_count]
            } else {
                after.into_frame_avx()
            };

            if !vzu_summaries.is_empty() {
                self.vzeroupper_plan = VZeroUpperPlan::solve(
                    &vzu_summaries,
                    &use_vex_xmm_saves,
                    Some(&self.base_contracts),
                    self.ordered_machines.clone(),
                );
            }

            self.x86_features = Some(SolvedX86Features {
                promotion_entries,
                late_x86_entries,
                x86_forms_entries,
                graph_search_entries,
                loop_opt_entries,
                use_vex_xmm_saves,
                run_late_x86,
            });
        }
    }

    /// Returns whether `function[sorted_index]` is AVX-proven for Stage 06 frame
    /// layout (`use_vex_xmm_saves`) and Stage 08 VEX-128 promotion.
    pub fn use_vex_xmm_saves(&self, sorted_index: usize) -> bool {
        if let Some(features) = &self.x86_features {
            features
                .use_vex_xmm_saves
                .get(sorted_index)
                .copied()
                .unwrap_or(false)
        } else {
            self.target.architecture == Architecture::X86_64
                && self
                    .base_contracts
                    .x86_deployment_features()
                    .with_implied()
                    .contains(X86TargetFeature::Avx)
        }
    }

    /// Runs Stage 05 on one streamed `SelectedFunction` in place.
    pub fn optimize_function(
        &self,
        sorted_index: usize,
        mut function: SelectedFunction,
        mut selected_value_ranges: Option<Arc<SelectedValueRanges>>,
        capture_snapshots: bool,
        scratch: &mut SelectedOptWorkerScratch<'_>,
        slab: &mut selected_instructions::SelSlab,
    ) -> Result<OptimizedFunctionOutput, SelectedInstructionOptimizationError> {
        let initial_snapshot =
            capture_snapshots.then(|| (function.clone(), selected_value_ranges.clone()));

        if self.run_baseline_addressing
            && let Some(gpr64_class) = self.gpr64_class
        {
            normalize_baseline_addressing_one(
                &mut function,
                &self.base_contracts,
                &mut selected_value_ranges,
                &self.register_environment,
                &self.keys,
                gpr64_class,
                self.normalize_scalar,
                self.allow_address_offset_fold,
                &mut scratch.baseline,
            );
        }
        let after_addressing_snapshot =
            capture_snapshots.then(|| (function.clone(), selected_value_ranges.clone()));

        let mut structural_changed = !self.rewrites.is_empty();
        let requires_assembly_sequence = self
            .base_contracts
            .function_abi(function.machine)
            .is_some_and(|abi| {
                abi.assembly_verbatim
                    || abi.assembly_return.is_some()
                    || abi.assembly_hardware_entry.is_some()
            });

        for &rewrite in &self.rewrites {
            if rewrite == StructuralRewrite::ScalarCleanup {
                continue;
            }
            if self.merged_search_policy.is_some()
                && matches!(rewrite, StructuralRewrite::GraphSearch(_))
            {
                continue;
            }
            match rewrite {
                StructuralRewrite::ScalarCleanup => {}
                StructuralRewrite::PackedVectorPromotion => {
                    if !self.has_packed_vector {
                        continue;
                    }
                    let Some(config) = &self.packed_config else {
                        continue;
                    };
                    let mut mutated = false;
                    if let Some(plan) = &self.encoded_scalar_plan {
                        mutated |= plan.specialize_function(
                            sorted_index,
                            &mut function,
                            &self.register_environment,
                            &config.keys,
                            config.gpr64_class,
                        );
                    }
                    let (promo_entry, late_entry, run_late_x86) = self
                        .x86_features
                        .as_ref()
                        .map_or((X86FeatureSet::EMPTY, X86FeatureSet::EMPTY, false), |f| {
                            (
                                f.promotion_entries[sorted_index],
                                f.late_x86_entries[sorted_index],
                                f.run_late_x86,
                            )
                        });
                    let outcome = promote_and_simplify_one_function(
                        &mut function,
                        promo_entry,
                        late_entry,
                        run_late_x86,
                        &self.base_contracts,
                        &mut selected_value_ranges,
                        config,
                        &self.register_environment,
                        self.merged_search_policy,
                        scratch.emit_rows.as_ref(),
                        &mut scratch.machines,
                        &mut scratch.promote,
                        (!capture_snapshots).then_some(&mut *slab),
                    )
                    .map_err(SelectedInstructionOptimizationError::StructuralRewrite)?;
                    mutated |= outcome.may_have_mutated;
                    if let Some(vzu) = &self.vzeroupper_plan {
                        mutated |= vzu.apply_to_function(
                            sorted_index,
                            &mut function,
                            &self.register_environment,
                            &self.keys,
                        );
                    }
                    structural_changed |= mutated;
                }
                StructuralRewrite::GraphSearch(policy) => {
                    if requires_assembly_sequence {
                        continue;
                    }
                    let Some(gpr64_class) = self.gpr64_class else {
                        return Err(SelectedInstructionOptimizationError::StructuralRewrite(
                            crate::StructuralRewriteError::MissingConstraint(
                                self.keys.materialize_i64,
                            ),
                        ));
                    };
                    let entry = self
                        .x86_features
                        .as_ref()
                        .map_or(X86FeatureSet::EMPTY, |f| {
                            f.graph_search_entries[sorted_index]
                        });
                    let mut model =
                        crate::aegraph::dp_extract::TargetCostModel::for_target_and_profile(
                            self.register_environment.target(),
                            self.base_contracts
                                .effective_microarch_profile(self.register_environment.target()),
                        );
                    model.search = policy.resolved();
                    if let Some(machine) = scratch.machines.for_function(&function, entry) {
                        let ranges = crate::aegraph::EntryRanges::for_streamed_machine(
                            &self.base_contracts,
                            function.machine,
                            selected_value_ranges.as_deref(),
                        );
                        if scratch.aegraph.optimize_function(
                            &mut function,
                            crate::aegraph::AeGraphTarget {
                                environment: &self.register_environment,
                                keys: &self.keys,
                                gpr64_class,
                                proved_value_ranges: ranges,
                                model: &model,
                                machine,
                                known_has_candidate: false,
                                emit_rows: scratch.emit_rows.as_ref(),
                            },
                        ) {
                            selected_instructions::compaction::compact_with_ranges(
                                &mut function,
                                selected_value_ranges.as_mut().map(Arc::make_mut),
                            );
                        }
                    }
                }
                StructuralRewrite::ReductionReassociation
                | StructuralRewrite::PressureAwareScheduling => {
                    let before = (rewrite == StructuralRewrite::ReductionReassociation
                        && selected_value_ranges.is_some()
                        && !function.calls.is_empty())
                    .then(|| function.blocks.clone());
                    let changed = crate::pressure_order::apply_with_capacity(
                        std::slice::from_mut(&mut function),
                        crate::pressure_order::Mode {
                            schedule: rewrite == StructuralRewrite::PressureAwareScheduling,
                            reassociate: rewrite == StructuralRewrite::ReductionReassociation,
                        },
                        self.budget_per_pass,
                        |func| {
                            if requires_assembly_sequence {
                                return None;
                            }
                            crate::pressure_order::Capacity::new(
                                func,
                                &self.base_contracts,
                                &self.register_environment,
                            )
                        },
                    );
                    if !changed.is_empty()
                        && let Some(before) = before
                        && let Some(ranges) = selected_value_ranges.as_mut()
                    {
                        crate::selected_rewrites::invalidate_reassociated_partials(
                            &before,
                            &function,
                            Arc::make_mut(ranges),
                        );
                    }
                }
                StructuralRewrite::LoopOptimization => {
                    if !self.base_contracts.allows_opportunistic_vector_registers() {
                        continue;
                    }
                    let entry = self
                        .x86_features
                        .as_ref()
                        .map_or(X86FeatureSet::EMPTY, |f| f.loop_opt_entries[sorted_index]);
                    crate::selected_rewrites::loop_optimization::optimize_function_with_entry(
                        &mut function,
                        entry,
                        &self.register_environment,
                        &self.base_contracts,
                        &mut scratch.machines,
                        &mut selected_value_ranges,
                    );
                }
            }
        }

        // Choose feature-specific x86 forms on the final selected CFG.
        if !requires_assembly_sequence {
            let x86_forms_entry = self
                .x86_features
                .as_ref()
                .map_or(X86FeatureSet::EMPTY, |f| f.x86_forms_entries[sorted_index]);
            let specialized_x86 = select_x86_forms_for_function(
                &mut function,
                x86_forms_entry,
                &self.register_environment,
                &mut scratch.machines,
                &mut selected_value_ranges,
            )
            .map_err(SelectedInstructionOptimizationError::StructuralRewrite)?;
            structural_changed |= specialized_x86;
        }

        selected_instructions::verify_selected_function_invariants_with_scratch(
            &function,
            &mut scratch.invariants,
        )
        .map_err(SelectedInstructionOptimizationError::InvariantViolation)?;
        let after_structural_snapshot =
            capture_snapshots.then(|| (function.clone(), selected_value_ranges.clone()));

        let mut pair_rule_phase = None;
        let mut pair_rule_transformations = Vec::new();
        if let Some((phase, availability_req, ordinary_availability)) = self.executed_phase.as_ref()
        {
            let phase = *phase;
            let availability_req = *availability_req;
            let needs_owner = availability_req
                == AllocatorAvailabilityRequirement::AllEnvironmentAllocatableViews
                && function
                    .normalized_foreign_calls
                    .iter()
                    .any(|row| row.call.binding.fixed_activation().is_some());
            let availability = if needs_owner {
                materialize_availability_for_environment(
                    &self.register_environment,
                    availability_req,
                    true,
                )
                .map_err(SelectedInstructionOptimizationError::Legality)?
            } else {
                ordinary_availability.clone()
            };
            let contracts = match selected_value_ranges.take() {
                Some(ranges) => Arc::new(
                    (*self.base_contracts)
                        .clone()
                        .with_selected_value_ranges(vec![(function.machine, ranges)]),
                ),
                None => Arc::clone(&self.base_contracts),
            };
            let single_plan = Arc::new(SelectedInstructionPlan {
                contracts,
                psi: self.psi,
                work_schedule: self.work_schedule,
                target: self.target,
                entry: self.entry,
                functions: vec![function].into(),
            });
            let mut record = SelectedOptimizationRecord::default();
            if structural_changed {
                record.selected_lowering_output = Some(
                    selected_instructions::SelectedInstructionPlanHandle::of(&single_plan),
                );
            }
            let input = SelectedOptimizationInput {
                program: SelectedProgram {
                    plan: single_plan,
                    optimization_unit: self.optimization_unit,
                    work_schedule: self.work_schedule,
                },
                custody: self.custody,
                register_environment: self.register_environment.clone(),
                selections: self.selections.clone(),
                budget_per_pass: self.budget_per_pass,
                record,
            };
            let ranges = stage_optimized_live_ranges_compact::<
                optimization_core::function_ranges::SingleRange,
            >(input)
            .map_err(|error| match error {
                CompactLiveRangeStageError::Liveness(error) => {
                    SelectedInstructionOptimizationError::Liveness(error)
                }
                CompactLiveRangeStageError::LiveRanges(error) => {
                    SelectedInstructionOptimizationError::LiveRanges(error)
                }
            })?;
            let rewritten_plan =
                match stage_optimized_allocation_legality_for_recovery_with_availability::<
                    optimization_core::function_ranges::SingleRange,
                >(ranges, availability)
                .map_err(SelectedInstructionOptimizationError::Legality)?
                {
                    PreparedAllocationLegality::Ready(legality) => match phase {
                        OptimizationExecutionPhase::SelectedLowering => {
                            let run = run_selected_lowering_optimizations(legality)
                                .map_err(SelectedInstructionOptimizationError::Rewrite)?;
                            pair_rule_transformations = run.record().transformations;
                            run.current().selected.shared_selected_plan()
                        }
                        OptimizationExecutionPhase::PreAllocation => {
                            let run = run_pre_allocation_optimizations(legality)
                                .map_err(SelectedInstructionOptimizationError::PreAllocation)?;
                            pair_rule_transformations = run.record().transformations;
                            run.rewritten().selected.shared_selected_plan()
                        }
                        OptimizationExecutionPhase::Psi
                        | OptimizationExecutionPhase::TargetOperations
                        | OptimizationExecutionPhase::AllocationRecovery
                        | OptimizationExecutionPhase::PostAllocationMachine
                        | OptimizationExecutionPhase::FunctionRelativeLayout => {
                            return Err(
                                SelectedInstructionOptimizationError::UnsupportedComposition,
                            );
                        }
                    },
                    PreparedAllocationLegality::NoCandidateViews { ranges, .. } => {
                        ranges.selected().shared_selected_plan()
                    }
                };
            selected_value_ranges = rewritten_plan
                .contracts
                .shared_selected_value_ranges(rewritten_plan.functions[0].machine);
            function = Arc::unwrap_or_clone(rewritten_plan)
                .functions
                .take_functions()
                .into_iter()
                .next()
                .expect("single-function rewrite preserves one function");
            selected_instructions::verify_selected_function_invariants_with_scratch(
                &function,
                &mut scratch.invariants,
            )
            .map_err(SelectedInstructionOptimizationError::InvariantViolation)?;
            pair_rule_phase = Some(phase);
        }

        if let Some(ranges) = selected_value_ranges.as_deref() {
            selected_instructions::verify_selected_function_value_ranges(&function, ranges)
                .map_err(SelectedInstructionOptimizationError::InvariantViolation)?;
        }
        let instruction_count: u64 = function
            .blocks
            .iter()
            .map(|block| block.instructions.len() as u64 + 1)
            .sum();
        let snapshots = match (
            initial_snapshot,
            after_addressing_snapshot,
            after_structural_snapshot,
        ) {
            (
                Some((initial, initial_value_ranges)),
                Some((after_addressing, after_addressing_value_ranges)),
                Some((after_structural, after_structural_value_ranges)),
            ) => Some(RetainedFunctionStage05Snapshots {
                initial,
                initial_value_ranges,
                after_addressing,
                after_addressing_value_ranges,
                after_structural,
                after_structural_value_ranges,
                after_pair_rules: (!pair_rule_transformations.is_empty()).then(|| {
                    RetainedPairRewrite {
                        function: Arc::new(function.clone()),
                        ranges: selected_value_ranges.clone(),
                    }
                }),
            }),
            _ => None,
        };
        Ok(OptimizedFunctionOutput {
            function,
            final_value_ranges: selected_value_ranges,
            instruction_count,
            has_structural_changes: structural_changed,
            pair_rule_phase,
            pair_rule_transformations,
            snapshots,
        })
    }

    /// Keep the optimized snapshot at the selection boundary. Allocation may
    /// already have added spill instructions or replaced register definitions
    /// by the time the driver assembles the audit archive.
    pub fn assemble_retained_selection(
        &self,
        snapshots: Vec<RetainedFunctionStage05Snapshots>,
        allocated: Arc<SelectedInstructionPlan>,
    ) -> Arc<crate::RetainedSelection> {
        let count = snapshots.len();
        debug_assert_eq!(allocated.functions.len(), count);
        debug_assert_eq!(allocated.entry, self.entry);
        let has_pair_rewrites = snapshots
            .iter()
            .any(|snapshot| snapshot.after_pair_rules.is_some());
        let mut changed_functions = Vec::new();
        let mut optimized_ranges = Vec::new();
        let mut initial_fns = Vec::with_capacity(count);
        let mut initial_ranges = Vec::new();
        let mut addressing_fns = Vec::with_capacity(count);
        let mut addressing_ranges = Vec::new();
        let mut structural_fns = Vec::with_capacity(count);
        let mut structural_ranges = Vec::new();
        for (index, snap) in snapshots.into_iter().enumerate() {
            let machine = snap.initial.machine;
            if has_pair_rewrites {
                let ranges = match snap.after_pair_rules {
                    Some(RetainedPairRewrite { function, ranges }) => {
                        changed_functions.push((index, function));
                        ranges
                    }
                    None => snap.after_structural_value_ranges.clone(),
                };
                if let Some(ranges) = ranges {
                    optimized_ranges.push((machine, ranges));
                }
            }
            if let Some(ranges) = snap.initial_value_ranges {
                initial_ranges.push((machine, ranges));
            }
            if let Some(ranges) = snap.after_addressing_value_ranges {
                addressing_ranges.push((machine, ranges));
            }
            if let Some(ranges) = snap.after_structural_value_ranges {
                structural_ranges.push((machine, ranges));
            }
            initial_fns.push(snap.initial);
            addressing_fns.push(snap.after_addressing);
            structural_fns.push(snap.after_structural);
        }
        let make_plan =
            |functions: selected_instructions::SelectedFunctions,
             ranges: Vec<(MachineId, Arc<SelectedValueRanges>)>| {
                let contracts = if ranges.is_empty()
                    && self.base_contracts.all_selected_value_ranges().is_empty()
                {
                    Arc::clone(&self.base_contracts)
                } else {
                    Arc::new(
                        (*self.base_contracts)
                            .clone()
                            .with_selected_value_ranges(ranges),
                    )
                };
                Arc::new(SelectedInstructionPlan {
                    psi: self.psi,
                    work_schedule: self.work_schedule,
                    target: self.target,
                    entry: self.entry,
                    contracts,
                    functions,
                })
            };
        let selected = make_plan(initial_fns.into(), initial_ranges);
        let after_simd = Arc::clone(&selected);
        let after_addressing = make_plan(addressing_fns.into(), addressing_ranges);
        let after_structural = make_plan(structural_fns.into(), structural_ranges);
        let optimized = if has_pair_rewrites {
            let mut functions = after_structural.functions.clone();
            for (index, function) in changed_functions {
                assert!(functions.replace_shared(index, function));
            }
            make_plan(functions, optimized_ranges)
        } else {
            Arc::clone(&after_structural)
        };
        Arc::new(crate::RetainedSelection {
            selected,
            after_simd,
            after_addressing,
            after_structural,
            optimized,
        })
    }

    /// Assemble a whole-program `SelectedInstructionPlan` for `dag-bytes` stage
    /// entry/exit census snapshots without affecting ordinary streamed builds.
    #[cfg(feature = "dag-bytes")]
    pub fn assemble_dag_bytes_plan(
        &self,
        functions: Vec<SelectedFunction>,
        ranges: Vec<(MachineId, Arc<SelectedValueRanges>)>,
    ) -> SelectedInstructionPlan {
        let contracts =
            if ranges.is_empty() && self.base_contracts.all_selected_value_ranges().is_empty() {
                Arc::clone(&self.base_contracts)
            } else {
                Arc::new(
                    (*self.base_contracts)
                        .clone()
                        .with_selected_value_ranges(ranges),
                )
            };
        SelectedInstructionPlan {
            psi: self.psi,
            work_schedule: self.work_schedule,
            target: self.target,
            entry: self.entry,
            contracts,
            functions: functions.into(),
        }
    }
}

/// Paired `DAGSTAGE1` entry/exit census handle for streamed hosted pipelines
/// built with `--features dag-bytes`.
#[cfg(feature = "dag-bytes")]
pub struct DagBytesStage(crate::aegraph::byte_sites::Stage);

#[cfg(feature = "dag-bytes")]
impl DagBytesStage {
    pub fn begin(plan: &SelectedInstructionPlan) -> Self {
        Self(crate::aegraph::byte_sites::Stage::begin(plan))
    }

    pub fn finish(self, plan: &SelectedInstructionPlan) {
        self.0.finish(plan);
    }
}

fn direct_call_machine(kind: &SelectedInstructionKind) -> Option<MachineId> {
    #[allow(clippy::wildcard_enum_match_arm)]
    match *kind {
        SelectedInstructionKind::CallUnit { target }
        | SelectedInstructionKind::CallScalar { target }
        | SelectedInstructionKind::CallAggregate { target }
        | SelectedInstructionKind::InvokeNoNormal { target }
        | SelectedInstructionKind::TailCall { target } => target.machine(),
        _ => None,
    }
}

fn build_vec256_vreg_mask(function: &SelectedFunction, vec256_class: RegisterClassId) -> Vec<bool> {
    let max_vreg = function
        .virtual_registers
        .iter()
        .map(|register| register.id.0 as usize)
        .max()
        .map_or(0, |max| max + 1);
    let mut mask = vec![false; max_vreg];
    for register in &function.virtual_registers {
        if register.class == vec256_class {
            mask[register.id.0 as usize] = true;
        }
    }
    mask
}

fn instruction_uses_vec256(instruction: &SelectedInstruction, vec256_vregs: &[bool]) -> bool {
    instruction.operands.iter().any(|operand| {
        vec256_vregs
            .get(operand.virtual_register.0 as usize)
            .copied()
            .unwrap_or(false)
    })
}

fn entry_block_unconditionally_executes_vec256(
    function: &SelectedFunction,
    vec256_vregs: &[bool],
) -> bool {
    let Some(entry) = function.block(function.entry_block) else {
        return false;
    };
    for instruction in &entry.instructions {
        if instruction.kind.call_target().is_some()
            || matches!(
                instruction.kind,
                SelectedInstructionKind::NormalizedForeignCall { .. }
                    | SelectedInstructionKind::TrappingInteger { .. }
            )
        {
            return false;
        }
        if instruction_uses_vec256(instruction, vec256_vregs) {
            return true;
        }
    }
    false
}

fn summarize_x86_dispatch(
    function: &SelectedFunction,
    policies: Option<TargetCpuFeaturePolicies>,
    vec256_class: Option<RegisterClassId>,
) -> X86FunctionDispatchSummary {
    let has_vec256_vreg = vec256_class.is_some_and(|class| {
        function
            .virtual_registers
            .iter()
            .any(|register| register.class == class)
    });
    let vec256_vregs = has_vec256_vreg
        .then(|| vec256_class.map(|class| build_vec256_vreg_mask(function, class)))
        .flatten();
    let entry_proof = vec256_vregs
        .as_deref()
        .is_some_and(|mask| entry_block_unconditionally_executes_vec256(function, mask));

    let mut probes = X86FeatureSet::EMPTY;
    for block in &function.blocks {
        for instruction in &block.instructions {
            if let SelectedInstructionKind::RegisterAccess {
                operation:
                    selected_instructions::RegisterOperation::CpuFeatureProbe(CpuFeature::X86_64(
                        feature,
                    )),
            } = instruction.kind
            {
                probes = probes.with(feature);
            }
        }
    }
    let availability = (!probes.is_empty())
        .then_some(policies)
        .flatten()
        .map(|resolved| analyze_feature_availability(function, resolved));

    let mut outgoing = Vec::new();
    for block in &function.blocks {
        let guarded = availability.as_ref().map_or(X86FeatureSet::EMPTY, |facts| {
            facts.x86_features_at_block(block.id)
        });
        let mut saw_vec256_in_block = false;
        for instruction in &block.instructions {
            if let Some(target_machine) = direct_call_machine(&instruction.kind) {
                outgoing.push((target_machine, guarded, saw_vec256_in_block));
            }
            if let Some(mask) = vec256_vregs.as_deref()
                && instruction_uses_vec256(instruction, mask)
            {
                saw_vec256_in_block = true;
            }
        }
        let terminator_inst = terminator_instruction(&block.terminator);
        if let Some(target_machine) = direct_call_machine(&terminator_inst.kind) {
            outgoing.push((target_machine, guarded, saw_vec256_in_block));
        }
    }
    X86FunctionDispatchSummary {
        machine: function.machine,
        probes,
        entry_proof,
        outgoing,
    }
}

struct DispatchGraph {
    offsets: Vec<usize>,
    calls: Vec<(usize, X86FeatureSet)>,
    entry_vector: Vec<bool>,
    externally_entered: Vec<bool>,
}

impl DispatchGraph {
    fn new(
        summaries: &[&X86FunctionDispatchSummary],
        contracts: Option<&SelectedProgramContracts>,
    ) -> Self {
        let function_count = summaries.len();
        let mut offsets = Vec::with_capacity(function_count + 1);
        let mut calls = Vec::new();
        let mut entry_vector = Vec::with_capacity(function_count);
        let mut has_internal_caller = vec![false; function_count];
        for summary in summaries {
            offsets.push(calls.len());
            entry_vector.push(summary.entry_proof);
            for &(machine, guards, vector) in &summary.outgoing {
                if let Ok(callee) = summaries.binary_search_by_key(&machine, |row| row.machine) {
                    has_internal_caller[callee] = true;
                    calls.push((
                        callee,
                        if vector {
                            guards.with(X86TargetFeature::Avx)
                        } else {
                            guards
                        },
                    ));
                }
            }
        }
        offsets.push(calls.len());

        let mut externally_entered = vec![true; function_count];
        if let Some(program_contracts) = contracts
            && let Some(execution) = program_contracts.execution()
        {
            let roots = &execution.callable_invocations().roots;
            for (function_index, function) in summaries.iter().enumerate() {
                let is_external = program_contracts
                    .requires_entry_integer_normalization(function.machine)
                    || roots.binary_search(&function.machine).is_ok()
                    || function.machine == execution.roots().entry
                    || !has_internal_caller[function_index]
                    || program_contracts
                        .function_abi(function.machine)
                        .is_some_and(|abi| {
                            abi.assembly_verbatim
                                || abi.assembly_hardware_entry.is_some()
                                || abi.assembly_return.is_some()
                        });
                externally_entered[function_index] = is_external;
            }
        }

        Self {
            offsets,
            calls,
            entry_vector,
            externally_entered,
        }
    }

    fn prove(&self, feature: X86TargetFeature) -> Vec<bool> {
        let local = |index: usize| feature == X86TargetFeature::Avx && self.entry_vector[index];
        let mut worklist = Vec::new();
        let mut proven: Vec<_> = self
            .externally_entered
            .iter()
            .enumerate()
            .map(|(index, external)| {
                let established = !external || local(index);
                if !established {
                    worklist.push(index);
                }
                established
            })
            .collect();
        while let Some(caller) = worklist.pop() {
            for &(callee, guards) in &self.calls[self.offsets[caller]..self.offsets[caller + 1]] {
                if proven[callee] && !local(callee) && !guards.contains(feature) {
                    proven[callee] = false;
                    worklist.push(callee);
                }
            }
        }
        proven
    }
}

/// Each graph owns its proof results. Only queried features need worklists,
/// and consumers still receive exactly their requested ISA closure.
struct DispatchProofs {
    graph: DispatchGraph,
    probes: X86FeatureSet,
    deployment: X86FeatureSet,
    results: [Option<Box<[bool]>>; X86TargetFeature::ALL.len()],
}

impl DispatchProofs {
    fn new(
        summaries: &[&X86FunctionDispatchSummary],
        contracts: &SelectedProgramContracts,
    ) -> Self {
        let probes = summaries
            .iter()
            .fold(X86FeatureSet::EMPTY, |set, summary| {
                set.union(summary.probes)
            })
            .with_implied();
        Self {
            graph: DispatchGraph::new(summaries, Some(contracts)),
            probes,
            deployment: contracts.x86_deployment_features().with_implied(),
            results: std::array::from_fn(|_| None),
        }
    }

    fn into_frame_avx(mut self) -> Vec<bool> {
        let feature = X86TargetFeature::Avx;
        self.results[usize::from(feature.tag() - 1)]
            .take()
            .map_or_else(|| self.graph.prove(feature), |proven| proven.into_vec())
    }

    fn proof(&mut self, feature: X86TargetFeature) -> &[bool] {
        self.results[usize::from(feature.tag() - 1)]
            .get_or_insert_with(|| self.graph.prove(feature).into_boxed_slice())
    }

    fn entries(
        &mut self,
        requested: &[X86TargetFeature],
        function_count: usize,
    ) -> Vec<X86FeatureSet> {
        let mut entries = vec![X86FeatureSet::EMPTY; function_count];
        for &feature in requested {
            if self.deployment.contains(feature) || !self.probes.contains(feature) {
                continue;
            }
            let feature_set = X86FeatureSet::from_feature(feature).with_implied();
            for (entry, &proven) in entries.iter_mut().zip(self.proof(feature)) {
                if proven {
                    *entry = entry.union(feature_set);
                }
            }
        }
        entries
    }
}
