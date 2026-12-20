// Target-adaptive counted-loop optimization over `SelectedInstructionPlan`.
//
// `optimize_program_loops` and `optimize_function_loops` discover canonical
// counted 128-bit vector loops (`counted_loop`), verify Stage-03 non-aliasing
// via `selected_instruction_analyses::loop_optimization::dependence`, score
// 128-bit vs 256-bit candidates via `loop_optimization::cost`, emit a
// deterministic dry-run `LoopOptimizationDecision` (`loop_optimization::diagnostic`),
// and rewrite qualifying `Contiguous32` loops into an AVX2 256-bit steady-state
// loop fronted by an overflow-free remaining-count guard with the original
// 128-bit loop preserved as the exact odd-count cleanup tail (`widening` + `cleanup`).
//
// Scope boundary: PR 3 implements static AVX2 target-feature gating and
// `Contiguous32` 128->256 lane-equivalent widening. Runtime `CpuFeatureProbe`
// dominance (`FeatureAvailability`, PR 2) plugs directly into
// `LoopFeatureAvailability` without altering the widening or cleanup emitter.

use register_environment::ValidatedTargetRegisterEnvironment;
use selected_instruction_analyses::loop_optimization::{
    FeatureRequirementStatus, LoopDemand, LoopDependenceVerdict, LoopIndependenceSummary,
    LoopIterationKind, LoopMemoryTopology, LoopOptimizationDecision, LoopShape,
    classify_stage03_disjointness,
};
use selected_instruction_analyses::simd_cost::SimdProfile;
use selected_instructions::{SelectedBlockId, SelectedFunction, SelectedProgramContracts};
use target::{Architecture, X86TargetFeature};

pub(crate) mod cleanup;
pub(crate) mod counted_loop;
pub(crate) mod widening;

#[cfg(test)]
mod tests;

use counted_loop::{CountedVectorLoop, LoopBound, discover_counted_128_loops};
use widening::{WideningPlan, build_contiguous32_widening_plan};

/// Target feature availability hook for loop optimization.
///
/// PR 3 populates this from static deployment target features (`Guaranteed` vs
/// `Unavailable`). PR 2's forward `FeatureAvailability` must-analysis can supply
/// `EstablishedByBlock` for loops dominated by a runtime `CpuFeatureProbe`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum LoopFeatureAvailability {
    GuaranteedAvx2,
    #[allow(dead_code)] // Populated by PR 2's runtime `FeatureAvailability` must-analysis hook.
    EstablishedAvx2ByBlock(SelectedBlockId),
    UnavailableAvx2,
}

impl LoopFeatureAvailability {
    /// Determine static AVX2 availability from deployment contracts and target.
    pub(crate) fn from_static_target(
        environment: &ValidatedTargetRegisterEnvironment,
        contracts: Option<&SelectedProgramContracts>,
    ) -> Self {
        if environment.target().architecture != Architecture::X86_64 {
            return Self::UnavailableAvx2;
        }
        let has_avx2 = contracts.is_some_and(|program_contracts| {
            program_contracts
                .x86_deployment_features()
                .with_implied()
                .contains(X86TargetFeature::Avx2)
        });
        if has_avx2 {
            Self::GuaranteedAvx2
        } else {
            Self::UnavailableAvx2
        }
    }

    pub(crate) const fn allows_avx2(self) -> bool {
        matches!(self, Self::GuaranteedAvx2 | Self::EstablishedAvx2ByBlock(_))
    }

    pub(crate) const fn to_diagnostic_status(self) -> FeatureRequirementStatus {
        match self {
            Self::GuaranteedAvx2 => FeatureRequirementStatus::Guaranteed { feature: "AVX2" },
            Self::EstablishedAvx2ByBlock(block) => FeatureRequirementStatus::EstablishedByBlock {
                feature: "AVX2",
                block,
            },
            Self::UnavailableAvx2 => FeatureRequirementStatus::Unavailable { feature: "AVX2" },
        }
    }
}

/// Summary of one function's dry-run or applied loop optimization pass.
#[derive(Clone, Debug, Default)]
pub(crate) struct FunctionLoopOptimizationReport {
    pub(crate) decisions: Vec<LoopOptimizationDecision>,
    pub(crate) widened_loops: usize,
}

/// Analyze and optionally widen all qualifying counted 128-bit contiguous loops
/// across `functions`.
pub(crate) fn optimize_program_loops(
    functions: &mut [SelectedFunction],
    environment: &ValidatedTargetRegisterEnvironment,
    contracts: Option<&SelectedProgramContracts>,
) -> usize {
    let feature = LoopFeatureAvailability::from_static_target(environment, contracts);
    if !feature.allows_avx2() {
        return 0;
    }
    let mut total_widened = 0usize;
    for function in functions {
        let is_checked_assembly = contracts
            .and_then(|program_contracts| program_contracts.function_abi(function.machine))
            .is_some_and(|abi| {
                abi.assembly_return.is_some() || abi.assembly_hardware_entry.is_some()
            });
        if is_checked_assembly {
            continue;
        }
        let structural = function.contracts.structural.clone();
        let report = optimize_function_loops(function, structural.as_ref(), environment, feature);
        total_widened += report.widened_loops;
    }
    total_widened
}

/// Analyze and widen qualifying counted 128-bit contiguous loops in a single
/// function, returning deterministic decision diagnostics for every discovered loop.
pub(crate) fn optimize_function_loops(
    function: &mut SelectedFunction,
    structural: Option<&target_vocabulary::LegalizedStructuralContract>,
    environment: &ValidatedTargetRegisterEnvironment,
    feature: LoopFeatureAvailability,
) -> FunctionLoopOptimizationReport {
    let discovered = discover_counted_128_loops(function);
    let mut report = FunctionLoopOptimizationReport::default();
    if discovered.is_empty() {
        return report;
    }

    let profile = SimdProfile::for_target(environment.target());
    let keys = environment.selected_keys();

    for candidate in discovered {
        let (decision, maybe_plan) = evaluate_loop_candidate(
            function,
            &candidate,
            structural,
            environment,
            &keys,
            profile,
            feature,
        );
        if let Some(plan) = maybe_plan
            && cleanup::emit_widened_contiguous32_loop(
                function,
                &candidate,
                &plan,
                environment,
                &keys,
            )
        {
            report.widened_loops += 1;
        }
        report.decisions.push(decision);
    }

    if report.widened_loops > 0 {
        selected_instructions::compaction::prune_dead_metadata(function);
        selected_instructions::compaction::renumber_function(function);
    }

    report
}

fn evaluate_loop_candidate(
    function: &SelectedFunction,
    candidate: &CountedVectorLoop,
    structural: Option<&target_vocabulary::LegalizedStructuralContract>,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &selected_instructions::SelectedConstraintKeys,
    profile: &'static SimdProfile,
    feature: LoopFeatureAvailability,
) -> (LoopOptimizationDecision, Option<WideningPlan>) {
    let iterations = match candidate.bound {
        LoopBound::Runtime(_) => LoopIterationKind::Runtime,
        LoopBound::Constant(limit) => LoopIterationKind::Fixed(limit / candidate.step),
    };
    let max_iterations = match candidate.bound {
        LoopBound::Runtime(_) => u64::MAX,
        LoopBound::Constant(limit) => limit / candidate.step,
    };

    // 1. Check Stage-03 destination/source non-aliasing (fail closed).
    let dependence_verdict = match candidate.destination_place {
        Some(destination_place) => {
            classify_stage03_disjointness(structural, destination_place, &candidate.source_places)
        }
        None => LoopDependenceVerdict::Refused(
            selected_instruction_analyses::loop_optimization::DependenceRefusalReason::MissingStructuralContract,
        ),
    };
    let independence = match dependence_verdict {
        LoopDependenceVerdict::ExclusiveDestinationDisjointSources { .. } => {
            LoopIndependenceSummary::ExclusiveDestinationDistinctSources
        }
        LoopDependenceVerdict::Refused(reason) => LoopIndependenceSummary::Refused(reason),
    };
    if !dependence_verdict.is_disjoint() {
        return (
            LoopOptimizationDecision::from_evaluations(
                candidate.header_block,
                iterations,
                feature.to_diagnostic_status(),
                independence,
                LoopMemoryTopology::Contiguous128,
                &[],
                None,
                "Stage-03 disjointness not proved",
            ),
            None,
        );
    }

    // 2. Check target AVX2 feature availability (fail closed).
    if !feature.allows_avx2() {
        return (
            LoopOptimizationDecision::from_evaluations(
                candidate.header_block,
                iterations,
                feature.to_diagnostic_status(),
                independence,
                LoopMemoryTopology::Contiguous128,
                &[],
                None,
                "AVX2 unavailable",
            ),
            None,
        );
    }

    // 3. Require at least 2 logical iterations for a 256-bit steady-state loop.
    if max_iterations < 2 {
        return (
            LoopOptimizationDecision::from_evaluations(
                candidate.header_block,
                iterations,
                feature.to_diagnostic_status(),
                independence,
                LoopMemoryTopology::Contiguous128,
                &[],
                None,
                "fewer than 2 iterations",
            ),
            None,
        );
    }

    // 4. Verify every body instruction is in the explicit lane-equivalence catalog.
    let Some(plan) = build_contiguous32_widening_plan(function, candidate, environment, keys)
    else {
        return (
            LoopOptimizationDecision::from_evaluations(
                candidate.header_block,
                iterations,
                feature.to_diagnostic_status(),
                independence,
                LoopMemoryTopology::Contiguous128,
                &[],
                None,
                "body contains non-lane-equivalent or unsupported operation",
            ),
            None,
        );
    };

    // 5. Score 128 x 1 vs 256 x 1 in the shared quarter-cycle cost model.
    let demand = LoopDemand {
        x86: true,
        wide: false,
        profile,
        loads: plan.load_count,
        half_loads: 0,
        quarter_loads: 0,
        shared_extensions: 0,
        reused_addresses: 0,
        arithmetic: plan.arithmetic_count.max(1),
        arithmetic_q4: plan.arithmetic_q4.max(1),
        reduction: None,
        invariant_vectors: 0,
        peak_vectors: plan.peak_vectors,
        live_gprs: plan.live_gprs,
        register_cutoff: matches!(candidate.bound, LoopBound::Runtime(_)),
    };
    let candidates = [
        LoopShape::vector_group(1, 1, 1, false),
        LoopShape::vector_group(2, 1, 1, false),
    ];
    let (evaluations, selected) = demand.select_best_candidate(&candidates, max_iterations);
    let selected_wide = selected.is_some_and(|winner| winner.shape.iterations_per_vector == 2);
    let decision = LoopOptimizationDecision::from_evaluations(
        candidate.header_block,
        iterations,
        feature.to_diagnostic_status(),
        independence,
        LoopMemoryTopology::Contiguous256,
        &evaluations,
        selected,
        "no profitable widening candidate",
    );
    if selected_wide {
        (decision, Some(plan))
    } else {
        (decision, None)
    }
}
