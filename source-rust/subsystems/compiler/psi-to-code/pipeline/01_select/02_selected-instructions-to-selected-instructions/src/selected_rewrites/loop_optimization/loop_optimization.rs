// Target-adaptive counted-loop optimization over `SelectedInstructionPlan`.
//
// `optimize_program_loops` and `optimize_function_loops` discover canonical
// counted 128-bit vector loops (`counted_loop`, supporting both 1D contiguous
// `Contiguous32` and 2D strided-row `Independent16` topologies), verify
// Stage-03 non-aliasing and `AccessFootprint` provenance, check runtime and
// compile-time ISA feature availability via `FeatureAvailability` must-analysis,
// price 128-bit vs 256-bit candidates jointly with `PairedLoopWorkload` and
// Tier-2 `validate_loop_shape_tier2`, emit a deterministic dry-run
// `LoopOptimizationDecision`, and rewrite qualifying loops into an AVX2 256-bit
// steady-state loop fronted by an overflow-free remaining-count guard with the
// original 128-bit loop preserved as the exact odd-count cleanup tail.

use register_environment::ValidatedTargetRegisterEnvironment;
use selected_instruction_analyses::access_footprint::analyze_loop_access_footprints;
use selected_instruction_analyses::feature_availability::{
    FeatureAvailability, analyze_feature_availability,
};
use selected_instruction_analyses::loop_optimization::{
    FeatureRequirementStatus, LoopDemand, LoopDependenceVerdict, LoopIndependenceSummary,
    LoopIterationKind, LoopLegalityTarget, LoopMemoryTopology, LoopOptimizationDecision,
    LoopRegisterConstraints, LoopShape, PairedLoopWorkload, classify_stage03_disjointness,
    select_best_paired_shape,
};
use selected_instruction_analyses::simd_cost::SimdProfile;
use selected_instructions::{SelectedBlockId, SelectedFunction, SelectedProgramContracts};
use target::{
    Architecture, CpuFeature, CpuFeaturePolicy, TargetCpuFeaturePolicies, X86FeatureSet,
    X86TargetFeature,
};

pub(crate) mod cleanup;
pub(crate) mod counted_loop;
pub(crate) mod widening;

#[cfg(test)]
mod tests;

use counted_loop::{CountedVectorLoop, LoopAccessTopology, LoopBound, discover_counted_128_loops};
use widening::{WideningPlan, build_widening_plan};

/// Target feature availability for one loop header, combining compile-time
/// build policies (`Guaranteed`/`Disabled`) and runtime `CpuFeatureProbe`
/// dominance from `FeatureAvailability`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum LoopFeatureAvailability {
    GuaranteedAvx2,
    EstablishedAvx2ByBlock(SelectedBlockId),
    UnavailableAvx2,
}

impl LoopFeatureAvailability {
    /// Derive `TargetCpuFeaturePolicies` from the target architecture and
    /// deployment contracts.
    pub(crate) fn target_policies(
        environment: &ValidatedTargetRegisterEnvironment,
        contracts: Option<&SelectedProgramContracts>,
    ) -> TargetCpuFeaturePolicies {
        if environment.target().architecture != Architecture::X86_64 {
            return TargetCpuFeaturePolicies::None;
        }
        let deployment = contracts
            .map(|program_contracts| program_contracts.x86_deployment_features())
            .unwrap_or(X86FeatureSet::EMPTY);
        TargetCpuFeaturePolicies::X86_64 {
            guaranteed: X86FeatureSet::BASELINE_X86_64
                .union(deployment)
                .with_implied(),
            disabled: X86FeatureSet::EMPTY,
        }
    }

    /// Resolve per-loop AVX2 availability from a function's `FeatureAvailability`
    /// must-analysis at `loop_header`. `Disabled` always resolves to `UnavailableAvx2`.
    pub(crate) fn from_analysis(
        availability: &FeatureAvailability,
        loop_header: SelectedBlockId,
    ) -> Self {
        let avx2 = CpuFeature::X86_64(X86TargetFeature::Avx2);
        match availability.policies().policy(avx2) {
            Some(CpuFeaturePolicy::Disabled) | None => Self::UnavailableAvx2,
            Some(CpuFeaturePolicy::Guaranteed) => Self::GuaranteedAvx2,
            Some(CpuFeaturePolicy::Runtime) => {
                if availability.is_available_at_block(loop_header, avx2) {
                    Self::EstablishedAvx2ByBlock(loop_header)
                } else {
                    Self::UnavailableAvx2
                }
            }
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

/// Analyze and optionally widen all qualifying counted 128-bit loops across
/// `functions`, honoring both static deployment features and runtime
/// `CpuFeatureProbe(Avx2)` dominance.
pub(crate) fn optimize_program_loops(
    functions: &mut [SelectedFunction],
    environment: &ValidatedTargetRegisterEnvironment,
    contracts: Option<&SelectedProgramContracts>,
) -> usize {
    if environment.target().architecture != Architecture::X86_64 {
        return 0;
    }
    let policies = LoopFeatureAvailability::target_policies(environment, contracts);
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
        let report = optimize_function_loops_with_policies(
            function,
            structural.as_ref(),
            environment,
            policies,
        );
        total_widened += report.widened_loops;
    }
    total_widened
}

/// Analyze and widen qualifying counted 128-bit loops in a single function
/// using full `FeatureAvailability` must-analysis over `policies`.
pub(crate) fn optimize_function_loops_with_policies(
    function: &mut SelectedFunction,
    structural: Option<&target_vocabulary::LegalizedStructuralContract>,
    environment: &ValidatedTargetRegisterEnvironment,
    policies: TargetCpuFeaturePolicies,
) -> FunctionLoopOptimizationReport {
    let discovered = discover_counted_128_loops(function);
    let mut report = FunctionLoopOptimizationReport::default();
    if discovered.is_empty() {
        return report;
    }

    let availability = analyze_feature_availability(function, policies);
    let profile = SimdProfile::for_target(environment.target());
    let keys = environment.selected_keys();

    for candidate in discovered {
        let feature = LoopFeatureAvailability::from_analysis(&availability, candidate.header_block);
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

/// Analyze and widen qualifying counted 128-bit loops in a single function
/// with an explicit `LoopFeatureAvailability` override.
#[cfg_attr(not(test), allow(dead_code))]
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
    let initial_topology = match candidate.topology {
        LoopAccessTopology::Contiguous32 => LoopMemoryTopology::Contiguous128,
        LoopAccessTopology::Independent16 => LoopMemoryTopology::Independent128Rows,
    };

    // 1. Check Stage-03 destination/source non-aliasing and `AccessFootprint` provenance (fail closed).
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
                initial_topology,
                &[],
                None,
                "Stage-03 disjointness not proved",
            ),
            None,
        );
    }
    // Cross-check `AccessFootprint` provenance when the loop uses explicit
    // latch-bound SSA induction variables with resolved non-zero strides.
    let footprints = analyze_loop_access_footprints(
        function,
        candidate.header_block,
        &[candidate.body_block],
        candidate.body_block,
    );
    let has_tracked_strided_footprints = footprints.is_complete()
        && !footprints.footprints.is_empty()
        && footprints.footprints.iter().all(|footprint| {
            footprint
                .displacement
                .stride
                .is_some_and(|stride| stride != 0)
        });
    if has_tracked_strided_footprints
        && !footprints.all_write_conflicts_disjoint_across_iterations(structural)
    {
        return (
            LoopOptimizationDecision::from_evaluations(
                candidate.header_block,
                iterations,
                feature.to_diagnostic_status(),
                independence,
                initial_topology,
                &[],
                None,
                "AccessFootprint detected loop-carried overlap",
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
                initial_topology,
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
                initial_topology,
                &[],
                None,
                "fewer than 2 iterations",
            ),
            None,
        );
    }

    // 4. Verify every body instruction is in the explicit lane-equivalence catalog.
    let Some(plan) = build_widening_plan(function, candidate, environment, keys) else {
        return (
            LoopOptimizationDecision::from_evaluations(
                candidate.header_block,
                iterations,
                feature.to_diagnostic_status(),
                independence,
                initial_topology,
                &[],
                None,
                "body contains non-lane-equivalent or unsupported operation",
            ),
            None,
        );
    };

    // 5. Score 128 x 1 vs 256 x 1 jointly with `PairedLoopWorkload` and Tier-2 legality.
    let demand = LoopDemand {
        x86: true,
        wide: false,
        profile,
        loads: plan.load_count,
        half_loads: 0,
        quarter_loads: 0,
        shared_extensions: 0,
        reused_addresses: 0,
        arithmetic: plan.arithmetic_count,
        arithmetic_q4: plan.arithmetic_q4,
        reduction: None,
        invariant_vectors: 0,
        peak_vectors: plan.peak_vectors,
        live_gprs: plan.live_gprs,
        register_cutoff: matches!(candidate.bound, LoopBound::Runtime(_)),
    };
    let workload = PairedLoopWorkload {
        demand,
        independent16_loads: plan.independent16_loads,
        independent16_stores: plan.independent16_stores,
        shared16_broadcasts: 0,
        in_lane_shuffles: plan.in_lane_shuffles,
        cross_lane_permutes: 0,
        encoded_bytes_per_iteration: u32::try_from(plan.body_specs.len())
            .unwrap_or(1)
            .saturating_mul(6),
    };
    let legality_target = LoopLegalityTarget::from_register_environment(
        environment.target(),
        environment.physical(),
        environment.reservations(),
        true,
    );
    let constraints = LoopRegisterConstraints {
        live_through_gprs: plan.live_gprs,
        live_through_vectors: 0,
        body_peak_gprs: 1,
        body_peak_vectors: plan.peak_vectors,
        ..LoopRegisterConstraints::default()
    };
    let candidates = [
        LoopShape::vector_group(1, 1, 1, false),
        LoopShape::vector_group(2, 1, 1, false),
    ];
    let selected_joint = select_best_paired_shape(
        &workload,
        &legality_target,
        profile,
        &constraints,
        &candidates,
    );
    let evaluations = [
        demand.evaluate(candidates[0]),
        demand.evaluate(candidates[1]),
    ];
    let selected_tier1 = selected_joint.map(|winner| winner.tier1);
    let selected_wide = selected_joint.is_some_and(|winner| {
        winner.shape.iterations_per_vector == 2 && winner.tier2.is_feasible()
    });
    let widened_topology = match candidate.topology {
        LoopAccessTopology::Contiguous32 => LoopMemoryTopology::Contiguous256,
        LoopAccessTopology::Independent16 => LoopMemoryTopology::Independent128Rows,
    };
    let decision = LoopOptimizationDecision::from_evaluations(
        candidate.header_block,
        iterations,
        feature.to_diagnostic_status(),
        independence,
        widened_topology,
        &evaluations,
        selected_tier1,
        "no profitable widening candidate",
    );
    if selected_wide {
        (decision, Some(plan))
    } else {
        (decision, None)
    }
}
