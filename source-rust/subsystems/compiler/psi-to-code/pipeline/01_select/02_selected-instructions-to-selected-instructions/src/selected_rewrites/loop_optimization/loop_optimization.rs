// Target-adaptive counted-loop optimization over `SelectedInstructionPlan`.
//
// `optimize_program_loops` and `optimize_function_loops` discover canonical
// counted 128- or 256-bit vector loops (`counted_loop`, supporting both 1D contiguous
// `Contiguous32`/`Contiguous64` and 2D strided-row `Independent16` topologies), verify
// Stage-03 non-aliasing and `AccessFootprint` provenance, check runtime and
// compile-time ISA feature availability via `FeatureAvailability` must-analysis,
// price 128-, 256- and 512-bit candidates jointly with `PairedLoopWorkload` and
// Tier-2 `validate_loop_shape_tier2`, emit a deterministic dry-run
// `LoopOptimizationDecision`, and rewrite qualifying loops into an AVX2 or AVX-512
// steady-state loop fronted by an overflow-free remaining-count guard with the
// original loop preserved as the exact cleanup tail.

#[cfg(test)]
use calling_conventions::CallingPolicy;
use register_environment::ValidatedTargetRegisterEnvironment;
use selected_instruction_analyses::FunctionMachineContext;
use selected_instruction_analyses::access_footprint::analyze_loop_access_footprints;
use std::sync::Arc;

use selected_instruction_analyses::loop_optimization::legality::LoopVectorBank;
use selected_instruction_analyses::loop_optimization::{
    FeatureRequirementStatus, LoopDemand, LoopDependenceVerdict, LoopIndependenceSummary,
    LoopIterationKind, LoopLegalityTarget, LoopMemoryTopology, LoopOptimizationDecision,
    LoopRegisterConstraints, LoopShape, PairedLoopWorkload, VersioningCostBreakdown,
    VersioningDispatchPlan, classify_stage03_disjointness, evaluate_paired_shape,
    pairing::select_paired_evaluation, plan_loop_versioning,
};
use selected_instruction_analyses::simd_cost::SimdProfile;
use selected_instructions::{
    SelectedBlockId, SelectedFunction, SelectedProgramContracts, SelectedValueRanges,
};
use target::{Architecture, CpuFeature, ObjectFormat, X86TargetFeature};
#[cfg(test)]
use target::{TargetCpuFeaturePolicies, X86FeatureSet};

pub(crate) mod cleanup;
pub(crate) mod counted_loop;
pub(crate) mod interleave;
pub(crate) mod scalar_loop;
pub(crate) mod simplify;
pub(crate) mod versioning;
pub(crate) mod widening;

#[cfg(test)]
mod tests;

use counted_loop::{
    CountedVectorLoop, LoopAccessTopology, LoopBound, discover_counted_vector_loops,
};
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
    fn from_machine(machine: &FunctionMachineContext, header: SelectedBlockId) -> Self {
        if !machine
            .x86_features_at_block(header)
            .contains(X86TargetFeature::Avx2)
        {
            Self::UnavailableAvx2
        } else if machine
            .deployment_x86_features()
            .contains(X86TargetFeature::Avx2)
        {
            Self::GuaranteedAvx2
        } else {
            Self::EstablishedAvx2ByBlock(header)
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

pub(crate) fn optimize_function_with_entry(
    function: &mut SelectedFunction,
    entry: target::X86FeatureSet,
    environment: &ValidatedTargetRegisterEnvironment,
    contracts: &SelectedProgramContracts,
    machines: &mut super::MachineContexts<'_>,
    ranges: &mut Option<Arc<SelectedValueRanges>>,
) -> bool {
    optimize_loops(
        function,
        entry,
        environment,
        Some(contracts),
        Some(machines),
        ranges,
    ) > 0
}

fn optimize_loops(
    function: &mut SelectedFunction,
    entry: target::X86FeatureSet,
    environment: &ValidatedTargetRegisterEnvironment,
    contracts: Option<&SelectedProgramContracts>,
    machines: Option<&mut super::MachineContexts<'_>>,
    ranges: &mut Option<Arc<SelectedValueRanges>>,
) -> usize {
    let is_checked_assembly = contracts
        .and_then(|program| program.function_abi(function.machine))
        .is_some_and(|abi| {
            abi.assembly_verbatim
                || abi.assembly_return.is_some()
                || abi.assembly_hardware_entry.is_some()
        });
    if is_checked_assembly {
        return 0;
    }
    let is_x86_64 = environment.target().architecture == Architecture::X86_64;
    let allow_runtime_versioning = is_x86_64
        && matches!(
            environment.target().object_format,
            ObjectFormat::Elf | ObjectFormat::MachO | ObjectFormat::Coff
        );
    let mut function_rewritten = 0usize;
    let structural = function.contracts.structural.clone();
    if is_x86_64
        && let Some(machines) = machines
        && let Some(machine) = machines.for_function(function, entry)
    {
        let report = optimize_with_machine(
            function,
            structural.as_ref(),
            environment,
            machine,
            allow_runtime_versioning,
            ranges,
        );
        function_rewritten += report.widened_loops;
    }
    let scalar_hotness = contracts
        .map(|program| program.pgo_profile())
        .filter(|profile| profile.has_machine(function.machine.get()))
        .map(|profile| {
            selected_instruction_analyses::BlockHotness::analyze(function, Some(profile))
        });
    let scalar_microarch = selected_instruction_analyses::simd_cost::SimdProfile::for_microarch(
        contracts.map_or_else(
            || target::MicroarchProfile::default_for_target(environment.target()),
            |program| program.effective_microarch_profile(environment.target()),
        ),
    );
    let scalar_report = scalar_loop::optimize_function_scalar_loops_with_profile(
        function,
        structural.as_ref(),
        environment,
        ranges,
        scalar_hotness.as_ref(),
        Some(scalar_microarch),
    );
    function_rewritten += scalar_report.total_rewritten();
    function_rewritten
}

/// Analyze and optionally widen all qualifying counted 128- or 256-bit loops across
/// `functions`, honoring both static deployment features and runtime
/// `CpuFeatureProbe(Avx2)` dominance.
#[cfg(test)]
pub(crate) fn optimize_program_loops(
    functions: &mut [SelectedFunction],
    environment: &ValidatedTargetRegisterEnvironment,
    contracts: Option<&SelectedProgramContracts>,
) -> (usize, Vec<super::rewrites::RangeUpdate>) {
    let mut total_widened = 0usize;
    let mut changed = Vec::new();
    let entries = FunctionMachineContext::entry_features(
        functions,
        contracts,
        &[
            X86TargetFeature::Avx2,
            X86TargetFeature::Avx512f,
            X86TargetFeature::Avx512vl,
            X86TargetFeature::Avx512bw,
            X86TargetFeature::Avx512dq,
        ],
    );
    let mut machines = contracts.map(|program| super::MachineContexts::new(program, environment));
    for (function, entry) in functions.iter_mut().zip(entries) {
        let mut ranges =
            contracts.and_then(|program| program.shared_selected_value_ranges(function.machine));
        let function_rewritten = optimize_loops(
            function,
            entry,
            environment,
            contracts,
            machines.as_mut(),
            &mut ranges,
        );
        total_widened += function_rewritten;
        if function_rewritten > 0
            && let Some(ranges) = ranges
        {
            changed.push((function.machine, ranges));
        }
    }
    (total_widened, changed)
}

/// Analyze and widen qualifying counted 128- or 256-bit loops in a single function
/// using full `FeatureAvailability` must-analysis over `policies` (without
/// emitting new runtime feature probes for unguarded loops).
#[cfg(test)]
pub(crate) fn optimize_function_loops_with_policies(
    function: &mut SelectedFunction,
    structural: Option<&target_vocabulary::LegalizedStructuralContract>,
    environment: &ValidatedTargetRegisterEnvironment,
    policies: TargetCpuFeaturePolicies,
) -> FunctionLoopOptimizationReport {
    optimize_function_loops_with_versioning(
        function,
        structural,
        environment,
        policies,
        CallingPolicy::native_for_target(environment.target()),
        false,
    )
}

/// Analyze and widen qualifying counted 128- or 256-bit loops in a single function,
/// optionally emitting runtime `SelectedLoopVersioning` probes (`CpuFeatureProbe(Avx2)`
/// and break-even trip-count guards) for unguarded profitable loops when `policies`
/// allows `Runtime` AVX2.
#[cfg(test)]
pub(crate) fn optimize_function_loops_with_versioning(
    function: &mut SelectedFunction,
    structural: Option<&target_vocabulary::LegalizedStructuralContract>,
    environment: &ValidatedTargetRegisterEnvironment,
    policies: TargetCpuFeaturePolicies,
    policy: CallingPolicy,
    allow_runtime_versioning: bool,
) -> FunctionLoopOptimizationReport {
    let mut machine = FunctionMachineContext::from_policies(
        function,
        environment,
        policy,
        policies,
        X86FeatureSet::EMPTY,
    );
    optimize_with_machine(
        function,
        structural,
        environment,
        &mut machine,
        allow_runtime_versioning,
        &mut None,
    )
}

fn optimize_with_machine(
    function: &mut SelectedFunction,
    structural: Option<&target_vocabulary::LegalizedStructuralContract>,
    environment: &ValidatedTargetRegisterEnvironment,
    machine: &mut FunctionMachineContext,
    allow_runtime_versioning: bool,
    ranges: &mut Option<Arc<SelectedValueRanges>>,
) -> FunctionLoopOptimizationReport {
    let original_blocks = function.blocks.len();
    let discovered = discover_counted_vector_loops(function);
    let mut report = FunctionLoopOptimizationReport::default();
    if discovered.is_empty() {
        return report;
    }

    let profile = machine.microarch_model();
    let keys = environment.selected_keys();

    let mut changed = false;
    for candidate in discovered {
        if changed {
            machine.refresh(function);
        }
        let feature = LoopFeatureAvailability::from_machine(machine, candidate.header_block);
        let (decision, emit_action) = evaluate_loop_candidate_with_versioning(
            function,
            &candidate,
            LoopEvalContext {
                structural,
                environment,
                keys: &keys,
                profile,
                machine,
            },
            feature,
            allow_runtime_versioning,
        );
        let emitted = match emit_action {
            EmitAction::None => false,
            EmitAction::DirectWide { shape, plan } => {
                if let Some(emitted_body_block) = emit_selected_loop_candidate(
                    function,
                    &candidate,
                    shape,
                    &plan,
                    environment,
                    &keys,
                ) {
                    simplify::simplify_loop_body_block(function, emitted_body_block);
                    true
                } else {
                    false
                }
            }
            EmitAction::RuntimeVersioned {
                plan,
                feature: probe_feature,
                minimum_groups,
            } => versioning::emit_runtime_versioned_loop(
                function,
                &candidate,
                &plan,
                environment,
                &keys,
                probe_feature,
                minimum_groups,
            ),
        };
        changed = emitted;
        if emitted {
            report.widened_loops += 1;
        }
        report.decisions.push(decision);
    }

    if report.widened_loops > 0 {
        let mut ranges = ranges.as_mut().map(Arc::make_mut);
        if let Some(ranges) = ranges.as_deref_mut() {
            ranges.after_loop_vectorization(function, original_blocks);
        }
        selected_instructions::compaction::compact_with_ranges(function, ranges);
    }

    report
}

enum EmitAction {
    None,
    DirectWide {
        shape: LoopShape,
        plan: WideningPlan,
    },
    RuntimeVersioned {
        plan: WideningPlan,
        feature: CpuFeature,
        minimum_groups: u64,
    },
}

fn loop_legality_target(
    machine: &FunctionMachineContext,
    header: SelectedBlockId,
    plan: &WideningPlan,
) -> LoopLegalityTarget {
    let bank = LoopVectorBank::for_short_forms(
        machine.x86_features_at_block(header),
        plan.body_specs.iter().map(|(_, spec)| spec.kind_256),
    );
    LoopLegalityTarget::for_block(machine, header, bank, true)
}

struct LoopEvalContext<'a> {
    structural: Option<&'a target_vocabulary::LegalizedStructuralContract>,
    environment: &'a ValidatedTargetRegisterEnvironment,
    keys: &'a selected_instructions::SelectedConstraintKeys,
    profile: &'static SimdProfile,
    machine: &'a FunctionMachineContext,
}

fn evaluate_loop_candidate_with_versioning(
    function: &SelectedFunction,
    candidate: &CountedVectorLoop,
    context: LoopEvalContext<'_>,
    feature: LoopFeatureAvailability,
    allow_runtime_versioning: bool,
) -> (LoopOptimizationDecision, EmitAction) {
    let LoopEvalContext {
        structural,
        environment,
        keys,
        profile,
        machine,
    } = context;
    let availability = machine.availability();
    if candidate.topology == LoopAccessTopology::Contiguous64
        || !allow_runtime_versioning
        || feature.allows_avx2()
    {
        let (decision, selected) = evaluate_loop_candidate(
            function,
            candidate,
            structural,
            environment,
            keys,
            profile,
            feature,
            machine,
        );
        let action = match selected {
            Some((shape, plan)) => EmitAction::DirectWide { shape, plan },
            None => EmitAction::None,
        };
        return (decision, action);
    }

    // Unguarded loop with `allow_runtime_versioning == true`:
    // 1. Evaluate feasibility & profitability as if AVX2 were available on the versioned path.
    let (decision, maybe_selected) = evaluate_loop_candidate(
        function,
        candidate,
        structural,
        environment,
        keys,
        profile,
        LoopFeatureAvailability::GuaranteedAvx2,
        machine,
    );
    let Some((shape, plan)) = maybe_selected else {
        return (decision, EmitAction::None);
    };

    // 2. Price narrow (2 logical 128b iters) vs wide (1 paired 256b group) for break-even.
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
        arithmetic_quarter_cycles: plan.arithmetic_quarter_cycles,
        reduction: None,
        invariant_vectors: 0,
        peak_vectors: plan.peak_vectors,
        live_gprs: plan.live_gprs,
        register_cutoff: matches!(candidate.bound, LoopBound::Runtime(_)),
    };
    let workload = PairedLoopWorkload {
        demand,
        independent32_loads: 0,
        independent32_stores: 0,
        indexed_addresses: 0,
        independent16_loads: plan.independent16_loads,
        independent16_stores: plan.independent16_stores,
        shared16_broadcasts: 0,
        in_lane_shuffles: plan.in_lane_shuffles,
        cross_lane_permutes: 0,
        encoded_bytes_per_iteration: u32::try_from(plan.body_specs.len())
            .unwrap_or(1)
            .saturating_mul(6),
    };
    let legality_target = loop_legality_target(machine, candidate.header_block, &plan);
    let constraints = LoopRegisterConstraints {
        live_through_gprs: plan.live_gprs,
        live_through_vectors: 0,
        body_peak_gprs: 1,
        body_peak_vectors: plan.peak_vectors,
        ..LoopRegisterConstraints::default()
    };
    let narrow_eval = evaluate_paired_shape(
        &workload,
        &legality_target,
        profile,
        &constraints,
        LoopShape::vector_group(1, 1, 1, false),
    );
    let wide_eval = evaluate_paired_shape(
        &workload,
        &legality_target,
        profile,
        &constraints,
        LoopShape::vector_group(2, 1, 1, false),
    );
    let narrow_quarter_cycles_per_group = narrow_eval.total_quarter_cycles.saturating_mul(2);
    let wide_quarter_cycles_per_group = wide_eval.total_quarter_cycles;
    let known_trip_groups = match candidate.bound {
        LoopBound::Runtime(_) => None,
        LoopBound::Constant(limit) => Some((limit / candidate.step) / 2),
    };

    let avx2 = CpuFeature::X86_64(X86TargetFeature::Avx2);
    match plan_loop_versioning(
        availability,
        candidate.header_block,
        avx2,
        narrow_quarter_cycles_per_group,
        wide_quarter_cycles_per_group,
        wide_eval.tier2.is_feasible(),
        known_trip_groups,
        VersioningCostBreakdown::X86_AVX2_DEFAULT,
    ) {
        VersioningDispatchPlan::StaticGuaranteed
        | VersioningDispatchPlan::ReusedDominatingGuard => {
            (decision, EmitAction::DirectWide { shape, plan })
        }
        VersioningDispatchPlan::RuntimeVersioned {
            feature: probe_feature,
            minimum_groups,
            ..
        } => (
            decision,
            EmitAction::RuntimeVersioned {
                plan,
                feature: probe_feature,
                minimum_groups,
            },
        ),
        VersioningDispatchPlan::Refused(_) => (decision, EmitAction::None),
    }
}

/// Analyze and widen qualifying counted 128- or 256-bit loops in a single function
/// with an explicit `LoopFeatureAvailability` override.
#[cfg(test)]
pub(crate) fn optimize_function_loops(
    function: &mut SelectedFunction,
    structural: Option<&target_vocabulary::LegalizedStructuralContract>,
    environment: &ValidatedTargetRegisterEnvironment,
    feature: LoopFeatureAvailability,
) -> FunctionLoopOptimizationReport {
    let discovered = discover_counted_vector_loops(function);
    let mut report = FunctionLoopOptimizationReport::default();
    if discovered.is_empty() {
        return report;
    }

    let baseline_machine = FunctionMachineContext::baseline(function, environment);
    let profile = baseline_machine.microarch_model();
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
            &baseline_machine,
        );
        if let Some((shape, plan)) = maybe_plan
            && let Some(emitted_body_block) =
                emit_selected_loop_candidate(function, &candidate, shape, &plan, environment, &keys)
        {
            simplify::simplify_loop_body_block(function, emitted_body_block);
            report.widened_loops += 1;
        }
        report.decisions.push(decision);
    }

    if report.widened_loops > 0 {
        selected_instructions::compaction::compact_with_ranges(function, None);
    }

    report
}

fn emit_selected_loop_candidate(
    function: &mut SelectedFunction,
    candidate: &CountedVectorLoop,
    shape: LoopShape,
    plan: &WideningPlan,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &selected_instructions::SelectedConstraintKeys,
) -> Option<SelectedBlockId> {
    if (shape.interleave > 1 || shape.iterations_per_vector == 4)
        && let Some(body_block) = interleave::emit_interleaved_loop(
            function,
            candidate,
            shape,
            (shape.iterations_per_vector > 1).then_some(plan),
            environment,
            keys,
        )
    {
        return Some(body_block);
    }
    if shape.iterations_per_vector == 2 {
        return cleanup::emit_widened_contiguous32_loop(
            function,
            candidate,
            plan,
            environment,
            keys,
        );
    }
    None
}

fn evaluate_loop_candidate(
    function: &SelectedFunction,
    candidate: &CountedVectorLoop,
    structural: Option<&target_vocabulary::LegalizedStructuralContract>,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &selected_instructions::SelectedConstraintKeys,
    profile: &'static SimdProfile,
    feature: LoopFeatureAvailability,
    machine: &FunctionMachineContext,
) -> (LoopOptimizationDecision, Option<(LoopShape, WideningPlan)>) {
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
        LoopAccessTopology::Contiguous64 => LoopMemoryTopology::Contiguous256,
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

    // 3. Require at least 2 logical iterations for a wider steady-state loop.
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

    // 5. Score supported widths jointly with `PairedLoopWorkload` and Tier-2 legality.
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
        arithmetic_quarter_cycles: plan.arithmetic_quarter_cycles,
        reduction: None,
        invariant_vectors: 0,
        peak_vectors: plan.peak_vectors,
        live_gprs: plan.live_gprs,
        register_cutoff: matches!(candidate.bound, LoopBound::Runtime(_)),
    };
    let workload = PairedLoopWorkload {
        demand,
        independent32_loads: 0,
        independent32_stores: 0,
        indexed_addresses: plan.load_count.saturating_add(1),
        independent16_loads: plan.independent16_loads,
        independent16_stores: plan.independent16_stores,
        shared16_broadcasts: 0,
        in_lane_shuffles: plan.in_lane_shuffles,
        cross_lane_permutes: 0,
        encoded_bytes_per_iteration: u32::try_from(plan.body_specs.len())
            .unwrap_or(1)
            .saturating_mul(6),
    };
    let legality_target = loop_legality_target(machine, candidate.header_block, &plan);
    let constraints = LoopRegisterConstraints {
        live_through_gprs: plan.live_gprs,
        live_through_vectors: 0,
        body_peak_gprs: 1,
        body_peak_vectors: plan.peak_vectors,
        ..LoopRegisterConstraints::default()
    };
    // LoopShape measures work in 128-bit units. An explicit YMM iteration
    // already covers two units and is the baseline, never a rewrite.
    let explicit_ymm = candidate.topology == LoopAccessTopology::Contiguous64;
    let mut candidates = Vec::with_capacity(4);
    if !explicit_ymm {
        candidates.push(LoopShape::vector_group(1, 1, 1, false));
    }
    candidates.push(LoopShape::vector_group(2, 1, 1, false));
    if explicit_ymm
        || (candidate.topology == LoopAccessTopology::Contiguous32 && max_iterations >= 4)
    {
        if !explicit_ymm {
            candidates.push(LoopShape::vector_group(2, 2, 1, false));
        }
        let header_features = machine.x86_features_at_block(candidate.header_block);
        if legality_target.supports_zmm_widening()
            && plan.body_specs.iter().all(|(_, spec)| {
                widening::widen_lane_equivalent_256_to_512(spec.kind_256, keys).is_some_and(
                    |(wide, _, _)| {
                        !wide.requires_avx512dq()
                            || header_features.contains(X86TargetFeature::Avx512dq)
                    },
                )
            })
        {
            candidates.push(LoopShape::vector_group(4, 1, 1, false));
        }
    }
    let joint: Vec<_> = candidates
        .into_iter()
        .map(|shape| {
            evaluate_paired_shape(&workload, &legality_target, profile, &constraints, shape)
        })
        .collect();
    let selected_joint = select_paired_evaluation(&joint);
    let evaluations: Vec<_> = joint.iter().map(|evaluation| evaluation.tier1).collect();
    let selected_tier1 = selected_joint.map(|winner| winner.tier1);
    let baseline_units = if explicit_ymm { 2 } else { 1 };
    let winning_shape = selected_joint.and_then(|winner| {
        (winner.shape.iterations_per_group() > baseline_units && winner.tier2.is_feasible())
            .then_some(winner.shape)
    });
    let widened_topology = match candidate.topology {
        LoopAccessTopology::Contiguous32 | LoopAccessTopology::Contiguous64
            if winning_shape.is_some_and(|shape| shape.iterations_per_vector == 4) =>
        {
            LoopMemoryTopology::Contiguous512
        }
        LoopAccessTopology::Contiguous32 | LoopAccessTopology::Contiguous64 => {
            LoopMemoryTopology::Contiguous256
        }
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
    if let Some(shape) = winning_shape {
        (decision, Some((shape, plan)))
    } else {
        (decision, None)
    }
}
