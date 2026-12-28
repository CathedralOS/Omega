//! Run stages 03 through 15 for application entries and private callables.
//! Hosted `x86_64` and `aarch64` bodies stream stages 04 through 08 per function
//! (in bottom-up IPRA waves when IPRA is active) so `LegalizedScalarFunction`,
//! `SelectedFunction`, `FunctionLiveness`, `FunctionLiveRanges`,
//! `FunctionRegisterHomes`, `MachineRows`, `SelectedFormEncoding`,
//! `ResolvedSelectedFunctionLayout`, and `FunctionFragment` are dropped
//! immediately per function instead of accumulating whole-program plans.
//! Callers bind measured handlers between frame planning and publication.
//! Validators can request the original stage inputs for verification.

use std::sync::Arc;

use crate::driver::observations::{NativePipelineObservation, NativePipelineStage, NativeTimings};
use artifacts::compile_timings::{BoundaryCounts, StageMeta};
use instruction_selection::OptimizedSelectionPipelineError;
use optimization_core::{OptimizationWorkBudget, PostTerminalOptimizationSelections};
use placement::FunctionRelativeOptimizationRealizationError;
use provider_realization::abstract_lowering::VerifiedNativeArtifactInput;
use selected_rewrites::SelectedInstructionOptimizationError;
use target_lowering::{
    OptimizedTargetLoweringRequest, RetainedTargetOperations, TargetLoweringOutput,
};

pub use target_lowering::NativeBodyPlanningError;

/// Each ordered range projects one lowered graph at a time. Only explicit
/// validation keeps the original target graphs. The receiving
/// native lowerer runs no Psi passes (`wiki/spec/terminal-psi/product.md#optimization-ordering`).
pub fn plan_native_body(
    input: VerifiedNativeArtifactInput,
    target: OptimizedTargetLoweringRequest<'_>,
    selections: &PostTerminalOptimizationSelections,
    budget: OptimizationWorkBudget,
    observation: &NativePipelineObservation,
    retain_original: bool,
) -> Result<TargetLoweringOutput, NativeBodyPlanningError> {
    observation.enter(NativePipelineStage::AbstractToTarget);
    let abstract_ops = observation
        .timings
        .is_enabled()
        .then(|| input.optimization_input().abstract_operation_count());
    observation.timings.measure_counted(
        StageMeta::new("Native 03", "AbstractOperations", "TargetOperations"),
        || {
            target_lowering::lower_abstract_body_in::<super::RegisterWorkers>(
                input.into_optimization_input(),
                selections.selections(),
                budget,
                target,
                retain_original,
            )
        },
        |result| {
            let input = abstract_ops.unwrap_or(0);
            match result {
                Ok(output) => BoundaryCounts::new(
                    input,
                    "abstract_ops",
                    output.plan.execution_plan().target_operation_count(),
                    "target_ops",
                ),
                Err(_) => BoundaryCounts::input(input, "abstract_ops"),
            }
        },
    )
}

struct StreamedAuditOriginals {
    target_operations: RetainedTargetOperations,
    selection: Arc<selected_rewrites::RetainedSelection>,
}

#[derive(Debug)]
pub(crate) enum OptimizedVerifiedPhysicalPipelineError {
    SelectedOptimization(SelectedInstructionOptimizationError),
    RegisterEnvironment(register_environment::TargetRegisterEnvironmentValidationError),
    Selection(OptimizedSelectionPipelineError),
    RegisterAllocation(allocation::RegisterAllocationError),
    Encoding(encoding_admission::OptimizedSelectedFormEncodingError),
    Layout(placement::LayoutError),
    FunctionRelativeRealization(FunctionRelativeOptimizationRealizationError),
}

impl std::fmt::Display for OptimizedVerifiedPhysicalPipelineError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str("common physical staging failed: ")?;
        match self {
            Self::SelectedOptimization(error) => {
                write!(formatter, "SelectedOptimization({error})")
            }
            Self::RegisterEnvironment(error) => write!(formatter, "RegisterEnvironment({error:?})"),
            Self::Selection(error) => write!(formatter, "Selection({error:?})"),
            Self::RegisterAllocation(error) => write!(formatter, "RegisterAllocation({error:?})"),
            Self::Encoding(error) => write!(formatter, "Encoding({error:?})"),
            Self::Layout(error) => write!(formatter, "Layout({error:?})"),
            Self::FunctionRelativeRealization(error) => {
                write!(formatter, "FunctionRelativeRealization({error:?})")
            }
        }
    }
}

impl std::error::Error for OptimizedVerifiedPhysicalPipelineError {}

impl OptimizedVerifiedPhysicalPipelineError {
    /// The selected optimization that this target has no implementation of, when that is
    /// why staging failed.
    pub(crate) fn unimplemented_optimization(&self) -> Option<optimization_core::Optimization> {
        match self {
            Self::SelectedOptimization(error) => error.unimplemented_optimization(),
            Self::RegisterAllocation(error) => error.unimplemented_optimization(),
            Self::Layout(error) => error.unimplemented_optimization(),
            Self::RegisterEnvironment(_)
            | Self::Selection(_)
            | Self::Encoding(_)
            | Self::FunctionRelativeRealization(_) => None,
        }
    }
}

fn architecture_target_label(architecture: target::Architecture) -> &'static str {
    match architecture {
        target::Architecture::X86_64 => "x86_64",
        target::Architecture::Aarch64 => "arm64",
        target::Architecture::Alpha => "alpha",
        target::Architecture::Riscv64 => "riscv64",
        target::Architecture::Wasm32 => "wasm32",
        target::Architecture::Wasm64 => "wasm64",
    }
}

/// A selected native optimization that the target has no implementation of fails the build
/// with its name and the target, never by running without it.
pub(crate) fn unimplemented_optimization(
    optimization: optimization_core::Optimization,
    architecture: target::Architecture,
) -> Vec<diagnostics::Diagnostic> {
    let target = architecture_target_label(architecture);
    vec![
        diagnostics::Diagnostic::error(format!(
            "not supported yet: native optimization `{}` is not implemented for {target} targets; \
             remove it from the build's optimizations; no output was installed",
            optimization.build_case_name(),
        ))
        .with_refusal_kind(diagnostics::NativeRefusalKind::UnimplementedOptimization),
    ]
}

/// Compact streamed body produced after stages 04–08 finish per function.
/// Holds NO whole-program `SelectedFunction`, `MachineRows`, `SelectedFormEncoding`,
/// `ResolvedMachineLayout`, or `FunctionFragment` on normal builds.
pub(crate) struct StreamedPhysicalBody {
    pub stage: entry_planning::streaming::StreamedPreparedBody,
    emission_session: placement::streaming::PreparedEmissionSession,
    emissions: Vec<placement::streaming::StreamedFunctionEmission>,
    projections: Vec<image_emission::StreamedFunctionProjection>,
    audit_originals: Option<StreamedAuditOriginals>,
}

/// Bound streamed body ready for final text placement, object assembly, PCC
/// verification, and image projection.
pub(crate) struct BoundStreamedBody {
    pub stage: entry_planning::streaming::StreamedBoundBody,
    emission_session: placement::streaming::PreparedEmissionSession,
    emissions: Vec<placement::streaming::StreamedFunctionEmission>,
    projections: Vec<image_emission::StreamedFunctionProjection>,
    audit_originals: Option<StreamedAuditOriginals>,
    total_instructions: u64,
}

impl StreamedPhysicalBody {
    pub(crate) fn bind(
        self,
        handlers: &entry_planning::RetainedHandlerMeasurements,
        root: Option<installation_conditions::InstalledPhysicalStackRoot>,
    ) -> Result<BoundStreamedBody, Vec<diagnostics::Diagnostic>> {
        let total_instructions = self.stage.total_instructions();
        let stage =
            entry_planning::streaming::bind_streamed_function_body(self.stage, handlers, root)
                .map_err(|reason| {
                    vec![diagnostics::Diagnostic::error(reason).with_refusal_kind(
                        diagnostics::NativeRefusalKind::PhysicalBodyPipelineFailed,
                    )]
                })?;
        Ok(BoundStreamedBody {
            stage,
            emission_session: self.emission_session,
            emissions: self.emissions,
            projections: self.projections,
            audit_originals: self.audit_originals,
            total_instructions,
        })
    }
}

pub(crate) fn checked_target(
    target: TargetLoweringOutput,
) -> Result<
    (
        native_body_plan::NativeBodyPlan,
        Option<RetainedTargetOperations>,
    ),
    &'static str,
> {
    let TargetLoweringOutput {
        plan,
        replay: target_operations,
    } = target;
    if plan.semantic_facts().retains_stage_inputs() != target_operations.is_some()
        || target_operations
            .as_ref()
            .is_some_and(|original| !original.belongs_to(plan.semantic_facts()))
    {
        return Err(
            "target replay belongs to another publication or disagrees with stage retention",
        );
    }

    Ok((plan, target_operations))
}

/// Scalar targets have function-local allocation. A worker holds one selected
/// function at a time and appends directly to its range output. Delay errors
/// from later stages until all earlier stages have succeeded in source order.
pub(crate) trait FunctionEmitter: Send + Sized {
    type Selected;
    fn select(
        &mut self,
        source: &legalized_operations::LegalizedScalarFunction,
    ) -> Result<Self::Selected, String>;
    fn count(function: &Self::Selected) -> u64;
    fn optimize(function: &mut Self::Selected);
    fn allocate(&mut self, function: Self::Selected) -> Result<u64, String>;
    fn encode(&mut self) -> Result<(), String>;
}

pub(crate) struct EmittedRange<Output> {
    pub output: Output,
    pub allocation_error: Option<String>,
    pub encoding_error: Option<String>,
}

enum Sources<'a> {
    Owned(&'a mut [legalized_operations::LegalizedScalarFunction]),
    Retained(&'a [legalized_operations::LegalizedScalarFunction]),
}

impl Sources<'_> {
    fn rows(&self) -> &[legalized_operations::LegalizedScalarFunction] {
        match self {
            Self::Owned(rows) => rows,
            Self::Retained(rows) => rows,
        }
    }
}

pub(crate) fn stream_functions<Output: FunctionEmitter>(
    plan: Arc<legalized_operations::PreparedExecutionPlan>,
    observation: &NativePipelineObservation,
    init: impl Fn() -> Output + Sync + Send,
) -> Result<Vec<EmittedRange<Output>>, String> {
    use legalized_operations::function_ranges::map_ranges;
    let run = |mut sources: Sources<'_>| {
        let mut output = init();
        let mut allocation_error = None;
        let mut encoding_error = None;
        let timings = observation.timings.child();
        for index in 0..sources.rows().len() {
            let source = &sources.rows()[index];
            let mut function = timings.measure_counted(
                StageMeta::new("Native 04", "TargetOperations", "SelectedInstructions"),
                || output.select(source),
                |result| {
                    let count = source
                        .blocks
                        .iter()
                        .map(|block| block.instructions.len() as u64)
                        .sum();
                    match result {
                        Ok(function) => BoundaryCounts::new(
                            count,
                            "target_ops",
                            Output::count(function),
                            "machine_instructions",
                        ),
                        Err(_) => BoundaryCounts::input(count, "target_ops"),
                    }
                },
            )?;
            if let Sources::Owned(rows) = &mut sources {
                let consumed = &mut rows[index];
                consumed.blocks = Vec::new();
                consumed.structural = None;
                consumed.provenance = Default::default();
            }
            if allocation_error.is_some() {
                continue;
            }
            let selected = instruction_count(observation, || Output::count(&function));
            let optimized = timings.measure_counted(
                StageMeta::new("Native 05", "SelectedInstructions", "OptimizedInstructions"),
                || {
                    Output::optimize(&mut function);
                    instruction_count(observation, || Output::count(&function))
                },
                |count| {
                    BoundaryCounts::new(
                        selected,
                        "machine_instructions",
                        *count,
                        "machine_instructions",
                    )
                },
            );
            let result = timings.measure_counted(
                StageMeta::new("Native 06", "OptimizedInstructions", "FramedBody"),
                || output.allocate(function),
                |result| match result {
                    Ok(count) => BoundaryCounts::new(
                        optimized,
                        "machine_instructions",
                        *count,
                        "machine_instructions",
                    ),
                    Err(_) => BoundaryCounts::input(optimized, "machine_instructions"),
                },
            );
            if let Err(reason) = result {
                allocation_error = Some(reason);
            } else if encoding_error.is_none() {
                encoding_error = output.encode().err();
            }
        }
        Ok::<_, String>((
            EmittedRange {
                output,
                allocation_error,
                encoding_error,
            },
            timings,
        ))
    };
    let outcomes = match Arc::try_unwrap(plan) {
        Ok(prepared) => {
            let mut functions = prepared.into_plan().scalar_functions;
            legalized_operations::function_ranges::map_chunks_mut::<super::RegisterWorkers, _, _>(
                &mut functions,
                |rows| run(Sources::Owned(rows)),
            )
        }
        Err(retained) => {
            let functions = &retained.plan().scalar_functions;
            map_ranges::<super::RegisterWorkers, _>(functions.len(), |range| {
                run(Sources::Retained(&functions[range]))
            })
        }
    };
    let mut ranges = Vec::with_capacity(outcomes.len());
    for outcome in outcomes {
        let (range, timings) = outcome?;
        observation.timings.include(timings);
        ranges.push(range);
    }
    observation.enter(NativePipelineStage::SelectedOptimization);
    observation.enter(NativePipelineStage::RegisterAllocation);
    Ok(ranges)
}

fn instruction_count(observation: &NativePipelineObservation, count: impl FnOnce() -> u64) -> u64 {
    if observation.timings.is_enabled() {
        count()
    } else {
        0
    }
}

fn body_error(reason: impl Into<String>) -> BodyEmissionError {
    BodyEmissionError::Object(vec![
        diagnostics::Diagnostic::error(reason.into())
            .with_refusal_kind(diagnostics::NativeRefusalKind::PhysicalBodyPipelineFailed),
    ])
}

fn map_selection_error(error: OptimizedSelectionPipelineError) -> BodyEmissionError {
    match error {
        OptimizedSelectionPipelineError::RegisterEnvironment(reason) => {
            OptimizedVerifiedPhysicalPipelineError::RegisterEnvironment(reason).into()
        }
        OptimizedSelectionPipelineError::BodyBindings(reason) => body_error(reason),
        OptimizedSelectionPipelineError::InvalidMicroarchProfile(reason) => body_error(reason),
        OptimizedSelectionPipelineError::Installation(reason) => {
            BodyEmissionError::Installation(reason)
        }
        other @ OptimizedSelectionPipelineError::Binding(_)
        | other @ OptimizedSelectionPipelineError::Selection(_) => {
            OptimizedVerifiedPhysicalPipelineError::Selection(other).into()
        }
    }
}

fn map_allocation_error(error: allocation::RegisterAllocationError) -> BodyEmissionError {
    match error {
        allocation::RegisterAllocationError::Frame(frame_error) => match frame_error {
            allocation::PhysicalFrameError::CalleeSaveStorage(error) => BodyEmissionError::from(
                FunctionRelativeOptimizationRealizationError::CalleeSaveStorage(error),
            ),
            allocation::PhysicalFrameError::FrameLayout(error) => BodyEmissionError::from(
                FunctionRelativeOptimizationRealizationError::FrameLayout(error),
            ),
            allocation::PhysicalFrameError::FrameProtocol(error) => BodyEmissionError::from(
                FunctionRelativeOptimizationRealizationError::FrameProtocol(error),
            ),
        },
        other @ allocation::RegisterAllocationError::RecoveryCatalog(_)
        | other @ allocation::RegisterAllocationError::FixedSegments(_)
        | other @ allocation::RegisterAllocationError::FixedViewCopies(_)
        | other @ allocation::RegisterAllocationError::FixedViewHomes(_)
        | other @ allocation::RegisterAllocationError::Reanalysis(_)
        | other @ allocation::RegisterAllocationError::Rematerialization(_)
        | other @ allocation::RegisterAllocationError::RuntimeSpill(_)
        | other @ allocation::RegisterAllocationError::Legality(_)
        | other @ allocation::RegisterAllocationError::Homes(_)
        | other @ allocation::RegisterAllocationError::Admission(_)
        | other @ allocation::RegisterAllocationError::PostAllocationMachine(_) => {
            OptimizedVerifiedPhysicalPipelineError::RegisterAllocation(other).into()
        }
    }
}

fn map_streamed_emission_error(
    error: placement::streaming::StreamedEmissionError,
) -> BodyEmissionError {
    match error {
        placement::streaming::StreamedEmissionError::Encoding(error) => match error {
            placement::encoding::FunctionBodyEncodingError::Encoding(error) => {
                OptimizedVerifiedPhysicalPipelineError::Encoding(error).into()
            }
            placement::encoding::FunctionBodyEncodingError::BodyContracts(reason)
            | placement::encoding::FunctionBodyEncodingError::WindowsInternet(reason)
            | placement::encoding::FunctionBodyEncodingError::FixedActivation(reason) => {
                body_error(reason)
            }
            placement::encoding::FunctionBodyEncodingError::FrameProtocol(error) => {
                BodyEmissionError::from(
                    FunctionRelativeOptimizationRealizationError::FrameProtocol(error),
                )
            }
        },
        placement::streaming::StreamedEmissionError::Layout(error) => match error {
            placement::FunctionTextLayoutError::Layout(error) => {
                OptimizedVerifiedPhysicalPipelineError::Layout(error).into()
            }
            placement::FunctionTextLayoutError::Realization(error) => {
                BodyEmissionError::from(error)
            }
            placement::FunctionTextLayoutError::Object(error) => object_publication_error(error),
            error @ placement::FunctionTextLayoutError::Fragment(_)
            | error @ placement::FunctionTextLayoutError::Frame(_)
            | error @ placement::FunctionTextLayoutError::Placement(_)
            | error @ placement::FunctionTextLayoutError::PccWitness(_) => {
                body_error(error.to_string())
            }
        },
    }
}

/// Split the most expensive functions between workers. Reverse each successive
/// group so the worker taking the largest row gets the smallest in the next
/// group. Ties use wave order. Execution within each queue stays in wave order.
fn distribute_wave(
    weights: impl ExactSizeIterator<Item = usize>,
    workers: usize,
    ranked: &mut Vec<(std::cmp::Reverse<usize>, usize)>,
    assignments: &mut Vec<usize>,
) {
    ranked.clear();
    assignments.resize(weights.len(), 0);
    ranked.extend(
        weights
            .enumerate()
            .map(|(index, weight)| (std::cmp::Reverse(weight), index)),
    );
    ranked.sort_unstable();
    for (group_index, group) in ranked.chunks(workers.max(1)).enumerate() {
        for (position, &(_, index)) in group.iter().enumerate() {
            assignments[index] = if group_index.is_multiple_of(2) {
                position
            } else {
                workers - 1 - position
            };
        }
    }
}

#[test]
fn distribute_wave_spreads_large_neighbors_and_reuses_shorter_rosters() {
    let mut ranked = Vec::new();
    let mut assignments = Vec::new();
    distribute_wave(
        [90, 80, 70, 50, 40, 30, 10].into_iter(),
        3,
        &mut ranked,
        &mut assignments,
    );
    assert_eq!(assignments, [0, 1, 2, 2, 1, 0, 0]);
    distribute_wave([2, 4, 4, 1].into_iter(), 2, &mut ranked, &mut assignments);
    assert_eq!(assignments, [1, 0, 1, 0]);
    distribute_wave([1].into_iter(), 1, &mut ranked, &mut assignments);
    assert_eq!(assignments, [0]);
}

/// One exclusive set of stage buffers per worker for the entire body.
struct WaveScratch<'session> {
    selection: instruction_selection::streaming::SelectionWorkerScratch<'session>,
    optimization: selected_rewrites::streaming::SelectedOptWorkerScratch<'session>,
    allocation: allocation::streaming::AllocationWorkerScratch,
    emission: placement::streaming::EmissionWorkerScratch,
    timings: NativeTimings,
}

/// Stream hosted `x86_64` / `aarch64` stages 04 -> 05 -> 06 -> 07 -> 08 per
/// function (in bottom-up IPRA waves when IPRA is enabled), dropping all
/// heavy per-function IR immediately after projecting `StreamedFunctionEmission`
/// and `StreamedFunctionProjection`.
pub(crate) fn stream_physical_body(
    target: TargetLoweringOutput,
    entry_execution: Option<provider_admission::AdmittedInstalledEntryExecution>,
    requirements: Vec<installation_conditions::InstalledInterruptStackRequirement>,
    retain_object_readback: bool,
    observation: &NativePipelineObservation,
) -> Result<StreamedPhysicalBody, BodyEmissionError> {
    let (plan, target_operations) = checked_target(target).map_err(body_error)?;
    let retain_stage_inputs = plan.semantic_facts().retains_stage_inputs();
    let collect_traffic_metrics =
        std::env::var_os("OMEGA_LOOP_OPT_TIER3_TRIAL").is_some_and(|value| value == "1");

    observation.enter(NativePipelineStage::InstructionSelection);
    let mut selection_session =
        instruction_selection::streaming::PreparedSelectionSession::prepare::<super::RegisterWorkers>(
            instruction_selection::SelectionInput {
                body: plan,
                entry_execution,
                stack: requirements,
            },
        )
        .map_err(map_selection_error)?;

    let native_target = selection_session.target();
    let function_count = selection_session.function_count();
    let ordered_machines = selection_session.ordered_machines().to_vec();
    let check_installed_branches = selection_session
        .installations()
        .installed_entry_execution()
        .is_some_and(|execution| !execution.scope().fatal_entries().is_empty());
    let has_installed_interrupts = !selection_session
        .installations()
        .installed_interrupts()
        .entries()
        .is_empty();
    let retain_readback = retain_stage_inputs
        || retain_object_readback
        || check_installed_branches
        || has_installed_interrupts;

    let mut opt_session = selected_rewrites::streaming::PreparedSelectedOptimization::prepare(
        native_target,
        selection_session.psi(),
        selection_session.entry(),
        selection_session.work_schedule(),
        selection_session.optimization_unit(),
        selection_session.custody(),
        selection_session.register_environment().clone(),
        selection_session.selections().clone(),
        selection_session.budget_per_pass(),
        Arc::clone(selection_session.base_contracts()),
        ordered_machines.clone(),
        selection_session.has_any_x86_probe(),
    )
    .map_err(OptimizedVerifiedPhysicalPipelineError::SelectedOptimization)?;

    let alloc_session = allocation::streaming::PreparedAllocationSession::prepare(
        allocation::streaming::StreamingAllocationConfig {
            psi: selection_session.psi(),
            work_schedule: selection_session.work_schedule(),
            entry: selection_session.entry(),
            target: native_target,
            optimization_unit: selection_session.optimization_unit(),
            contracts: Arc::clone(selection_session.base_contracts()),
            ordered_machines: ordered_machines.clone(),
            environment: selection_session.register_environment().clone(),
            selections: selection_session.selections().clone(),
            budget_per_pass: selection_session.budget_per_pass(),
            custody: selection_session.custody(),
            installations: Arc::clone(selection_session.installations()),
            retain_stage_inputs,
            retain_readback,
            has_fixed_activations: selection_session.has_fixed_activations(),
            collect_traffic_metrics,
        },
    )
    .map_err(map_allocation_error)?;

    // Unified Pass 0: collect interprocedural caller ranges, x86 AVX dispatch,
    // Stage 05 summaries (encoded scalar / VZeroUpper / x86 features), and IPRA
    // call summaries without retaining any `SelectedFunction`.
    let run_stage05_observer = opt_session.needs_pass0();
    let need_call_summaries = alloc_session.ipra_enabled()
        || (selection_session
            .selections()
            .contains(optimization_core::Optimization::PostAllocPeephole)
            && selection_session
                .selections()
                .contains(optimization_core::Optimization::InterproceduralRegisterAllocation)
            && function_count >= 2);
    let (call_summaries, stage05_summaries) = if selection_session.needs_selection_prepass()
        || run_stage05_observer
        || need_call_summaries
    {
        selection_session
            .run_prepass::<super::RegisterWorkers, _, _, SelectedInstructionOptimizationError>(
                run_stage05_observer,
                need_call_summaries,
                opt_session.pass0_needs_materialized_contracts(),
                || Ok(opt_session.new_pass0_worker()),
                |worker, sorted_index, function, ranges| {
                    opt_session.observe_pass0_function(worker, sorted_index, function, ranges)
                },
            )
            .map_err(|outcome| match outcome {
                Ok(sel_error) => map_selection_error(sel_error),
                Err(opt_error) => {
                    OptimizedVerifiedPhysicalPipelineError::SelectedOptimization(opt_error).into()
                }
            })?
    } else {
        (Vec::new(), Vec::new())
    };
    if run_stage05_observer {
        opt_session.finalize_pass0(stage05_summaries);
    }

    let waves = alloc_session.compute_waves(&call_summaries);
    let emit_session = placement::streaming::PreparedEmissionSession::prepare(
        placement::streaming::StreamingEmissionConfig {
            target: native_target,
            environment: selection_session.register_environment().clone(),
            contracts: Arc::clone(selection_session.base_contracts()),
            selections: selection_session.selections().clone(),
            budget: selection_session.budget_per_pass(),
            ordered_machines: ordered_machines.clone(),
            code_layout_machines: selection_session.code_layout_machines().to_vec(),
            call_summaries,
            has_fixed_activations: selection_session.has_fixed_activations(),
            retain_stage_inputs,
            retain_readback,
            check_installed_branches,
        },
    )
    .map_err(map_streamed_emission_error)?;

    let semantic_strictly_sorted = selection_session
        .semantic()
        .program
        .functions
        .windows(2)
        .all(|pair| pair[0].machine < pair[1].machine);

    let mut alloc_facts_slots: Vec<Option<allocation::streaming::StreamedFunctionAllocationFacts>> =
        (0..function_count).map(|_| None).collect();
    let mut emission_slots: Vec<Option<placement::streaming::StreamedFunctionEmission>> =
        (0..function_count).map(|_| None).collect();
    let mut projection_slots: Vec<Option<image_emission::StreamedFunctionProjection>> =
        (0..function_count).map(|_| None).collect();
    let mut snapshot_slots: Vec<
        Option<selected_rewrites::streaming::RetainedFunctionStage05Snapshots>,
    > = if retain_stage_inputs {
        (0..function_count).map(|_| None).collect()
    } else {
        Vec::new()
    };

    let mut any_structural_changes = false;
    let mut pair_rule_phase: Option<optimization_core::OptimizationExecutionPhase> = None;
    let mut pair_rule_transformations = Vec::new();
    let mut ipra_table = alloc_session.new_ipra_table();

    observation.enter(NativePipelineStage::SelectedOptimization);
    observation.enter(NativePipelineStage::RegisterAllocation);
    observation.enter(NativePipelineStage::SelectedFormEncoding);

    use worker_budget::prelude::*;
    let mut sources = selection_session.take_wave_sources();
    let worker_count =
        worker_budget::current_workers().min(waves.iter().map(Vec::len).max().unwrap_or(0));
    let mut workers = (0..worker_count)
        .into_par_iter()
        .map(|_| {
            let scratch = WaveScratch {
                selection: selection_session
                    .new_worker_scratch()
                    .map_err(map_selection_error)?,
                optimization: opt_session.new_worker_scratch(),
                allocation: alloc_session.new_worker_scratch(),
                emission: emit_session.new_worker_scratch(),
                timings: observation.timings.child(),
            };
            Ok((
                scratch,
                Vec::new(),
                std::collections::VecDeque::new(),
                Ok(()),
            ))
        })
        .collect::<Result<Vec<_>, BodyEmissionError>>()?;
    let semantic_program = &selection_session.semantic().program;
    let publication_facts = selection_session.base_contracts().publication();
    let mut ranked = Vec::new();
    let mut assignments = Vec::new();
    for wave in waves {
        let active = &mut workers[..worker_count.min(wave.len())];
        distribute_wave(
            wave.iter()
                .map(|entry| selection_session.selection_work(entry.index)),
            active.len(),
            &mut ranked,
            &mut assignments,
        );
        for (&entry, &worker) in wave.iter().zip(&assignments) {
            active[worker].1.push((entry, sources.take(entry.index)));
        }
        active
            .par_iter_mut()
            .for_each(|(scratch, jobs, results, status)| {
                let timings = &scratch.timings;
                results.reserve(jobs.len());
                *status = jobs.drain(..).try_for_each(|(sched, source)| {
                    let sorted_index = sched.index;

                    // Stage 04: TargetOperations -> SelectedInstructions (drops LegalizedScalarFunction)
                    let sel_out = timings
                        .measure_counted(
                            StageMeta::new("Native 04", "TargetOperations", "SelectedInstructions"),
                            || {
                                selection_session.select_wave_function(
                                    sorted_index,
                                    source,
                                    &mut scratch.selection,
                                )
                            },
                            |result| match result {
                                Ok(output) => BoundaryCounts::new(
                                    output.target_op_count,
                                    "target_ops",
                                    output.selected_instruction_count,
                                    "machine_instructions",
                                ),
                                Err(_) => BoundaryCounts::input(0, "target_ops"),
                            },
                        )
                        .map_err(map_selection_error)?;
                    let selected_count = sel_out.selected_instruction_count;

                    // Stage 05: SelectedInstructions -> OptimizedInstructions
                    let opt_out = timings
                        .measure_counted(
                            StageMeta::new(
                                "Native 05",
                                "SelectedInstructions",
                                "OptimizedInstructions",
                            ),
                            || {
                                opt_session.optimize_function(
                                    sorted_index,
                                    sel_out.function,
                                    sel_out.selected_value_ranges,
                                    retain_stage_inputs,
                                    &mut scratch.optimization,
                                )
                            },
                            |result| match result {
                                Ok(output) => BoundaryCounts::new(
                                    selected_count,
                                    "machine_instructions",
                                    output.instruction_count,
                                    "machine_instructions",
                                ),
                                Err(_) => {
                                    BoundaryCounts::input(selected_count, "machine_instructions")
                                }
                            },
                        )
                        .map_err(OptimizedVerifiedPhysicalPipelineError::SelectedOptimization)?;
                    let optimized_count = opt_out.instruction_count;

                    // Stage 06: OptimizedInstructions -> FramedFunction
                    let handoff = timings
                        .measure_counted(
                            StageMeta::new("Native 06", "OptimizedInstructions", "FramedBody"),
                            || {
                                alloc_session.allocate_and_frame_function(
                                    sorted_index,
                                    Arc::new(opt_out.function),
                                    opt_out.final_value_ranges,
                                    opt_session.use_vex_xmm_saves(sorted_index),
                                    &ipra_table,
                                    sched.ipra_eligible,
                                    sched.has_direct_internal_nontail_caller,
                                    semantic_program,
                                    semantic_strictly_sorted,
                                    &mut scratch.allocation,
                                )
                            },
                            |result| match result {
                                Ok(output) => BoundaryCounts::new(
                                    optimized_count,
                                    "machine_instructions",
                                    output.machine_rows.instruction_count() as u64,
                                    "machine_instructions",
                                ),
                                Err(_) => {
                                    BoundaryCounts::input(optimized_count, "machine_instructions")
                                }
                            },
                        )
                        .map_err(map_allocation_error)?;
                    let framed_count = handoff.machine_rows.instruction_count() as u64;

                    // Stage 07+08 (+ image-emission projection while FunctionFragment is live)
                    let machine = handoff.facts.machine;
                    let pub_fn = publication_facts
                        .function(machine)
                        .ok_or_else(|| body_error("current function has no publication facts"))?;
                    let (emission, projection) = timings
                        .measure_counted(
                            StageMeta::new("Native 07", "FramedBody", "EmittedFunction"),
                            || {
                                emit_session.encode_and_emit_function(
                                    sorted_index,
                                    &handoff.function,
                                    handoff.value_ranges.as_deref(),
                                    &handoff.machine_rows,
                                    &handoff.facts.layout,
                                    handoff.protocol.recipe(),
                                    handoff.facts.is_private_windows_x64(),
                                    &mut scratch.emission,
                                    |fragment, _applied| {
                                        image_emission::project_streamed_function(
                                            native_target,
                                            fragment,
                                            &handoff.facts.layout,
                                            pub_fn,
                                            handoff.facts.internal_calls(),
                                            handoff.facts.boundary_settlements(),
                                            handoff.facts.port_writes(),
                                        )
                                    },
                                )
                            },
                            |result| match result {
                                Ok((emitted, _)) => BoundaryCounts::new(
                                    framed_count,
                                    "machine_instructions",
                                    emitted.occupied_byte_count,
                                    "emitted_bytes",
                                ),
                                Err(_) => {
                                    BoundaryCounts::input(framed_count, "machine_instructions")
                                }
                            },
                        )
                        .map_err(|outcome| match outcome {
                            Ok(emit_error) => map_streamed_emission_error(emit_error),
                            Err(proj_error) => BodyEmissionError::Object(vec![
                            diagnostics::Diagnostic::error(format!(
                                "native artifact fragment object publication failed: {proj_error}"
                            ))
                            .with_refusal_kind(
                                diagnostics::NativeRefusalKind::ObjectPublicationFailed,
                            ),
                        ]),
                        })?;

                    // Drop heavy per-function Stage 06 outputs immediately before next function!
                    let allocation::streaming::AllocatedFunctionHandoff {
                        function,
                        value_ranges,
                        machine_rows,
                        protocol,
                        ipra_clobbers,
                        facts,
                    } = handoff;
                    drop(function);
                    drop(value_ranges);
                    drop(machine_rows);
                    drop(protocol);

                    results.push_back((
                        sorted_index,
                        ipra_clobbers,
                        facts,
                        emission,
                        projection,
                        opt_out.has_structural_changes,
                        opt_out.pair_rule_phase,
                        opt_out.pair_rule_transformations,
                        opt_out.snapshots,
                    ));
                    Ok::<_, BodyEmissionError>(())
                });
            });

        // Every caller in the next wave sees the same complete clobber table.
        // Each worker stops at its first error. The first missing result in
        // wave order is therefore exactly the error to report.
        for &worker in &assignments {
            let (_, _, results, status) = &mut active[worker];
            let (
                sorted_index,
                ipra_clobbers,
                facts,
                emission,
                projection,
                structural_changed,
                phase,
                transformations,
                snapshots,
            ) = match results.pop_front() {
                Some(output) => output,
                None => {
                    return Err(std::mem::replace(status, Ok(())).expect_err("missing wave result"));
                }
            };
            if let Some((callee_machine, clobbered_units)) = ipra_clobbers {
                ipra_table.insert(callee_machine, clobbered_units);
            }
            any_structural_changes |= structural_changed;
            if pair_rule_phase.is_none() {
                pair_rule_phase = phase;
            }
            pair_rule_transformations.extend(transformations);
            alloc_facts_slots[sorted_index] = Some(facts);
            emission_slots[sorted_index] = Some(emission);
            projection_slots[sorted_index] = Some(projection);
            if let Some(snap) = snapshots {
                snapshot_slots[sorted_index] = Some(snap);
            }
        }
    }

    for (scratch, _, _, _) in workers {
        observation.timings.include(scratch.timings);
    }
    drop(sources);
    drop(ipra_table);

    let collected_facts: Vec<_> = alloc_facts_slots
        .into_iter()
        .map(|slot| slot.expect("every function completed Stage 06"))
        .collect();
    let emissions: Vec<_> = emission_slots
        .into_iter()
        .map(|slot| slot.expect("every function completed Stage 07+08"))
        .collect();
    let projections: Vec<_> = projection_slots
        .into_iter()
        .map(|slot| slot.expect("every function completed object projection"))
        .collect();

    let opt_history = selected_instruction_analyses::SelectedOptimizationRecord {
        transformations: pair_rule_transformations,
        ..Default::default()
    };

    let audit_body_facts = retain_stage_inputs.then(|| selection_session.clone_body_facts());
    let finalized_alloc = alloc_session
        .finalize(
            collected_facts,
            &selection_session.semantic().program,
            audit_body_facts,
            opt_history,
            any_structural_changes,
            pair_rule_phase,
        )
        .map_err(map_allocation_error)?;

    if collect_traffic_metrics {
        let policy = super::tier3_trial::Tier3TrialPolicy::default();
        if super::tier3_trial::should_run_tier3_trial(0, finalized_alloc.total_instructions, policy)
        {
            let metrics = finalized_alloc.traffic_metrics;
            let verdict = super::tier3_trial::compare_allocation_metrics(metrics, metrics, policy);
            eprintln!(
                "OMEGA_LOOP_OPT_TIER3_TRIAL instructions={} spills={} copies={} verdict={verdict:?}",
                metrics.total_instructions,
                metrics.total_spills(),
                metrics.register_copies,
            );
        }
    }

    let audit_originals = if retain_stage_inputs {
        let snapshots: Vec<_> = snapshot_slots
            .into_iter()
            .map(|slot| slot.expect("retain_stage_inputs captured Stage 05 snapshots"))
            .collect();
        let optimized_plan = Arc::clone(
            &finalized_alloc
                .header_frame_program
                .instructions
                .machine
                .selected,
        );
        let selection_replay = opt_session.assemble_retained_selection(snapshots, optimized_plan);
        let target_ops = target_operations.ok_or_else(|| {
            body_error("target replay is missing when stage retention was requested")
        })?;
        Some(StreamedAuditOriginals {
            target_operations: target_ops,
            selection: selection_replay,
        })
    } else {
        if target_operations.is_some() {
            return Err(body_error(
                "target replay present when stage retention was not requested",
            ));
        }
        None
    };

    drop(opt_session);
    // `alloc_session` was consumed by `finalize`, so `selection_session.installations`
    // now has strong_count == 1 and unwraps with zero cloning.
    let body_facts = selection_session.into_body_facts();
    // All waves have joined. Return freed worker pages before allocating
    // the contiguous object, witness and image buffers.
    worker_budget::purge_phase_memory();

    let stage =
        entry_planning::streaming::prepare_streamed_function_body(finalized_alloc, body_facts)
            .map_err(|error| match error {
                entry_planning::BodyPreparationError::Imports(reason) => body_error(reason),
            })?;

    Ok(StreamedPhysicalBody {
        stage,
        emission_session: emit_session,
        emissions,
        projections,
        audit_originals,
    })
}

pub(crate) struct BodyObject {
    pub projection: native_artifact::FragmentObjectProjection,
    pub originals: Option<Arc<published_object_verification::RetainedPhysicalInputs>>,
    #[cfg(test)]
    pub pcc_witness: Arc<[u8]>,
}

pub(crate) fn publish_streamed_body_with_index(
    bound: BoundStreamedBody,
    pcc_index: &native_pcc_verifier::PsiVerificationIndex,
    observation: &NativePipelineObservation,
) -> Result<BodyObject, BodyEmissionError> {
    publish_streamed_body_inner(bound, Some(pcc_index), observation)
}

#[cfg(test)]
pub(crate) fn publish_streamed_body_for_unit_fixture(
    bound: BoundStreamedBody,
    observation: &NativePipelineObservation,
) -> Result<BodyObject, BodyEmissionError> {
    publish_streamed_body_inner(bound, None, observation)
}

fn publish_streamed_body_inner(
    bound: BoundStreamedBody,
    pcc_index: Option<&native_pcc_verifier::PsiVerificationIndex>,
    observation: &NativePipelineObservation,
) -> Result<BodyObject, BodyEmissionError> {
    let BoundStreamedBody {
        stage,
        emission_session,
        emissions,
        projections,
        audit_originals,
        total_instructions,
    } = bound;
    let entry_planning::streaming::StreamedBoundBody {
        bound: bound_body,
        demands: _,
        audit_allocation,
        audit_machine,
    } = stage;

    observation.enter(NativePipelineStage::ResolvedLayout);
    let placement::PublishedBodyResolution {
        published,
        encoding_for_audit,
        baseline_for_audit,
        pcc_witness,
        ..
    } = observation
        .timings
        .measure_counted(
            StageMeta::new("Native 08", "StreamedBody", "BodyObjects"),
            || {
                emission_session.finalize_and_publish_streamed_body(
                    bound_body,
                    emissions,
                    observation.counter(NativePipelineStage::FragmentEmission),
                )
            },
            |result| match result {
                Ok(resolution) => BoundaryCounts::new(
                    total_instructions,
                    "machine_instructions",
                    resolution.published.sections().text_bytes.len() as u64,
                    "emitted_bytes",
                ),
                Err(_) => BoundaryCounts::input(total_instructions, "machine_instructions"),
            },
        )
        .map_err(map_streamed_emission_error)?;

    if let Some(pcc_index) = pcc_index {
        let function_code_len = published.publication().text().bytes.len();
        let function_text_bytes = &published.sections().text_bytes[..function_code_len];
        let _report = observation
            .timings
            .measure_counted(
                StageMeta::new("Native PCC", "MachineBytes+PSINWIT", "VerifiedNativeCode"),
                || {
                    native_pcc_verifier::verify_native_body_with_index(
                        pcc_index,
                        function_text_bytes,
                        &pcc_witness,
                    )
                },
                |result| match result {
                    Ok(report) => BoundaryCounts::new(
                        report.verified_instructions,
                        "instructions",
                        report.verified_functions,
                        "functions",
                    ),
                    Err(_) => BoundaryCounts::input(function_code_len as u64, "emitted_bytes"),
                },
            )
            .map_err(|error| {
                body_error(format!(
                    "independent native PCC verifier rejected emitted machine code: {error}"
                ))
            })?;
    }
    let retained = match (
        audit_originals,
        audit_allocation,
        audit_machine,
        encoding_for_audit,
        baseline_for_audit,
    ) {
        (Some(earlier), Some(allocation), Some(machine), Some(encoding), Some(baseline_layout)) => {
            Some(Arc::new(
                published_object_verification::RetainedPhysicalInputs {
                    target_operations: earlier.target_operations,
                    selection: earlier.selection,
                    allocation,
                    machine,
                    encoding: Arc::unwrap_or_clone(encoding),
                    baseline_layout,
                },
            ))
        }
        (None, None, None, None, None) => None,
        _ => {
            return Err(body_error(
                "layout and encoding disagree on independent replay custody",
            ));
        }
    };

    if let Some(originals) = retained.as_ref()
        && published
            .relaxed_layout_for_audit()
            .is_none_or(|layout| !originals.belongs_to(layout))
    {
        return Err(body_error(
            "retained physical inputs belong to another relaxed layout",
        ));
    }

    let projection = if retained.is_some() {
        native_artifact::emit_fragment_object(published).map_err(BodyEmissionError::Object)?
    } else {
        native_artifact::emit_streamed_fragment_object(published, projections)
            .map_err(BodyEmissionError::Object)?
    };

    Ok(BodyObject {
        projection,
        originals: retained,
        #[cfg(test)]
        pcc_witness,
    })
}

fn object_publication_error(
    error: published_object::RelocationFreeObjectContainerError,
) -> BodyEmissionError {
    BodyEmissionError::Object(vec![
        diagnostics::Diagnostic::error(format!(
            "native artifact fragment object placement failed: {error}"
        ))
        .with_refusal_kind(diagnostics::NativeRefusalKind::ObjectPublicationFailed),
    ])
}

pub(crate) enum BodyEmissionError {
    Installation(&'static str),
    Physical(OptimizedVerifiedPhysicalPipelineError),
    Object(Vec<diagnostics::Diagnostic>),
}

impl From<OptimizedVerifiedPhysicalPipelineError> for BodyEmissionError {
    fn from(error: OptimizedVerifiedPhysicalPipelineError) -> Self {
        Self::Physical(error)
    }
}

impl From<FunctionRelativeOptimizationRealizationError> for BodyEmissionError {
    fn from(error: FunctionRelativeOptimizationRealizationError) -> Self {
        Self::Physical(OptimizedVerifiedPhysicalPipelineError::FunctionRelativeRealization(error))
    }
}

#[cfg(test)]
mod refusal_kind_tests {
    use super::{architecture_target_label, unimplemented_optimization};
    use diagnostics::{NativeRefusalKind, RefusalKind};

    #[test]
    fn unimplemented_optimization_attaches_native_refusal_kind() {
        let diagnostics = unimplemented_optimization(
            optimization_core::Optimization::ALL[0],
            target::Architecture::X86_64,
        );
        assert_eq!(diagnostics.len(), 1);
        assert_eq!(
            diagnostics[0].refusal_kind,
            Some(RefusalKind::Native(
                NativeRefusalKind::UnimplementedOptimization
            ))
        );
        assert_eq!(
            architecture_target_label(target::Architecture::X86_64),
            "x86_64"
        );
        assert_eq!(
            architecture_target_label(target::Architecture::Aarch64),
            "arm64"
        );
        assert_eq!(
            architecture_target_label(target::Architecture::Alpha),
            "alpha"
        );
        assert_eq!(
            architecture_target_label(target::Architecture::Wasm32),
            "wasm32"
        );
        assert_eq!(
            architecture_target_label(target::Architecture::Wasm64),
            "wasm64"
        );
    }
}
