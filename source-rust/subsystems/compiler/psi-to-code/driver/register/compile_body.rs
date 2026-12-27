//! Run stages 03 through 15 for application entries and private callables.
//! Callers bind measured handlers between frame planning and instruction encoding.
//! Validators can request the original stage inputs for verification.
// Support module for `driver::register`: drives per-body lowering, selection,
// optimization, allocation, encoding, and fragment publication while keeping
// optional audit originals synchronized across every stage boundary.

use crate::driver::observations::{NativePipelineObservation, NativePipelineStage};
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

// All four stage snapshots are retained together or all omitted; a mismatch
// indicates a broken retention contract across stages 04-07.
struct PhysicalPlanningOriginals {
    target_operations: RetainedTargetOperations,
    selection: std::sync::Arc<selected_rewrites::RetainedSelection>,
    allocation: allocation::RetainedAllocation,
    machine: allocation::RetainedPostAllocationMachine,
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

pub(crate) type PreparedPhysicalBody = PhysicalBody<entry_planning::PreparedFunctionBody>;
pub(crate) type BoundPhysicalBody = PhysicalBody<entry_planning::BoundFunctionBody>;

pub(crate) struct PhysicalBody<Stage> {
    pub stage: Stage,
    originals: Option<PhysicalPlanningOriginals>, // `Some` iff `retain_original` was set during stage 04.
}

impl PreparedPhysicalBody {
    pub(crate) fn bind(
        self,
        handlers: &entry_planning::RetainedHandlerMeasurements,
        root: Option<installation_conditions::InstalledPhysicalStackRoot>,
    ) -> Result<BoundPhysicalBody, Vec<diagnostics::Diagnostic>> {
        let stage = entry_planning::plan(entry_planning::FunctionBodyBinding {
            body: self.stage,
            handlers,
            root,
        })
        .map_err(|reason| {
            vec![
                diagnostics::Diagnostic::error(reason)
                    .with_refusal_kind(diagnostics::NativeRefusalKind::PhysicalBodyPipelineFailed),
            ]
        })?;
        Ok(PhysicalBody {
            stage,
            originals: self.originals,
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
    plan: std::sync::Arc<legalized_operations::PreparedExecutionPlan>,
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
    let outcomes = match std::sync::Arc::try_unwrap(plan) {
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

/// The register pipeline owns target custody and all three stage transitions.
/// Each ISA supplies its selected forms, rewrites and physical binding.
pub(super) fn prepare_register_body<S, O, F, E>(
    target: TargetLoweringOutput,
    observation: &NativePipelineObservation,
    invalid: impl FnOnce(&'static str) -> E,
    select: impl FnOnce(native_body_plan::NativeBodyPlan) -> Result<(S, u64), E>,
    optimize: impl FnOnce(S) -> Result<(O, u64), E>,
    allocate: impl FnOnce(O) -> Result<(F, u64), E>,
) -> Result<(F, Option<RetainedTargetOperations>), E> {
    let (plan, target_operations) = checked_target(target).map_err(invalid)?;

    fn counts<T, E>(
        input: u64,
        unit: &'static str,
        result: &Result<(T, u64), E>,
    ) -> BoundaryCounts {
        match result {
            Ok((_, count)) => BoundaryCounts::new(input, unit, *count, "machine_instructions"),
            Err(_) => BoundaryCounts::input(input, unit),
        }
    }
    observation.enter(NativePipelineStage::InstructionSelection);
    let operations = instruction_count(observation, || {
        plan.execution_plan().target_operation_count()
    });
    let (selected, selected_count) = observation.timings.measure_counted(
        StageMeta::new("Native 04", "TargetOperations", "SelectedInstructions"),
        || select(plan),
        |result| counts(operations, "target_ops", result),
    )?;
    observation.enter(NativePipelineStage::SelectedOptimization);
    let (optimized, optimized_count) = observation.timings.measure_counted(
        StageMeta::new("Native 05", "SelectedInstructions", "OptimizedInstructions"),
        || optimize(selected),
        |result| counts(selected_count, "machine_instructions", result),
    )?;
    observation.enter(NativePipelineStage::RegisterAllocation);
    let (allocated, _) = observation.timings.measure_counted(
        StageMeta::new("Native 06", "OptimizedInstructions", "FramedBody"),
        || allocate(optimized),
        |result| counts(optimized_count, "machine_instructions", result),
    )?;
    Ok((allocated, target_operations))
}

fn instruction_count(observation: &NativePipelineObservation, count: impl FnOnce() -> u64) -> u64 {
    if observation.timings.is_enabled() {
        count()
    } else {
        0
    }
}

pub(crate) fn prepare_physical_body(
    target: TargetLoweringOutput,
    entry_execution: Option<provider_admission::AdmittedInstalledEntryExecution>,
    requirements: Vec<installation_conditions::InstalledInterruptStackRequirement>,
    observation: &NativePipelineObservation,
) -> Result<PreparedPhysicalBody, BodyEmissionError> {
    let body_error = |reason| {
        BodyEmissionError::Object(vec![
            diagnostics::Diagnostic::error(reason)
                .with_refusal_kind(diagnostics::NativeRefusalKind::PhysicalBodyPipelineFailed),
        ])
    };

    let ((allocation, selection_replay), target_operations) = prepare_register_body(
        target,
        observation,
        body_error,
        |plan| {
            let selected = instruction_selection::select_instructions_in::<super::RegisterWorkers>(
                instruction_selection::SelectionInput {
                    body: plan,
                    entry_execution,
                    stack: requirements,
                },
            )
            .map_err(|error| match error {
                OptimizedSelectionPipelineError::RegisterEnvironment(reason) => {
                    OptimizedVerifiedPhysicalPipelineError::RegisterEnvironment(reason).into()
                }
                OptimizedSelectionPipelineError::BodyBindings(reason) => body_error(reason),
                OptimizedSelectionPipelineError::Installation(reason) => {
                    BodyEmissionError::Installation(reason)
                }
                other @ OptimizedSelectionPipelineError::Binding(_)
                | other @ OptimizedSelectionPipelineError::Selection(_) => {
                    OptimizedVerifiedPhysicalPipelineError::Selection(other).into()
                }
            })?;

            let count = instruction_count(observation, || selected.instruction_count());
            Ok((selected, count))
        },
        |selected| {
            let optimized = selected_rewrites::optimize_selected_instructions_in::<
                super::RegisterWorkers,
            >(selected, &[])
            .map_err(OptimizedVerifiedPhysicalPipelineError::SelectedOptimization)?;
            let count = instruction_count(observation, || optimized.program.instruction_count());
            Ok((optimized, count))
        },
        |optimized| {
            let allocation = allocation::stage_register_allocation_in::<super::RegisterWorkers>(
                optimized.program,
            )
            .map_err(|error| match error {
                allocation::RegisterAllocationError::Frame(frame_error) => match frame_error {
                    allocation::PhysicalFrameError::CalleeSaveStorage(error) => {
                        BodyEmissionError::from(
                            FunctionRelativeOptimizationRealizationError::CalleeSaveStorage(error),
                        )
                    }
                    allocation::PhysicalFrameError::FrameLayout(error) => BodyEmissionError::from(
                        FunctionRelativeOptimizationRealizationError::FrameLayout(error),
                    ),
                    allocation::PhysicalFrameError::FrameProtocol(error) => {
                        BodyEmissionError::from(
                            FunctionRelativeOptimizationRealizationError::FrameProtocol(error),
                        )
                    }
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
            })?;

            let count = instruction_count(observation, || allocation.program.instruction_count());
            if std::env::var_os("OMEGA_LOOP_OPT_TIER3_TRIAL").is_some_and(|value| value == "1") {
                let policy = super::tier3_trial::Tier3TrialPolicy::default();
                let body_instructions = allocation.program.instruction_count();
                if super::tier3_trial::should_run_tier3_trial(0, body_instructions, policy) {
                    let metrics =
                        super::tier3_trial::measure_framed_allocation_metrics(&allocation.program);
                    let verdict =
                        super::tier3_trial::compare_allocation_metrics(metrics, metrics, policy);
                    eprintln!(
                        "OMEGA_LOOP_OPT_TIER3_TRIAL instructions={} spills={} copies={} verdict={verdict:?}",
                        metrics.total_instructions,
                        metrics.total_spills(),
                        metrics.register_copies,
                    );
                }
            }
            Ok(((allocation, optimized.replay), count))
        },
    )?;
    let originals = match (
        target_operations,
        selection_replay,
        allocation.machine_replay,
        allocation.replay,
    ) {
        (Some(target_operations), Some(selection), Some(machine), Some(allocation)) => {
            Some(PhysicalPlanningOriginals {
                target_operations,
                selection,
                allocation,
                machine,
            })
        }
        (None, None, None, None) => None,
        _ => {
            return Err(BodyEmissionError::Object(vec![
                diagnostics::Diagnostic::error(
                    "target, selection, allocation and machine lowering disagree on requested replay evidence",
                )
                .with_refusal_kind(diagnostics::NativeRefusalKind::PhysicalBodyPipelineFailed),
            ]));
        }
    };
    let stage = entry_planning::plan(entry_planning::FunctionBodyPlanning(allocation.program))
        .map_err(|error| match error {
            entry_planning::BodyPreparationError::Imports(reason) => body_error(reason),
        })?;
    Ok(PreparedPhysicalBody { stage, originals })
}

pub(crate) struct EncodedBody {
    program: encoded_body::EncodedFunctionBody<
        machine_code::layout::EncodedBodyPublication<entry_planning::BoundBodyPublication>,
    >,
    originals: Option<PhysicalPlanningOriginals>, // Paired with `program.current()` and `baseline_for_audit` during publication.
}

#[cfg(test)]
impl EncodedBody {
    pub(crate) fn original_encoding_weak(
        &self,
    ) -> std::sync::Weak<machine_code::SelectedFormEncoding> {
        std::sync::Arc::downgrade(&self.program.current().encoding)
    }
}

pub(crate) fn encode_physical_body(
    prepared: BoundPhysicalBody,
    observation: &NativePipelineObservation,
) -> Result<EncodedBody, BodyEmissionError> {
    let BoundPhysicalBody { stage, originals } = prepared;
    observation.enter(NativePipelineStage::SelectedFormEncoding);
    let bound_instructions = observation
        .timings
        .is_enabled()
        .then(|| stage.program().frame.instructions.instruction_count());
    let program = observation
        .timings
        .measure_counted(
            StageMeta::new("Native 07", "BoundBody", "EncodedBody"),
            || placement::encoding::encode(stage),
            |result| {
                let input = bound_instructions.unwrap_or(0);
                match result {
                    Ok(encoded) => BoundaryCounts::new(
                        input,
                        "machine_instructions",
                        encoded.current().encoding.rows().len() as u64,
                        "machine_instructions",
                    ),
                    Err(_) => BoundaryCounts::input(input, "machine_instructions"),
                }
            },
        )
        .map_err(|error| match error {
            placement::encoding::FunctionBodyEncodingError::Encoding(error) => {
                OptimizedVerifiedPhysicalPipelineError::Encoding(error).into()
            }
            placement::encoding::FunctionBodyEncodingError::BodyContracts(reason) => {
                BodyEmissionError::Object(vec![
                    diagnostics::Diagnostic::error(reason).with_refusal_kind(
                        diagnostics::NativeRefusalKind::PhysicalBodyPipelineFailed,
                    ),
                ])
            }
            placement::encoding::FunctionBodyEncodingError::FrameProtocol(error) => {
                BodyEmissionError::from(
                    FunctionRelativeOptimizationRealizationError::FrameProtocol(error),
                )
            }
            placement::encoding::FunctionBodyEncodingError::WindowsInternet(reason)
            | placement::encoding::FunctionBodyEncodingError::FixedActivation(reason) => {
                BodyEmissionError::Object(vec![
                    diagnostics::Diagnostic::error(reason).with_refusal_kind(
                        diagnostics::NativeRefusalKind::PhysicalBodyPipelineFailed,
                    ),
                ])
            }
        })?;
    Ok(EncodedBody { program, originals })
}

pub(crate) struct BodyObject {
    pub projection: native_artifact::FragmentObjectProjection,
    pub originals: Option<std::sync::Arc<published_object_verification::RetainedPhysicalInputs>>,
    #[cfg(test)]
    pub pcc_witness: std::sync::Arc<[u8]>,
}

pub(crate) fn publish_encoded_body_with_index(
    encoded: EncodedBody,
    pcc_index: &native_pcc_verifier::PsiVerificationIndex,
    observation: &NativePipelineObservation,
) -> Result<BodyObject, BodyEmissionError> {
    publish_encoded_body_inner(encoded, Some(pcc_index), observation)
}

#[cfg(test)]
pub(crate) fn publish_encoded_body_for_unit_fixture(
    encoded: EncodedBody,
    observation: &NativePipelineObservation,
) -> Result<BodyObject, BodyEmissionError> {
    publish_encoded_body_inner(encoded, None, observation)
}

fn publish_encoded_body_inner(
    encoded: EncodedBody,
    pcc_index: Option<&native_pcc_verifier::PsiVerificationIndex>,
    observation: &NativePipelineObservation,
) -> Result<BodyObject, BodyEmissionError> {
    let EncodedBody { program, originals } = encoded;
    observation.enter(NativePipelineStage::ResolvedLayout);
    let originals = originals.map(|earlier| (earlier, program.current().clone()));
    let encoded_instructions = observation
        .timings
        .is_enabled()
        .then(|| program.current().encoding.rows().len() as u64);
    let placement::PublishedBodyResolution {
        published,
        baseline_for_audit,
        pcc_witness,
        #[cfg(feature = "graph-probes")]
        occupied_bytes,
    } = observation
        .timings
        .measure_counted(
            StageMeta::new("Native 08", "EncodedBody", "BodyObjects"),
            || {
                placement::publish_function_body(
                    program,
                    observation.counter(NativePipelineStage::FragmentEmission),
                )
            },
            |result| {
                let input = encoded_instructions.unwrap_or(0);
                match result {
                    Ok(resolution) => BoundaryCounts::new(
                        input,
                        "machine_instructions",
                        resolution.published.sections().text_bytes.len() as u64,
                        "emitted_bytes",
                    ),
                    Err(_) => BoundaryCounts::input(input, "machine_instructions"),
                }
            },
        )
        .map_err(|error| match error {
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
                BodyEmissionError::Object(vec![
                    diagnostics::Diagnostic::error(error.to_string()).with_refusal_kind(
                        diagnostics::NativeRefusalKind::PhysicalBodyPipelineFailed,
                    ),
                ])
            }
        })?;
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
                BodyEmissionError::Object(vec![
                    diagnostics::Diagnostic::error(format!(
                        "independent native PCC verifier rejected emitted machine code: {error}"
                    ))
                    .with_refusal_kind(diagnostics::NativeRefusalKind::PhysicalBodyPipelineFailed),
                ])
            })?;
    }
    #[cfg(feature = "graph-probes")]
    if let Some(total) = &observation.timings.occupied {
        total.fetch_add(occupied_bytes, std::sync::atomic::Ordering::Relaxed);
    }
    let retained = match (originals, baseline_for_audit) {
        (Some((earlier, encoding)), Some(baseline_layout)) => Some(std::sync::Arc::new(
            published_object_verification::RetainedPhysicalInputs {
                target_operations: earlier.target_operations,
                selection: earlier.selection,
                allocation: earlier.allocation,
                machine: earlier.machine,
                encoding,
                baseline_layout,
            },
        )),
        (None, None) => None,
        _ => {
            return Err(BodyEmissionError::Object(vec![
                diagnostics::Diagnostic::error(
                    "layout and encoding disagree on independent replay custody",
                )
                .with_refusal_kind(diagnostics::NativeRefusalKind::PhysicalBodyPipelineFailed),
            ]));
        }
    };
    if let Some(originals) = retained.as_ref()
        && published
            .relaxed_layout_for_audit()
            .is_none_or(|layout| !originals.belongs_to(layout))
    {
        return Err(BodyEmissionError::Object(vec![
            diagnostics::Diagnostic::error(
                "retained physical inputs belong to another relaxed layout",
            )
            .with_refusal_kind(diagnostics::NativeRefusalKind::PhysicalBodyPipelineFailed),
        ]));
    }
    let projection =
        native_artifact::emit_fragment_object(published).map_err(BodyEmissionError::Object)?;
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
