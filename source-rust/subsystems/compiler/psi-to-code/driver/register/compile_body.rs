//! Run stages 04 through 15 for application entries and private callables.
//! Callers bind measured handlers between frame planning and instruction encoding.
//! Validators can request the original stage inputs for verification.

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

/// Stage 02's abstract program goes straight to target lowering: the receiving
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
        .then(|| input.optimization_input().plan().operation_count());
    observation.timings.measure_counted(
        StageMeta::new("Native 04", "AbstractOperations", "TargetOperations"),
        || {
            target_lowering::lower_abstract_body(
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

struct PhysicalPlanningOriginals {
    target_operations: RetainedTargetOperations,
    selection: Box<selected_rewrites::RetainedSelection>,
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
            _ => None,
        }
    }
}

fn architecture_target_label(architecture: target::Architecture) -> &'static str {
    match architecture {
        target::Architecture::X86_64 => "x86_64",
        target::Architecture::Aarch64 => "arm64",
        target::Architecture::Alpha => "alpha",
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
    originals: Option<PhysicalPlanningOriginals>,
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

pub(crate) fn prepare_physical_body(
    target: TargetLoweringOutput,
    entry_execution: Option<provider_admission::AdmittedInstalledEntryExecution>,
    requirements: Vec<installation_conditions::InstalledInterruptStackRequirement>,
    observation: &NativePipelineObservation,
) -> Result<PreparedPhysicalBody, BodyEmissionError> {
    let TargetLoweringOutput {
        plan,
        replay: target_operations,
    } = target;
    let body_error = |reason| {
        BodyEmissionError::Object(vec![
            diagnostics::Diagnostic::error(reason)
                .with_refusal_kind(diagnostics::NativeRefusalKind::PhysicalBodyPipelineFailed),
        ])
    };
    if plan.semantic_facts().retains_stage_inputs() != target_operations.is_some()
        || target_operations
            .as_ref()
            .is_some_and(|original| !original.belongs_to(plan.semantic_facts()))
    {
        return Err(body_error(
            "target replay belongs to another publication or disagrees with stage retention",
        ));
    }
    observation.enter(NativePipelineStage::InstructionSelection);
    let target_ops = observation
        .timings
        .is_enabled()
        .then(|| plan.execution_plan().target_operation_count());
    let selected = observation
        .timings
        .measure_counted(
            StageMeta::new("Native 05", "TargetOperations", "SelectedInstructions"),
            || {
                instruction_selection::select_instructions(instruction_selection::SelectionInput {
                    body: plan,
                    entry_execution,
                    stack: requirements,
                })
            },
            |result| {
                let input = target_ops.unwrap_or(0);
                match result {
                    Ok(selected) => BoundaryCounts::new(
                        input,
                        "target_ops",
                        selected.instruction_count(),
                        "machine_instructions",
                    ),
                    Err(_) => BoundaryCounts::input(input, "target_ops"),
                }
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
            other => OptimizedVerifiedPhysicalPipelineError::Selection(other).into(),
        })?;
    observation.enter(NativePipelineStage::SelectedOptimization);
    let selected_instructions = observation
        .timings
        .is_enabled()
        .then(|| selected.instruction_count());
    let optimized = observation
        .timings
        .measure_counted(
            StageMeta::new("Native 06", "SelectedInstructions", "OptimizedInstructions"),
            || selected_rewrites::optimize_selected_instructions(selected),
            |result| {
                let input = selected_instructions.unwrap_or(0);
                match result {
                    Ok(optimized) => BoundaryCounts::new(
                        input,
                        "machine_instructions",
                        optimized.program.instruction_count(),
                        "machine_instructions",
                    ),
                    Err(_) => BoundaryCounts::input(input, "machine_instructions"),
                }
            },
        )
        .map_err(OptimizedVerifiedPhysicalPipelineError::SelectedOptimization)?;
    observation.enter(NativePipelineStage::RegisterAllocation);
    let optimized_instructions = observation
        .timings
        .is_enabled()
        .then(|| optimized.program.instruction_count());
    let allocation = observation
        .timings
        .measure_counted(
            StageMeta::new("Native 07", "OptimizedInstructions", "FramedBody"),
            || allocation::stage_register_allocation(optimized.program),
            |result| {
                let input = optimized_instructions.unwrap_or(0);
                match result {
                    Ok(allocation) => BoundaryCounts::new(
                        input,
                        "machine_instructions",
                        allocation.program.instruction_count(),
                        "machine_instructions",
                    ),
                    Err(_) => BoundaryCounts::input(input, "machine_instructions"),
                }
            },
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
                allocation::PhysicalFrameError::FrameProtocol(error) => BodyEmissionError::from(
                    FunctionRelativeOptimizationRealizationError::FrameProtocol(error),
                ),
            },
            other => OptimizedVerifiedPhysicalPipelineError::RegisterAllocation(other).into(),
        })?;
    let originals = match (
        target_operations,
        optimized.replay,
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
    originals: Option<PhysicalPlanningOriginals>,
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
            StageMeta::new("Native 11", "BoundBody", "EncodedBody"),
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
    pub originals: Option<Box<published_object_verification::RetainedPhysicalInputs>>,
}

pub(crate) fn publish_encoded_body(
    encoded: EncodedBody,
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
        #[cfg(feature = "graph-probes")]
        occupied_bytes,
        ..
    } = observation
        .timings
        .measure_counted(
            StageMeta::new("Native 12", "EncodedBody", "BodyObjects"),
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
            error => BodyEmissionError::Object(vec![
                diagnostics::Diagnostic::error(error.to_string())
                    .with_refusal_kind(diagnostics::NativeRefusalKind::PhysicalBodyPipelineFailed),
            ]),
        })?;
    #[cfg(feature = "graph-probes")]
    if let Some(total) = &observation.timings.occupied {
        total.fetch_add(occupied_bytes, std::sync::atomic::Ordering::Relaxed);
    }
    let retained = match (originals, baseline_for_audit) {
        (Some((earlier, encoding)), Some(baseline_layout)) => Some(Box::new(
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
