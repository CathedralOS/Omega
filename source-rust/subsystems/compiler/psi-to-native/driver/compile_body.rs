//! Run stages 04 through 15 for application entries and private callables.
//! Callers bind measured handlers between frame planning and instruction encoding.
//! Validators can request the original stage inputs for independent replay.

use crate::driver::observations::{NativePipelineObservation, NativePipelineStage};
use artifact_lowering::VerifiedNativeArtifactInput;
use artifacts::compile_timings::StageMeta;
use function_layout::FunctionRelativeOptimizationRealizationError;
use instruction_selection::OptimizedSelectionPipelineError;
use machine::OptimizedPostAllocationMachinePipelineError;
use optimization_core::{OptimizationWorkBudget, PostTerminalOptimizationSelections};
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
    observation.timings.measure(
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
    )
}

struct PhysicalPlanningOriginals {
    target_operations: RetainedTargetOperations,
    selected_optimization: Option<selected_rewrites::SelectedOptimizationReplay>,
    allocation: allocation::RetainedAllocation,
    machine: machine::RetainedPostAllocationMachine,
}

#[derive(Debug)]
pub(crate) enum OptimizedVerifiedPhysicalPipelineError {
    SelectedOptimization(SelectedInstructionOptimizationError),
    RegisterEnvironment(register_environment::TargetRegisterEnvironmentValidationError),
    Selection(OptimizedSelectionPipelineError),
    RegisterAllocation(allocation::RegisterAllocationError),
    PostAllocationMachine(OptimizedPostAllocationMachinePipelineError),
    Encoding(encoding_admission::OptimizedSelectedFormEncodingError),
    Layout(placement::LayoutError),
    FunctionRelativeRealization(FunctionRelativeOptimizationRealizationError),
}

impl std::fmt::Display for OptimizedVerifiedPhysicalPipelineError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str("common physical staging failed: ")?;
        match self {
            Self::SelectedOptimization(error) => {
                write!(formatter, "SelectedOptimization({error:?})")
            }
            Self::RegisterEnvironment(error) => write!(formatter, "RegisterEnvironment({error:?})"),
            Self::Selection(error) => write!(formatter, "Selection({error:?})"),
            Self::RegisterAllocation(error) => write!(formatter, "RegisterAllocation({error:?})"),
            Self::PostAllocationMachine(error) => {
                write!(formatter, "PostAllocationMachine({error:?})")
            }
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
            Self::PostAllocationMachine(error) => error.unimplemented_optimization(),
            Self::Layout(error) => error.unimplemented_optimization(),
            _ => None,
        }
    }
}

/// A selected native optimization that the target has no implementation of fails the build
/// with its name and the target, never by running without it.
pub(crate) fn unimplemented_optimization(
    optimization: optimization_core::Optimization,
    architecture: target::Architecture,
) -> Vec<diagnostics::Diagnostic> {
    let target = match architecture {
        target::Architecture::X86_64 => "x86_64",
        target::Architecture::Aarch64 => "arm64",
    };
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
    let selected = observation
        .timings
        .measure(
            StageMeta::new("Native 05", "TargetOperations", "SelectedInstructions"),
            || {
                instruction_selection::select_instructions(instruction_selection::SelectionInput {
                    body: plan,
                    entry_execution,
                    stack: requirements,
                })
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
    let optimized = observation
        .timings
        .measure(
            StageMeta::new("Native 06", "SelectedInstructions", "OptimizedInstructions"),
            || selected_rewrites::optimize_selected_instructions(selected),
        )
        .map_err(OptimizedVerifiedPhysicalPipelineError::SelectedOptimization)?;
    observation.enter(NativePipelineStage::RegisterAllocation);
    let selected_optimization = optimized.replay;
    let allocation = observation
        .timings
        .measure(
            StageMeta::new("Native 07", "OptimizedInstructions", "RegisterHomes"),
            || allocation::stage_register_allocation(optimized.program),
        )
        .map_err(OptimizedVerifiedPhysicalPipelineError::RegisterAllocation)?;
    observation.enter(NativePipelineStage::PostAllocationMachine);
    let machine = observation
        .timings
        .measure(
            StageMeta::new("Native 08", "RegisterHomes", "PostAllocationMachine"),
            || machine::stage_optimized_post_allocation_machine_plan(&allocation.program),
        )
        .map_err(OptimizedVerifiedPhysicalPipelineError::PostAllocationMachine)?;
    // Release liveness, live ranges, legality, and register homes before frame planning.
    let allocation_replay = allocation.replay;
    drop(allocation.program);
    let originals = match (target_operations, machine.replay, allocation_replay) {
        (Some(target_operations), Some(machine), Some(allocation)) => {
            Some(PhysicalPlanningOriginals {
                target_operations,
                selected_optimization,
                allocation,
                machine,
            })
        }
        (None, None, None) => None,
        _ => {
            return Err(BodyEmissionError::Object(vec![
                diagnostics::Diagnostic::error(
                    "target, allocation and machine lowering disagree on requested replay evidence",
                )
                .with_refusal_kind(diagnostics::NativeRefusalKind::PhysicalBodyPipelineFailed),
            ]));
        }
    };
    let stage = observation
        .timings
        .measure(
            StageMeta::new("Native 09", "PostAllocationMachine", "PreparedBody"),
            || entry_planning::plan(entry_planning::FunctionBodyPlanning(machine.program)),
        )
        .map_err(|error| match error {
            entry_planning::BodyPreparationError::Frame(error) => match error {
                frame_planning::PhysicalFrameError::CalleeSaveStorage(error) => {
                    FunctionRelativeOptimizationRealizationError::CalleeSaveStorage(error).into()
                }
                frame_planning::PhysicalFrameError::FrameLayout(error) => {
                    FunctionRelativeOptimizationRealizationError::FrameLayout(error).into()
                }
                frame_planning::PhysicalFrameError::FrameProtocol(error) => {
                    FunctionRelativeOptimizationRealizationError::FrameProtocol(error).into()
                }
            },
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

pub(crate) struct LaidOutBody {
    originals: Option<Box<published_object_verification::RetainedPhysicalInputs>>,
    placed: placed_body::FunctionPlacement<
        machine_code::layout::EncodedBodyPublication<entry_planning::BoundBodyPublication>,
    >,
}

pub(crate) fn encode_physical_body(
    prepared: BoundPhysicalBody,
    observation: &NativePipelineObservation,
) -> Result<EncodedBody, BodyEmissionError> {
    let BoundPhysicalBody { stage, originals } = prepared;
    observation.enter(NativePipelineStage::SelectedFormEncoding);
    let program = observation
        .timings
        .measure(
            StageMeta::new("Native 11", "BoundBody", "EncodedBody"),
            || native_encoding::encode(stage),
        )
        .map_err(|error| match error {
            native_encoding::FunctionBodyEncodingError::Encoding(error) => {
                OptimizedVerifiedPhysicalPipelineError::Encoding(error).into()
            }
            native_encoding::FunctionBodyEncodingError::BodyContracts(reason) => {
                BodyEmissionError::Object(vec![
                    diagnostics::Diagnostic::error(reason).with_refusal_kind(
                        diagnostics::NativeRefusalKind::PhysicalBodyPipelineFailed,
                    ),
                ])
            }
            native_encoding::FunctionBodyEncodingError::FrameProtocol(error) => {
                BodyEmissionError::from(
                    FunctionRelativeOptimizationRealizationError::FrameProtocol(error),
                )
            }
            native_encoding::FunctionBodyEncodingError::WindowsInternet(reason)
            | native_encoding::FunctionBodyEncodingError::FixedActivation(reason) => {
                BodyEmissionError::Object(vec![
                    diagnostics::Diagnostic::error(reason).with_refusal_kind(
                        diagnostics::NativeRefusalKind::PhysicalBodyPipelineFailed,
                    ),
                ])
            }
        })?;
    Ok(EncodedBody { program, originals })
}

pub(crate) fn layout_encoded_body(
    encoded: EncodedBody,
    observation: &NativePipelineObservation,
) -> Result<LaidOutBody, BodyEmissionError> {
    let EncodedBody { program, originals } = encoded;
    observation.enter(NativePipelineStage::ResolvedLayout);
    let originals = originals.map(|earlier| (earlier, program.current().clone()));
    let placement::LayoutResolution {
        layout: output,
        baseline_for_audit,
    } = observation
        .timings
        .measure(
            StageMeta::new("Native 12", "EncodedBody", "ResolvedLayout"),
            || placement::resolve(program),
        )
        .map_err(OptimizedVerifiedPhysicalPipelineError::Layout)?;
    let retained = match (originals, baseline_for_audit) {
        (Some((earlier, encoding)), Some(baseline_layout)) => Some(Box::new(
            published_object_verification::RetainedPhysicalInputs {
                target_operations: earlier.target_operations,
                allocation: earlier.allocation,
                machine: earlier.machine,
                encoding,
                baseline_layout,
                selected_optimization: earlier.selected_optimization,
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
    if retained
        .as_ref()
        .is_some_and(|originals| !originals.belongs_to(output.layout_for_audit()))
    {
        return Err(BodyEmissionError::Object(vec![
            diagnostics::Diagnostic::error(
                "retained physical inputs belong to another relaxed layout",
            )
            .with_refusal_kind(diagnostics::NativeRefusalKind::PhysicalBodyPipelineFailed),
        ]));
    }
    let placed = observation
        .timings
        .measure(
            StageMeta::new("Native 13", "ResolvedLayout", "PlacedFunctions"),
            || {
                function_layout::place_function_text(
                    output,
                    observation.counter(NativePipelineStage::FragmentEmission),
                )
            },
        )
        .map_err(|error| match error {
            function_layout::FunctionTextLayoutError::Realization(error) => {
                BodyEmissionError::from(error)
            }
            error => BodyEmissionError::Object(vec![
                diagnostics::Diagnostic::error(error.to_string())
                    .with_refusal_kind(diagnostics::NativeRefusalKind::PhysicalBodyPipelineFailed),
            ]),
        })?;
    Ok(LaidOutBody {
        originals: retained,
        placed,
    })
}

pub(crate) struct BodyObject {
    pub projection: native_artifact::FragmentObjectProjection,
    pub originals: Option<Box<published_object_verification::RetainedPhysicalInputs>>,
}

pub(crate) fn construct_body_object(body: LaidOutBody) -> Result<BodyObject, BodyEmissionError> {
    let issued = object_file::publish(body.placed).map_err(object_publication_error)?;
    let projection =
        native_artifact::emit_fragment_object(issued).map_err(BodyEmissionError::Object)?;
    Ok(BodyObject {
        projection,
        originals: body.originals,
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
    use super::unimplemented_optimization;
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
    }
}
