//! Run stages 04 through 15 for application entries and private callables.
//! Callers bind measured handlers between frame planning and instruction encoding.
//! Validators can request the original stage inputs for independent replay.

use crate::driver::observations::{NativePipelineObservation, NativePipelineStage};
use artifact_lowering::VerifiedNativeArtifactInput;
use artifacts::compile_timings::StageMeta;
use entry_planning::installation_binding;
use function_layout::FunctionRelativeOptimizationRealizationError;
use instruction_selection::OptimizedSelectionPipelineError;
use machine::OptimizedPostAllocationMachinePipelineError;
use optimization_core::{OptimizationWorkBudget, PostTerminalOptimizationSelections};
use selected_rewrites::SelectedInstructionOptimizationError;
use target_lowering::{NativeBodyPlan, OptimizedTargetLoweringRequest};

#[derive(Debug)]
pub enum NativeBodyPlanningError {
    AbstractInput(target_lowering::AbstractInputError),
    Target(target_lowering::LoweringError),
}

/// Stage 02's abstract program goes straight to target lowering: the receiving
/// native lowerer runs no Psi passes (`wiki/spec/terminal-psi/product.md#optimization-ordering`).
pub fn plan_native_body(
    input: VerifiedNativeArtifactInput,
    target: OptimizedTargetLoweringRequest<'_>,
    selections: &PostTerminalOptimizationSelections,
    budget: OptimizationWorkBudget,
    observation: &NativePipelineObservation,
    retain_original: bool,
) -> Result<NativeBodyPlan, NativeBodyPlanningError> {
    observation.enter(NativePipelineStage::AbstractToTarget);
    let body = observation
        .timings
        .measure(
            StageMeta::new(
                "Native 04 abstract admission",
                "AbstractOperations",
                "AdmittedBody",
            ),
            || {
                target_lowering::admit_abstract_body(
                    input.into_optimization_input(),
                    selections.selections(),
                    budget,
                )
            },
        )
        .map_err(NativeBodyPlanningError::AbstractInput)?;
    observation
        .timings
        .measure(
            StageMeta::new(
                "Native 04 target lowering",
                "AdmittedBody",
                "TargetOperations",
            ),
            || target_lowering::lower_native_body(body, target, retain_original),
        )
        .map_err(NativeBodyPlanningError::Target)
}

struct PhysicalPlanningOriginals {
    selected_optimization: Option<selected_rewrites::SelectedOptimizationReplay>,
    allocation: allocation::RetainedAllocation,
    machine: machine::StagedOptimizedPostAllocationMachinePlan,
}

#[derive(Debug)]
pub(crate) enum OptimizedVerifiedPhysicalPipelineError {
    SelectedOptimization(SelectedInstructionOptimizationError),
    RegisterEnvironment(register_environment::TargetRegisterEnvironmentValidationError),
    Selection(OptimizedSelectionPipelineError),
    RegisterAllocation(allocation::RegisterAllocationError),
    PostAllocationMachine(OptimizedPostAllocationMachinePipelineError),
    Encoding(native_encoding::OptimizedSelectedFormEncodingError),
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
    vec![diagnostics::Diagnostic::error(format!(
        "not supported yet: native optimization `{}` is not implemented for {target} targets; \
         remove it from the build's optimizations; no output was installed",
        optimization.build_case_name(),
    ))]
}

pub(crate) type PreparedPhysicalBody = PhysicalBody<entry_planning::imports::PreparedFunctionBody>;
pub(crate) type BoundPhysicalBody = PhysicalBody<installation_binding::BoundFunctionBody>;

pub(crate) struct PhysicalBody<Stage> {
    pub stage: Stage,
    originals: Option<PhysicalPlanningOriginals>,
}

impl PreparedPhysicalBody {
    pub(crate) fn bind(
        self,
        handlers: &installation_binding::RetainedHandlerMeasurements,
        root: Option<installation_conditions::InstalledPhysicalStackRoot>,
    ) -> Result<BoundPhysicalBody, Vec<diagnostics::Diagnostic>> {
        let stage = installation_binding::bind_function_body(self.stage, handlers, root)
            .map_err(|reason| vec![diagnostics::Diagnostic::error(reason)])?;
        Ok(PhysicalBody {
            stage,
            originals: self.originals,
        })
    }
}

pub(crate) fn prepare_physical_body(
    target: NativeBodyPlan,
    entry_execution: Option<provider_admission::AdmittedInstalledEntryExecution>,
    requirements: Vec<installation_conditions::InstalledInterruptStackRequirement>,
    observation: &NativePipelineObservation,
) -> Result<PreparedPhysicalBody, BodyEmissionError> {
    let body_error =
        |reason| BodyEmissionError::Object(vec![diagnostics::Diagnostic::error(reason)]);
    observation.enter(NativePipelineStage::InstructionSelection);
    let selected = observation
        .timings
        .measure(
            StageMeta::new("Native 05", "TargetOperations", "SelectedInstructions"),
            || {
                instruction_selection::select_instructions(instruction_selection::SelectionInput {
                    body: target,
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
    let (frame, original_machine) = observation
        .timings
        .measure(
            StageMeta::new("Native 09 frame", "PostAllocationMachine", "FramedMachine"),
            || frame_planning::plan_function_frame(machine),
        )
        .map_err(|error| match error {
            frame_planning::PhysicalFrameError::CalleeSaveStorage(error) => {
                FunctionRelativeOptimizationRealizationError::CalleeSaveStorage(error)
            }
            frame_planning::PhysicalFrameError::FrameLayout(error) => {
                FunctionRelativeOptimizationRealizationError::FrameLayout(error)
            }
            frame_planning::PhysicalFrameError::FrameProtocol(error) => {
                FunctionRelativeOptimizationRealizationError::FrameProtocol(error)
            }
        })?;
    let originals = match (original_machine, allocation.replay) {
        (Some(machine), Some(allocation)) => Some(PhysicalPlanningOriginals {
            selected_optimization,
            allocation,
            machine,
        }),
        (None, None) => None,
        _ => {
            return Err(BodyEmissionError::Object(vec![
                diagnostics::Diagnostic::error(
                    "allocation and machine lowering disagree on requested replay evidence",
                ),
            ]));
        }
    };
    let stage = observation
        .timings
        .measure(
            StageMeta::new("Native 09 entry", "FramedMachine", "PreparedBody"),
            || entry_planning::imports::plan_function_body(frame),
        )
        .map_err(body_error)?;
    Ok(PreparedPhysicalBody { stage, originals })
}

pub(crate) struct EncodedBody {
    fixed_activations: Vec<placement::IssuedFixedActivationCall>,
    program: native_encoding::StagedOptimizedSelectedFormEncoding<
        machine_code::layout::EncodedBodyPublication<installation_binding::BoundBodyPublication>,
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
    fixed_activations: Vec<placement::IssuedFixedActivationCall>,
    originals: Option<Box<published_object_verification::RetainedPhysicalInputs>>,
    placed: function_layout::FunctionPlacement<
        machine_code::layout::EncodedBodyPublication<installation_binding::BoundBodyPublication>,
    >,
}

pub(crate) fn encode_physical_body(
    prepared: BoundPhysicalBody,
    observation: &NativePipelineObservation,
) -> Result<EncodedBody, BodyEmissionError> {
    let BoundPhysicalBody { stage, originals } = prepared;
    observation.enter(NativePipelineStage::SelectedFormEncoding);
    let mut fixed_activations: Vec<placement::IssuedFixedActivationCall> = Vec::new();
    let frame = &stage.program().frame;
    for call in frame
        .instructions
        .functions
        .iter()
        .flat_map(|function| &function.normalized_foreign_calls)
    {
        let binding = &call.call.binding;
        if binding.fixed_activation().is_some()
            && !fixed_activations
                .iter()
                .any(|issued| issued.binding() == binding)
        {
            let failure =
                |reason| BodyEmissionError::Object(vec![diagnostics::Diagnostic::error(reason)]);
            let plan = entry_planning::fixed_activation::plan_call(
                frame,
                stage.installations().for_entry_planning(),
                binding,
            )
            .map_err(failure)?;
            fixed_activations.push(
                native_encoding::fixed_activation::encode_call(&plan).map_err(|_| {
                    failure("could not encode the checked fixed activation routine")
                })?,
            );
        }
    }
    let program = observation
        .timings
        .measure(
            StageMeta::new("Native 11", "BoundBody", "EncodedBody"),
            || native_encoding::encode_bound_function_body(stage),
        )
        .map_err(|error| match error {
            native_encoding::FunctionBodyEncodingError::Encoding(error) => {
                OptimizedVerifiedPhysicalPipelineError::Encoding(error).into()
            }
            native_encoding::FunctionBodyEncodingError::BodyContracts(reason) => {
                BodyEmissionError::Object(vec![diagnostics::Diagnostic::error(reason)])
            }
            native_encoding::FunctionBodyEncodingError::FrameProtocol(error) => {
                BodyEmissionError::from(
                    FunctionRelativeOptimizationRealizationError::FrameProtocol(error),
                )
            }
            native_encoding::FunctionBodyEncodingError::WindowsInternet(reason) => {
                BodyEmissionError::Object(vec![diagnostics::Diagnostic::error(reason)])
            }
        })?;
    Ok(EncodedBody {
        program,
        originals,
        fixed_activations,
    })
}

pub(crate) fn layout_encoded_body(
    encoded: EncodedBody,
    observation: &NativePipelineObservation,
) -> Result<LaidOutBody, BodyEmissionError> {
    let EncodedBody {
        program,
        originals,
        fixed_activations,
    } = encoded;
    observation.enter(NativePipelineStage::ResolvedLayout);
    let originals = originals.map(|earlier| (earlier, program.current().clone()));
    let placement::LayoutResolution {
        layout: output,
        baseline_for_audit,
    } = observation
        .timings
        .measure(
            StageMeta::new("Native 12", "EncodedBody", "ResolvedLayout"),
            || placement::resolve_program(program),
        )
        .map_err(OptimizedVerifiedPhysicalPipelineError::Layout)?;
    let retained = match (originals, baseline_for_audit) {
        (Some((earlier, encoding)), Some(baseline_layout)) => Some(Box::new(
            published_object_verification::RetainedPhysicalInputs {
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
                ),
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
            ),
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
            error => {
                BodyEmissionError::Object(vec![diagnostics::Diagnostic::error(error.to_string())])
            }
        })?;
    Ok(LaidOutBody {
        fixed_activations,
        originals: retained,
        placed,
    })
}

pub(crate) struct BodyObject {
    pub projection: native_artifact::FragmentObjectProjection,
    pub originals: Option<Box<published_object_verification::RetainedPhysicalInputs>>,
}

pub(crate) fn construct_body_object(body: LaidOutBody) -> Result<BodyObject, BodyEmissionError> {
    let issued =
        object_file::publish_function_object_with_activations(body.placed, body.fixed_activations)
            .map_err(object_publication_error)?;
    let projection =
        native_artifact::emit_fragment_object(issued).map_err(BodyEmissionError::Object)?;
    Ok(BodyObject {
        projection,
        originals: body.originals,
    })
}

fn object_publication_error(
    error: object_file::RelocationFreeObjectContainerError,
) -> BodyEmissionError {
    BodyEmissionError::Object(vec![diagnostics::Diagnostic::error(format!(
        "native artifact fragment object placement failed: {error}"
    ))])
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
