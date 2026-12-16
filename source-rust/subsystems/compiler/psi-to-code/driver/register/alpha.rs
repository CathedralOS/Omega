//! Alpha uses the register pipeline and emits a raw tape after physical binding.
use super::compile_body::prepare_register_body;
use crate::driver::image::plan_callables::{NativeProgramPlanningRequest, plan_program};
use crate::driver::observations::{NativePipelineObservation, NativePipelineStage};
use crate::driver::{AdmittedRealization, Produced};
use crate::isa_alpha::{self, Instruction, SelectedFunction, Tape};
use allocation::ScalarHome;
use calling_conventions::{ALPHA_CALLEE_SAVED_REGISTERS, MachineRegister};
use diagnostics::Diagnostic;
use native_artifact::{
    AlphaTape, FinishedNativeImage, NativeImageProviders, TerminalRuntimeProvisions,
};
use published_object_verification::RetainedStageInputs;
use std::sync::Arc;
use terminal_codec::CanonicalTerminalArtifact;

pub(super) fn produce<'contract>(
    artifact: &Arc<CanonicalTerminalArtifact>,
    realization: AdmittedRealization<'contract>,
    planning: &NativeProgramPlanningRequest<'_, 'contract>,
    observation: &NativePipelineObservation,
) -> Result<Produced, Vec<Diagnostic>> {
    let planned = plan_program(realization.admitted, planning, observation)?;
    let (root, placements, callbacks) = planned.bodies.into_parts();
    if placements != 0 || !callbacks.is_empty() {
        return Err(vec![Diagnostic::error(
            "Alpha cannot call native provider bodies",
        )]);
    }
    let bytes = lower(root, observation).map_err(|reason| vec![Diagnostic::error(reason)])?;
    let providers = NativeImageProviders::from_admission(
        planned.providers,
        planning.admission.providers.selected_provider_plans,
    )?;
    let tape = AlphaTape::from_emitted(Arc::clone(artifact), bytes, providers)
        .map_err(|reason| vec![Diagnostic::error(reason)])?;
    let runtime =
        realization.runtime_provisions.map(|plan| {
            TerminalRuntimeProvisions::from_plan(plan.map_adapters(|_| {
                Err("Alpha tapes cannot invoke native foreign adapters".to_owned())
            }))
        });
    let inputs = RetainedStageInputs::from_bodies(None, Vec::new()).map_err(|why| vec![why])?;
    Ok(Produced::Image(
        FinishedNativeImage::from_alpha(tape, runtime),
        inputs,
    ))
}

fn lower(
    target: target_lowering::TargetLoweringOutput,
    observation: &NativePipelineObservation,
) -> Result<Vec<u8>, String> {
    let count = |functions: &[SelectedFunction]| {
        functions
            .iter()
            .map(|function| function.instruction_count() as u64)
            .sum()
    };
    let ((mut tape, code), _) = prepare_register_body(
        target,
        observation,
        String::from,
        |body| {
            let plan = body.execution_plan().plan();
            if !plan.installation_operations.is_empty() {
                return Err("Alpha cannot install interrupt handlers".into());
            }
            let tape = Tape::begin(plan)?;
            let functions = plan
                .scalar_functions
                .iter()
                .map(isa_alpha::select)
                .collect::<Result<Vec<_>, _>>()?;
            let size = count(&functions);
            Ok(((tape, functions), size))
        },
        |(tape, mut functions)| {
            for function in &mut functions {
                function.optimize();
            }
            let size = count(&functions);
            Ok(((tape, functions), size))
        },
        |(tape, functions)| {
            let mut code = Vec::new();
            for function in functions {
                code.extend(allocate(function)?);
            }
            let size = code.len() as u64;
            Ok(((tape, code), size))
        },
    )?;
    observation.enter(NativePipelineStage::SelectedFormEncoding);
    tape.append(&code)?;
    observation.enter(NativePipelineStage::ImageEmission);
    tape.finish()
}

fn allocate(function: SelectedFunction) -> Result<Vec<Instruction>, String> {
    let machine = function.machine;
    let locals = function.locals;
    let (code, blocks) = function.into_allocation_input();
    let homes = allocation::assign_scalar_homes(
        machine,
        &blocks,
        register_environment::validated_alpha_physical_register_model(),
    )?;
    let mut saved = Vec::new();
    let mut spills = 0;
    for &(_, home) in &homes {
        match home {
            ScalarHome::Spill(index) => spills = spills.max(index + 1),
            ScalarHome::Register(view) => {
                if let Some(MachineRegister::Alpha(number)) =
                    register_environment::alpha_register(view)
                    && ALPHA_CALLEE_SAVED_REGISTERS.contains(&number)
                {
                    saved.push(number);
                }
            }
        }
    }
    saved.sort_unstable();
    saved.dedup();
    let frame = allocation::plan_scalar_frame(locals, spills, &saved)?;
    isa_alpha::bind(&code, &homes, &frame)
}
