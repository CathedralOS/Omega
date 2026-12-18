//! Run the register pipeline for a standalone, statically bound Linux process.
// Support module for `driver::register`: compiles a standalone `linux_riscv64`
// program without linked components, callbacks, or native foreign adapters.

use super::compile_body::prepare_register_body;
use crate::driver::image::plan_callables::{NativeProgramPlanningRequest, plan_program};
use crate::driver::observations::{NativePipelineObservation, NativePipelineStage};
use crate::driver::{AdmittedRealization, Produced};
use crate::isa_riscv64;
use diagnostics::Diagnostic;
use native_artifact::{FinishedNativeImage, NativeImageProviders, TerminalRuntimeProvisions};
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
            "linux_riscv64 cannot link native providers or callbacks",
        )]);
    }
    // Preserve the fresh publication origin only for an explicit stage audit.
    let publication = root
        .replay
        .as_ref()
        .map(|_| Box::new(root.plan.semantic_facts().clone()));
    let (framed, retained) = prepare_register_body(
        root,
        observation,
        String::from,
        |body| isa_riscv64::select(body.execution_plan().plan()),
        |program| Ok(program.optimize()),
        isa_riscv64::bind,
    )
    .map_err(|reason| vec![Diagnostic::error(reason)])?;
    observation.enter(NativePipelineStage::SelectedFormEncoding);
    let text = isa_riscv64::encode(framed).map_err(|reason| vec![Diagnostic::error(reason)])?;
    let providers = NativeImageProviders::from_admission(
        planned.providers,
        planning.admission.providers.selected_provider_plans,
    )?;
    let runtime = realization.runtime_provisions.map(|plan| {
        TerminalRuntimeProvisions::from_plan(plan.map_adapters(|_| {
            Err("linux_riscv64 cannot invoke native foreign adapters".to_owned())
        }))
    });
    observation.enter(NativePipelineStage::ImageEmission);
    let image = FinishedNativeImage::from_riscv64(
        Arc::clone(artifact),
        text,
        providers,
        runtime,
        publication,
    )?;
    let inputs = RetainedStageInputs::from_scalar_target(retained);
    Ok(Produced::Image(image, inputs))
}
