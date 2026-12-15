//! Alpha uses the common register allocator and a raw tape in place of an object container.
use super::allocation::allocate_alpha_registers;
use crate::driver::observations::{
    NativePipelineObservation, NativePipelineStage, NativePipelineUnit,
};
use crate::driver::{AdmittedRealization, Produced};
use crate::isa_alpha;
use abstract_operations::AbstractOperationPlan;
use diagnostics::Diagnostic;
use native_artifact::{
    AlphaTape, FinishedNativeImage, NativeImageProviders, TerminalRuntimeProvisions,
};
use published_object_verification::RetainedStageInputs;
use std::sync::Arc;
use terminal_codec::CanonicalTerminalArtifact;

pub(super) fn produce(
    artifact: &Arc<CanonicalTerminalArtifact>,
    realization: AdmittedRealization<'_>,
    selected_provider_plans: &build_providers::selections::SelectedProviderPlanFacts,
    observation: &NativePipelineObservation,
) -> Result<Produced, Vec<Diagnostic>> {
    let bytes = lower(realization.admitted.input.plan(), observation)
        .map_err(|reason| vec![Diagnostic::error(reason)])?;
    let providers = NativeImageProviders::from_admission(
        realization.admitted.providers,
        selected_provider_plans,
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
    plan: &AbstractOperationPlan,
    root: &NativePipelineObservation,
) -> Result<Vec<u8>, String> {
    let mut tape = isa_alpha::Tape::begin(plan)?;
    for function in &plan.functions {
        let callable = (function.machine != plan.entry).then(|| {
            NativePipelineObservation::new(
                target::TargetProfile::AlphaBootstrap,
                NativePipelineUnit::Callable,
            )
        });
        let observation = callable.as_ref().unwrap_or(root);
        observation.enter(NativePipelineStage::InstructionSelection);
        let selected = isa_alpha::select(function)?;
        observation.enter(NativePipelineStage::RegisterAllocation);
        let homes = allocate_alpha_registers(function.machine, &selected.blocks)?;
        observation.enter(NativePipelineStage::SelectedFormEncoding);
        tape.encode(&selected, &homes)?;
        if let Some(callable) = callable {
            callable.complete();
        }
    }
    root.enter(NativePipelineStage::ImageEmission);
    tape.finish()
}
