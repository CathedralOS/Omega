//! Assemble the root and its private callables into the requested image.

// Mechanism (Notes Last Updated: 2026-12-18)
//
// We coordinate register-machine image preparation from an `AdmittedRealization`
// down to `ProgramImageInput` (single image) or `CohortImageInput` (multi-entry
// test cohort):
//   1. `plan_callables::plan_program` lowers the root to target operations and
//      closes the transitive set of reachable private callback bodies.
//   2. `object_emission::{emit_realization_object, emit_cohort_realization_object}`
//      plans installed handlers and physical frames (`callback_thunks`), derives
//      closed call-graph stack demand (`body_resources`), binds measured handler
//      requirements, encodes and publishes each body (`callable_objects`), and
//      composes the fragment object.
//   3. For single executables, we settle the ELF interpreter against the published
//      object before handing the `ProgramImageInput` back to `register::produce`.
//
// Cohort preparation refuses UEFI, physical-entry, private-entry-RAM,
// access-view, and shared-library roots upfront because a cohort shares one
// compiled image across free-Unit hosted test entries.

// Scope Boundary
//
// We assemble the fragment object and image inputs for register-machine targets
// that emit relocatable objects (x86-64, AArch64). Final executable image
// linking lives in `native_artifact`, while standalone tape/static backends
// (`register::alpha`, `register::riscv64`) and Wasm (`stack`) bypass this module.

mod body_resources;
mod callable_objects;
#[path = "callback_thunks/callback_thunks.rs"]
mod callback_thunks;
#[path = "components/components.rs"]
pub(crate) mod components;
mod object_emission;
pub(crate) mod plan_callables;

use crate::driver::AdmittedRealization;
use crate::driver::observations::NativePipelineObservation;
use diagnostics::Diagnostic;
use provider_admission::realization_error;
use published_object_verification::RetainedStageInputs;

use self::object_emission::emit_realization_object;

pub(super) fn prepare_program_image(
    artifact: std::sync::Arc<terminal_codec::CanonicalTerminalArtifact>,
    realization: AdmittedRealization<'_>,
    planning: &self::plan_callables::NativeProgramPlanningRequest<'_, '_>,
    image_request: target::ExecutableImageEmissionRequest,
    observation: &NativePipelineObservation,
) -> Result<(native_artifact::ProgramImageInput, RetainedStageInputs), Vec<Diagnostic>> {
    let AdmittedRealization {
        admitted,
        entry_settlement,
        runtime_provisions,
    } = realization;
    let self::plan_callables::PlannedNativeProgram {
        bodies,
        providers,
        boundary_application_coverage,
        behavior_exclusion_receipt,
    } = self::plan_callables::plan_program(admitted, planning, observation)?;
    let image_providers = native_artifact::NativeImageProviders::from_admission(
        providers,
        planning.admission.providers.selected_provider_plans,
    )?
    .with_behavior_exclusion_receipt(behavior_exclusion_receipt);
    let is_shared_library = matches!(
        image_request,
        target::ExecutableImageEmissionRequest::ForeignSharedLibrary(_)
    );
    let emitted = emit_realization_object(
        bodies,
        entry_settlement.as_ref(),
        runtime_provisions,
        is_shared_library,
        observation,
    )?;
    let physical_originals = emitted.physical_originals;
    let stage_inputs = emitted.stage_inputs;
    let emitted = emitted.object;
    let image_request = emitted
        .object()
        .settle_elf_loader(
            image_request,
            planning.proposal.application().elf_interpreter.as_ref(),
        )
        .map_err(|error| vec![error.diagnostic().clone()])?;
    Ok((
        native_artifact::ProgramImageInput {
            components: Vec::new(),
            terminal: artifact,
            published: emitted,
            image: image_request,
            providers: image_providers,
            coverage: boundary_application_coverage,
            physical_originals,
        },
        stage_inputs,
    ))
}

pub(super) fn prepare_cohort_program_image(
    artifact: std::sync::Arc<terminal_codec::CanonicalTerminalArtifact>,
    realization: AdmittedRealization<'_>,
    planning: &self::plan_callables::NativeProgramPlanningRequest<'_, '_>,
    image_request: target::ExecutableImageEmissionRequest,
    cohort_entries: &[semantic_vocabulary::MachineId],
    observation: &NativePipelineObservation,
) -> Result<
    (
        native_artifact::CohortImageInput,
        Vec<(
            semantic_vocabulary::MachineId,
            Option<image_emission::EncodedHostedProgramEntry>,
        )>,
    ),
    Vec<Diagnostic>,
> {
    let AdmittedRealization {
        admitted,
        entry_settlement,
        runtime_provisions,
    } = realization;
    if cohort_image_rejects_entry(
        entry_settlement.as_ref().is_some_and(|entry| {
            entry.source().target_slot().owner == target::TargetProfile::UefiX64
        }),
        entry_settlement
            .as_ref()
            .is_some_and(|entry| entry.physical_entry_machine().is_some()),
        entry_settlement
            .as_ref()
            .is_some_and(|entry| !entry.private_entry_ram().is_empty()),
        entry_settlement
            .as_ref()
            .is_some_and(|entry| !entry.access_view_establishments().is_empty()),
        matches!(
            image_request,
            target::ExecutableImageEmissionRequest::ForeignSharedLibrary(_)
        ),
    ) {
        return Err(realization_error(
            "cohort image preparation",
            "cohort native compilation requires free-Unit hosted entries",
        ));
    }
    let self::plan_callables::PlannedNativeProgram {
        bodies,
        providers,
        boundary_application_coverage,
        behavior_exclusion_receipt,
    } = self::plan_callables::plan_program(admitted, planning, observation)?;
    let image_providers = native_artifact::NativeImageProviders::from_admission(
        providers,
        planning.admission.providers.selected_provider_plans,
    )?
    .with_behavior_exclusion_receipt(behavior_exclusion_receipt);
    let emitted = self::object_emission::emit_cohort_realization_object(
        bodies,
        runtime_provisions,
        cohort_entries,
        observation,
    )?;
    Ok((
        native_artifact::CohortImageInput {
            components: Vec::new(),
            terminal: artifact,
            published: emitted.object,
            image: image_request,
            elf_interpreter: planning.proposal.application().elf_interpreter.clone(),
            providers: image_providers,
            coverage: boundary_application_coverage,
            physical_originals: emitted.physical_originals,
        },
        emitted.hosted_entries,
    ))
}

fn cohort_image_rejects_entry(
    is_uefi: bool,
    has_physical_entry: bool,
    has_private_entry_ram: bool,
    has_access_view_establishments: bool,
    is_shared_library: bool,
) -> bool {
    is_uefi
        || has_physical_entry
        || has_private_entry_ram
        || has_access_view_establishments
        || is_shared_library
}

pub(crate) fn selected_physical_pipeline_failed(
    selections: &optimization_core::OptimizationSelections,
    architecture: target::Architecture,
    error: crate::driver::register::compile_body::OptimizedVerifiedPhysicalPipelineError,
) -> Vec<Diagnostic> {
    if let Some(optimization) = error.unimplemented_optimization() {
        return crate::driver::register::compile_body::unimplemented_optimization(
            optimization,
            architecture,
        );
    }
    if selections.is_empty() {
        return realization_error("identity physical pipeline", error);
    }
    let names = selections
        .as_slice()
        .iter()
        .map(|optimization| optimization.build_case_name())
        .collect::<Vec<_>>()
        .join("`, `");
    vec![
        Diagnostic::error(format!(
            "selected optimization{} `{names}` failed in the complete verified optimizer pipeline during selected/physical validation: {error}; no alternate compiler route was run and no output was installed",
            if selections.as_slice().len() == 1 {
                ""
            } else {
                "s"
            },
        ))
        .with_refusal_kind(diagnostics::NativeRefusalKind::SelectedOptimizationFailed),
    ]
}

#[cfg(test)]
mod tests {
    use super::cohort_image_rejects_entry;

    #[test]
    fn cohort_image_rejects_only_non_free_unit_hosted_entries() {
        assert!(!cohort_image_rejects_entry(
            false, false, false, false, false
        ));
        assert!(cohort_image_rejects_entry(true, false, false, false, false));
        assert!(cohort_image_rejects_entry(false, true, false, false, false));
        assert!(cohort_image_rejects_entry(false, false, true, false, false));
        assert!(cohort_image_rejects_entry(false, false, false, true, false));
        assert!(cohort_image_rejects_entry(false, false, false, false, true));
    }
}
