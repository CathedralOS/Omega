//! Direct lowering of controlled fixtures without a published deployment selection.

// Support module for `abstract_lowering`: test-only and `test-support` shortcuts for lowering a fixture's default entry or admitting a native realization without a full published deployment selection.

#[cfg(test)]
use super::ArtifactLoweringError;
use super::admit_providers::{admit_prepared_native_realization, artifact_lowering_error};
use super::{AdmittedNativeRealization, NativeAdmissionRequest, VerifiedNativeArtifactInput};
pub use crate::abstract_lowering::admit_providers::prepare_native_providers;
pub use crate::abstract_lowering::selected_execution::lower_native_execution;
pub use crate::abstract_lowering::selected_input::NativeExecutionSelection;
use diagnostics::Diagnostic;
use provider_admission::realization_error;

/// Lower the authorized fixture's default entry for this crate's own tests.
#[cfg(test)]
pub(crate) fn lower_default_entry(
    authorization: &psi_authorization::AdmittedTerminalArtifact,
) -> Result<verified_optimization_input::VerifiedPsiOptimizationInput, ArtifactLoweringError> {
    let module = authorization.artifact().semantic_module();
    let Some(terminal_psi::TargetMachineCallable::Machine(entry)) = module.entry else {
        return Err(ArtifactLoweringError::TargetSelectionRequired);
    };
    let plan = super::operations::lower_selected_module::<
        optimization_core::function_ranges::SingleRange,
    >(
        authorization.artifact().closed_module(),
        entry,
        module.types.structural_types.clone(),
        None,
        None,
        None,
        false,
        false,
    )
    .map_err(ArtifactLoweringError::Lowering)?;
    verified_optimization_input::VerifiedPsiOptimizationInput::lowered::<
        optimization_core::function_ranges::SingleRange,
    >(plan, authorization.clone(), None)
    .map_err(|reason| ArtifactLoweringError::TargetContext(reason.into()))
}

pub fn admit_native_realization<'execution>(
    authorization: &psi_authorization::AdmittedTerminalArtifact,
    request: &NativeAdmissionRequest<'_, 'execution>,
) -> Result<AdmittedNativeRealization<'execution>, Vec<Diagnostic>> {
    let input = VerifiedNativeArtifactInput::prepare_with_private_entry_ram(
        authorization,
        request.providers.profile,
        request.entry,
        request.private_entry_ram,
        &NativeExecutionSelection {
            x86_features: target::X86FeatureSet::EMPTY,
            x86_disabled_features: target::X86FeatureSet::EMPTY,
            aarch64_features: target::Aarch64FeatureSet::EMPTY,
            aarch64_disabled_features: target::Aarch64FeatureSet::EMPTY,
            fuse_loops: false,
            hoist_loop_lengths: false,
            scope: None,
            scalar_applications: None,
            providers: request.providers.checked_adapters,
            plans: request.providers.selected_provider_plans,
            callbacks: &[],
        },
    )
    .map_err(artifact_lowering_error)?;
    let artifact = authorization.artifact();
    let input = input
        .bind_selected_provider_coordinates(artifact, request.providers.selected_provider_plans)
        .map_err(|error| realization_error("selected provider coordinates", error))?;
    admit_prepared_native_realization(input, artifact, request)
}
