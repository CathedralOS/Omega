// Inspect an explicitly retained completed `NativeArtifact` to construct the
// interpreter's `TerminalNativeCodeLayoutEnvironment`. Private object machine
// numbers are local to their own semantic artifacts, so we filter to layouts
// matching this root's `TerminalPsiIdentity` without private function indirection.

use crate::embedding::{HostedTerminalProgram, execute_installed, execute_with_image_installation};
use crate::{
    CohortTestEntry, TerminalRuntimeError, TerminalRuntimeObservation, TerminalRuntimeRequest,
};
use terminal_interpreter::{
    TerminalNativeCodeLayout, TerminalNativeCodeLayoutEnvironment, TerminalNativeCodeRegion,
};

use native_artifact::RetainedNativeArtifact;

/// Pre-inspected native code layout metadata derived from a completed `RetainedNativeArtifact`,
/// allowing the caller to drop the large object and executable image while keeping verified
/// code regions for Psi interpretation.
///
/// ```compile_fail
/// fn run_with_host_addresses(request: terminal_runtime::TerminalRuntimeRequest<'_>,
///                            addresses: Vec<(u64, u64)>) {
///     terminal_runtime::retained_image::execute_prepared(request, Some(&addresses)).unwrap();
/// }
/// ```
pub struct PreparedNativeImageLayouts {
    manifest_identity: [u8; 32],
    target: String,
    layouts: TerminalNativeCodeLayoutEnvironment,
}

/// Inspect a completed `RetainedNativeArtifact` for `target` and retain only the checked
/// code-layout environment needed by Psi interpretation.
pub fn prepare(
    image: &RetainedNativeArtifact,
    target: &str,
) -> Result<PreparedNativeImageLayouts, TerminalRuntimeError> {
    let selected_target =
        require_valid_inspection(target::NativeTarget::from_omega_target_name(Some(target)))?;
    if image.target() != selected_target {
        return Err(TerminalRuntimeError::InvalidProvision(
            "native layout inspection names another artifact or target",
        ));
    }
    let layouts = build_layout_environment(image, target)?;
    Ok(PreparedNativeImageLayouts {
        manifest_identity: *image.psi_artifact().manifest().identity().as_bytes(),
        target: target.to_owned(),
        layouts,
    })
}

/// Run the portable program with pre-inspected layout metadata from [`prepare`].
pub fn execute_prepared(
    request: TerminalRuntimeRequest<'_>,
    layouts: Option<&PreparedNativeImageLayouts>,
) -> Result<TerminalRuntimeObservation, TerminalRuntimeError> {
    execute_prepared_sliced(request, layouts, std::num::NonZeroU64::MAX)
}

pub fn execute_prepared_cohort_entry(
    request: TerminalRuntimeRequest<'_>,
    layouts: Option<&PreparedNativeImageLayouts>,
    cohort_entry: CohortTestEntry,
) -> Result<TerminalRuntimeObservation, TerminalRuntimeError> {
    let host = HostedTerminalProgram::prepare_cohort_entry(request, cohort_entry)?;
    execute_prepared_with_host(host, layouts, std::num::NonZeroU64::MAX)
}

pub fn execute_prepared_sliced(
    request: TerminalRuntimeRequest<'_>,
    layouts: Option<&PreparedNativeImageLayouts>,
    quantum: std::num::NonZeroU64,
) -> Result<TerminalRuntimeObservation, TerminalRuntimeError> {
    let Some(prepared) = layouts else {
        return crate::execute_sliced(request, quantum);
    };
    let host = HostedTerminalProgram::prepare(request)?;
    execute_prepared_with_host(host, Some(prepared), quantum)
}

fn execute_prepared_with_host(
    host: HostedTerminalProgram<'_>,
    layouts: Option<&PreparedNativeImageLayouts>,
    quantum: std::num::NonZeroU64,
) -> Result<TerminalRuntimeObservation, TerminalRuntimeError> {
    let Some(prepared) = layouts else {
        let installation = host
            .program()
            .admit_runtime_supplies(host.supplies())
            .map_err(TerminalRuntimeError::Requirements)?;
        return execute_installed(host, installation, quantum);
    };
    let execution_target = host.request().target.or_else(|| {
        host.request()
            .provisions
            .map(|provisions| provisions.target_slot().owner.target_name())
    });
    let Some(target) = execution_target else {
        return Err(TerminalRuntimeError::InvalidProvision(
            "native layout inspection requires the completed image's target",
        ));
    };
    let _ = require_valid_inspection(target::NativeTarget::from_omega_target_name(Some(target)))?;
    if *host.request().artifact.manifest().identity().as_bytes() != prepared.manifest_identity
        || target != prepared.target
    {
        return Err(TerminalRuntimeError::InvalidProvision(
            "native layout inspection names another artifact or target",
        ));
    }
    let installation = host
        .program()
        .admit_runtime_supplies(terminal_interpreter::TerminalRuntimeSupplyRequest {
            native_code_layouts: Some(&prepared.layouts),
            ..host.supplies()
        })
        .map_err(TerminalRuntimeError::Requirements)?;
    execute_with_image_installation(host, &installation, quantum)
}

/// Run the portable program with metadata from the optional completed product.
/// Observations of addresses or regions cannot be used as a native product.
///
/// ```compile_fail
/// fn run_with_host_addresses(request: terminal_runtime::TerminalRuntimeRequest<'_>,
///                            addresses: Vec<(u64, u64)>) {
///     terminal_runtime::retained_image::execute(request, Some(&addresses)).unwrap();
/// }
/// ```
pub fn execute(
    request: TerminalRuntimeRequest<'_>,
    image: Option<&RetainedNativeArtifact>,
) -> Result<TerminalRuntimeObservation, TerminalRuntimeError> {
    execute_sliced(request, image, std::num::NonZeroU64::MAX)
}

pub fn execute_sliced(
    request: TerminalRuntimeRequest<'_>,
    image: Option<&RetainedNativeArtifact>,
    quantum: std::num::NonZeroU64,
) -> Result<TerminalRuntimeObservation, TerminalRuntimeError> {
    let Some(image) = image else {
        return crate::execute_sliced(request, quantum);
    };
    let host = HostedTerminalProgram::prepare(request)?;
    let layouts = inspect(image, host.request())?;
    let installation = host
        .program()
        .admit_runtime_supplies(terminal_interpreter::TerminalRuntimeSupplyRequest {
            native_code_layouts: Some(&layouts),
            ..host.supplies()
        })
        .map_err(TerminalRuntimeError::Requirements)?;
    execute_with_image_installation(host, &installation, quantum)
}

fn inspect(
    image: &RetainedNativeArtifact,
    request: &TerminalRuntimeRequest<'_>,
) -> Result<TerminalNativeCodeLayoutEnvironment, TerminalRuntimeError> {
    let artifact = request.artifact;
    let execution_target = request.target.or_else(|| {
        request
            .provisions
            .map(|provisions| provisions.target_slot().owner.target_name())
    });
    let Some(target) = execution_target else {
        return Err(TerminalRuntimeError::InvalidProvision(
            "native layout inspection requires the completed image's target",
        ));
    };
    let selected_target =
        require_valid_inspection(target::NativeTarget::from_omega_target_name(Some(target)))?;
    if image.psi_artifact().manifest().identity() != artifact.manifest().identity()
        || image.psi_artifact().view().identity() != artifact.view().identity()
        || image.target() != selected_target
    {
        return Err(TerminalRuntimeError::InvalidProvision(
            "native layout inspection names another artifact or target",
        ));
    }
    build_layout_environment(image, target)
}

fn build_layout_environment(
    image: &RetainedNativeArtifact,
    target: &str,
) -> Result<TerminalNativeCodeLayoutEnvironment, TerminalRuntimeError> {
    let descriptions = require_valid_inspection(image.inspect_root_code_layouts())?;
    let layouts = descriptions
        .into_iter()
        .map(|layout| TerminalNativeCodeLayout {
            machine: layout.machine,
            entry: layout.entry,
            regions: layout
                .regions
                .into_iter()
                .map(|(base, length)| TerminalNativeCodeRegion { base, length })
                .collect(),
        })
        .collect();
    require_valid_inspection(TerminalNativeCodeLayoutEnvironment::linked_image(
        image.psi_artifact().view().identity(),
        target,
        *image.identity().as_bytes(),
        layouts,
    ))
}

// A supplied image that fails inspection is invalid, not an absent host capability.
// Keep that distinction for every inspection step, including environment assembly.
fn require_valid_inspection<T>(
    result: Result<T, impl std::fmt::Display>,
) -> Result<T, TerminalRuntimeError> {
    result.map_err(|reason| TerminalRuntimeError::NativeArtifactInspection(reason.to_string()))
}

#[cfg(test)]
mod tests {
    use super::{TerminalNativeCodeLayoutEnvironment, require_valid_inspection};

    #[test]
    fn invalid_native_inspection_is_not_comparison_unavailability() {
        let invalid_target = target::NativeTarget::from_omega_target_name(Some("invalid-target"));
        let expected_reason = invalid_target
            .as_ref()
            .expect_err("invalid target")
            .to_string();
        let error = require_valid_inspection(invalid_target).expect_err("refuse invalid target");
        assert!(!error.comparison_unavailable());
        assert!(!error.unavailable_before_guest_effects());
        assert!(error.to_string().contains(&expected_reason));
    }

    #[test]
    fn malformed_native_layout_environment_is_a_failure() {
        let semantic = terminal_psi::TerminalPsiIdentity {
            vocabulary_marker: terminal_psi::VocabularyMarker,
            program_fingerprint: terminal_psi::SemanticFingerprint::from_bytes([1; 32]),
        };
        let invalid = TerminalNativeCodeLayoutEnvironment::linked_image(
            semantic,
            "windows_x86_64",
            [0; 32],
            Vec::new(),
        );
        let error = require_valid_inspection(invalid).expect_err("refuse missing image identity");
        assert!(!error.comparison_unavailable());
        assert!(!error.unavailable_before_guest_effects());
        assert!(
            error
                .to_string()
                .contains("invalid completed-image metadata")
        );
    }
}
