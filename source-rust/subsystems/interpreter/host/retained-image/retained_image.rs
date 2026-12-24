// We inspect a completed `RetainedNativeArtifact` to construct the
// interpreter's `TerminalNativeCodeLayoutEnvironment`, either one-shot
// (`execute`, `execute_sliced`, `execute_profiled`, `execute_streaming`) or
// pre-extracted into `PreparedNativeImageLayouts` so callers can drop the
// large object and executable image while keeping verified code regions and
// manifest/target identity checks.
//
// For test cohorts that run many entries against one artifact,
// `PreparedCohortHost` and `PreparedCohortSession` bind target layouts,
// `TerminalProgram`, base supplies, and `TerminalCallableAnalysis` once so
// concurrent worker threads share a single analysis table instead of
// duplicating ~1+ GiB of projection data per entry.

// Scope boundary: only root-artifact code layouts matching the exact manifest
// identity and target are admitted (private object machine numbers stay local
// to their own semantic artifacts). Raw host addresses cannot substitute for
// a completed artifact, and inspection failures remain `NativeArtifactInspection`
// rather than host capability unavailability.

use crate::embedding::{HostedTerminalProgram, execute_installed};
use crate::execution::execute_installed_with_analysis;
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
    manifest_identity: [u8; 32], // Must match the executing artifact's manifest identity byte-for-byte.
    target: std::sync::Arc<str>, // Exact canonical target name the image was linked for.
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
        target: std::sync::Arc::from(target),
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
    let installation = admit_prepared_installation(&host, layouts)?;
    execute_installed(host, installation, quantum)
}

fn resolve_execution_target<'request>(
    request: &TerminalRuntimeRequest<'request>,
) -> Result<&'request str, TerminalRuntimeError> {
    request
        .target
        .or_else(|| {
            request
                .provisions
                .map(|provisions| provisions.target_slot().owner.target_name())
        })
        .ok_or(TerminalRuntimeError::InvalidProvision(
            "native layout inspection requires the completed image's target",
        ))
}

fn admit_prepared_installation(
    host: &HostedTerminalProgram<'_>,
    layouts: Option<&PreparedNativeImageLayouts>,
) -> Result<terminal_interpreter::TerminalRuntimeSupplies, TerminalRuntimeError> {
    let Some(prepared) = layouts else {
        return host.admit_runtime_supplies(None);
    };
    let target = resolve_execution_target(host.request())?;
    if target != prepared.target.as_ref() {
        let _ =
            require_valid_inspection(target::NativeTarget::from_omega_target_name(Some(target)))?;
        return Err(TerminalRuntimeError::InvalidProvision(
            "native layout inspection names another artifact or target",
        ));
    }
    if *host.request().artifact.manifest().identity().as_bytes() != prepared.manifest_identity {
        return Err(TerminalRuntimeError::InvalidProvision(
            "native layout inspection names another artifact or target",
        ));
    }
    host.admit_runtime_supplies(Some(&prepared.layouts))
}

/// Reusable cohort host preparation holding the target-bound `TerminalProgram`
/// and admitted base `TerminalRuntimeSupplies` once for an entire test cohort.
///
/// Building this once per cohort avoids re-computing target layouts, VM
/// bytecode (`CompiledProgram`), `CheckedPackageSites`, and
/// `ModuleAnalyses::callable_values` for every test entry and prevents
/// concurrent test workers from holding duplicate ~1+ GiB analysis tables.
pub struct PreparedCohortHost<'program> {
    artifact: &'program terminal_codec::CanonicalTerminalArtifact, // Checked by pointer identity on each `execute_entry`.
    provisions: Option<&'program published_runtime_input::RuntimeExecutionProvisions>,
    target: &'program str,
    x86_flags: Option<terminal_interpreter::TerminalX86FlagsEnvironment>,
    cpu_features: Option<target::CpuFeatureSet>,
    memory_ordering: Option<terminal_interpreter::TerminalMemoryOrderingEnvironment>,
    program: terminal_interpreter::TerminalProgram<'program>, // Target-bound once; shared across all cohort entries.
    base_installation: terminal_interpreter::TerminalRuntimeSupplies, // Reused via `supplies_for_entry` per test machine.
}

/// Borrowed cohort execution session sharing one `TerminalCallableAnalysis`
/// across all entries and worker threads in the cohort.
pub struct PreparedCohortSession<'host, 'program> {
    host: &'host PreparedCohortHost<'program>,
    callable_analysis: terminal_interpreter::TerminalCallableAnalysis<'host, 'program>,
}

impl<'program> PreparedCohortHost<'program> {
    pub fn prepare(
        artifact: &'program terminal_codec::CanonicalTerminalArtifact,
        target: &'program str,
        provisions: Option<&'program published_runtime_input::RuntimeExecutionProvisions>,
        x86_flags: Option<terminal_interpreter::TerminalX86FlagsEnvironment>,
        cpu_features: Option<target::CpuFeatureSet>,
        memory_ordering: Option<terminal_interpreter::TerminalMemoryOrderingEnvironment>,
        layouts: Option<&PreparedNativeImageLayouts>,
        initial_entry: CohortTestEntry,
    ) -> Result<Self, TerminalRuntimeError> {
        let probe_request = TerminalRuntimeRequest {
            entry: None,
            native_provider: None,
            native_services: crate::TerminalNativeServiceDelegation::Unprovided,
            filesystem: crate::TerminalFilesystemDelegation::Unprovided,
            x86_flags,
            cpu_features,
            memory_ordering,
            artifact,
            target: Some(target),
            provisions,
            provider_proposal: None,
            work_budget: 0,
            domain_exit: crate::TerminalDomainExitDelegation::Unprovided,
            output_limits: None,
            standard_input: None,
            clock: None,
            program_launch: Default::default(),
            guest_arguments: Vec::new(),
            containment: None,
        };
        let host = HostedTerminalProgram::prepare_cohort_entry(probe_request, initial_entry)?;
        let base_installation = admit_prepared_installation(&host, layouts)?;
        let scalar_admission = provisions.and_then(|provisions| provisions.scalar_applications());
        let program = host
            .program()
            .with_execution_context(Some(&base_installation), scalar_admission);
        Ok(Self {
            artifact,
            provisions,
            target,
            x86_flags,
            cpu_features,
            memory_ordering,
            program,
            base_installation,
        })
    }

    pub fn session(&self) -> PreparedCohortSession<'_, 'program> {
        let callable_analysis = self
            .program
            .callable_analysis_for_installation(Some(&self.base_installation));
        PreparedCohortSession {
            host: self,
            callable_analysis,
        }
    }
}

impl<'program> PreparedCohortSession<'_, 'program> {
    /// Pre-warms the shared callable-value projection on the caller's thread
    /// before spawning cohort worker threads.
    pub fn warm(&self) {
        self.callable_analysis.warm();
    }
    pub fn execute_entry(
        &self,
        request: TerminalRuntimeRequest<'program>,
        cohort_entry: CohortTestEntry,
    ) -> Result<TerminalRuntimeObservation, TerminalRuntimeError> {
        if request.containment.is_some()
            || request.entry.is_some()
            || !std::ptr::eq(request.artifact, self.host.artifact)
            || request.target != Some(self.host.target)
            || request.x86_flags != self.host.x86_flags
            || request.cpu_features != self.host.cpu_features
            || request.memory_ordering != self.host.memory_ordering
            || request.provisions.map(std::ptr::from_ref)
                != self.host.provisions.map(std::ptr::from_ref)
            || request.provider_proposal.is_some()
        {
            return Err(TerminalRuntimeError::InvalidProvision(
                "cohort execution request disagrees with the prepared cohort session",
            ));
        }
        if cohort_entry.terminal_psi() != self.host.program.terminal_psi()
            || request
                .provisions
                .is_some_and(|provisions| !provisions.private_entry_ram().is_empty())
        {
            return Err(TerminalRuntimeError::InvalidProvision(
                "cohort entry names another Terminal artifact or private entry storage",
            ));
        }
        let installation = self
            .host
            .program
            .supplies_for_entry(&self.host.base_installation, cohort_entry.machine())
            .map_err(TerminalRuntimeError::Requirements)?;
        execute_installed_with_analysis(
            &self.host.program,
            Some(cohort_entry.machine()),
            request,
            installation,
            &self.callable_analysis,
            std::num::NonZeroU64::MAX,
        )
    }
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

/// Capture taken edges in the root program for an input case. Use the
/// same admission and installation as ordinary captured execution.
pub fn execute_profiled(
    request: TerminalRuntimeRequest<'_>,
    image: Option<&RetainedNativeArtifact>,
) -> Result<TerminalRuntimeObservation, TerminalRuntimeError> {
    execute_observed(request, image, crate::execution::ObservationMode::Branches)
}

/// Capture program outputs without retaining the per-call effect history.
pub fn execute_outputs(
    request: TerminalRuntimeRequest<'_>,
    image: Option<&RetainedNativeArtifact>,
) -> Result<TerminalRuntimeObservation, TerminalRuntimeError> {
    execute_observed(request, image, crate::execution::ObservationMode::Outputs)
}

fn execute_observed(
    request: TerminalRuntimeRequest<'_>,
    image: Option<&RetainedNativeArtifact>,
    mode: crate::execution::ObservationMode,
) -> Result<TerminalRuntimeObservation, TerminalRuntimeError> {
    let host = HostedTerminalProgram::prepare(request)?;
    let layouts = image
        .map(|image| inspect(image, host.request()))
        .transpose()?;
    let installation = host.admit_runtime_supplies(layouts.as_ref())?;
    crate::execution::execute_installed_mode(host, installation, std::num::NonZeroU64::MAX, mode)
}

pub fn execute_streaming(
    request: TerminalRuntimeRequest<'_>,
    image: Option<&RetainedNativeArtifact>,
) -> Result<TerminalRuntimeObservation, TerminalRuntimeError> {
    let Some(image) = image else {
        return crate::execute_streaming(request);
    };
    let host = HostedTerminalProgram::prepare(request)?;
    let layouts = inspect(image, host.request())?;
    let installation = host.admit_runtime_supplies(Some(&layouts))?;
    crate::execution::execute_installed_streaming(host, installation, std::num::NonZeroU64::MAX)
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
    let installation = host.admit_runtime_supplies(Some(&layouts))?;
    execute_installed(host, installation, quantum)
}

fn inspect(
    image: &RetainedNativeArtifact,
    request: &TerminalRuntimeRequest<'_>,
) -> Result<TerminalNativeCodeLayoutEnvironment, TerminalRuntimeError> {
    let artifact = request.artifact;
    let target = resolve_execution_target(request)?;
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
    result
        .map_err(|reason| TerminalRuntimeError::NativeArtifactInspection(reason.to_string().into()))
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
