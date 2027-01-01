// We compile an authorized Terminal Psi program for one receiving target,
// driving it from target-provider preparation (`prepare_saved_program`,
// `prepare_source_cohort_program`, and contained programs) to
// either an emitted native/Wasm image (`NativeProgram::emit*`) or an admitted
// runtime program (`NativeProgram::admit_runtime`). `NativeProgram` carries the
// retained terminal artifact, verified suppliers, terminal-authority policies,
// and installation assumptions together into `driver::compile`,
// `driver::compile_cohort`, or `driver::admit_runtime` so every entry point
// checks the same reviewed assumptions.

// We sit strictly downstream of the Psi firewall: callers must supply an
// already-authorized Psi artifact and reviewed provider plans. Source checking,
// package resolution, and Psi interpretation live outside this crate.
#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

#[path = "driver/driver.rs"]
mod driver;

#[cfg(test)]
#[path = "tests/physical_publication/mod.rs"]
mod physical_publication_tests;

#[path = "verification/stage_validators.rs"]
pub mod stage_validators;

#[path = "targets/isa-alpha/mod.rs"]
mod isa_alpha;

#[path = "targets/isa-riscv64/mod.rs"]
mod isa_riscv64;

#[path = "targets/wasm/src/lib.rs"]
pub mod wasm;

pub use driver::inputs::components::ComponentSourcePublication;
pub use driver::inputs::published_application::{
    PrecomputedProgramReach, SavedProgramTarget, SourceCohortProgramRequest, SourceNativeTarget,
    SourceProviderInput, prepare_contained_saved_program, prepare_saved_program,
    prepare_saved_program_with_timings, prepare_source_cohort_program, review_source_providers,
};
pub use host_provider_inputs::{InstalledPackageProviders, TargetProviderInstallation};
pub const COHORT_ENTRY_ENV_KEY: &str = machine_code::hosted_entry::COHORT_ENTRY_ENV_KEY;
pub use native_artifact::AdmittedRuntimeProgram;
pub use provider_admission::{ExecutionEngine, installed_completion_contract};
pub use provider_realization::{
    MissingTargetSupplies, NativeApplicationSettings, SelectedProviderResult,
    TargetPreparationError,
};

use diagnostics::Diagnostic;
use driver::request::NativeCompileRequest;
use provider_admission::current_terminal_authority_policy;
use psi_entry_memory::PrivateEntryRamInitialization;
use target_bound_proposal::RetainedTerminalArtifact;

/// Observe compiler stages and exercise foreign ABI adapter emission in integration tests.
#[cfg(feature = "test-support")]
pub mod test_support {
    pub use crate::driver::observations::{
        NativePipelineInvocation, NativePipelineUnit, native_pipeline_invocations,
    };
    pub use crate::driver::runtime::foreign_adapters::compile_runtime_foreign_adapter;

    /// Stream an admitted fixture and retain its stage inputs for independent audits.
    pub fn stream_retained_body(
        admitted: provider_realization::abstract_lowering::AdmittedNativeRealization<'_>,
        profile: target::TargetProfile,
        selections: &optimization_core::OptimizationSelections,
    ) -> (
        native_artifact::FragmentObjectProjection,
        std::sync::Arc<published_object_verification::RetainedPhysicalInputs>,
    ) {
        use crate::driver::{
            observations::NativePipelineObservation,
            register::{RegisterWorkers, compile_body},
        };
        let observation = NativePipelineObservation::new(profile, NativePipelineUnit::Application);
        let target = target_lowering::lower_abstract_body_in::<RegisterWorkers>(
            admitted.input.into_optimization_input(),
            selections,
            optimization_core::OptimizationWorkBudget::new(
                10_000_000, 10_000_000, 10_000_000, 10_000_000, 10_000_000,
            )
            .expect("valid optimization work budget"),
            target_lowering::OptimizedTargetLoweringRequest {
                target: profile.native_target(),
                settlements: &admitted.providers.settlements,
                installation: admitted.providers.installation,
            },
            true,
        )
        .expect("lower abstract body with retained originals");
        let physical =
            compile_body::stream_physical_body(target, None, Vec::new(), true, &observation)
                .expect("stream physical body");
        let bound = physical
            .bind(
                &entry_planning::RetainedHandlerMeasurements::default(),
                None,
            )
            .expect("bind physical body");
        let body = compile_body::publish_streamed_body_for_unit_fixture(bound, &observation)
            .expect("publish streamed body");
        (
            body.projection,
            body.originals.expect("retained physical inputs"),
        )
    }

    /// Inspect the same stage inputs retained for validators during native emission.
    pub fn emit_retaining_stages(
        program: super::NativeProgram,
    ) -> Result<published_object_verification::RetainedStageInputs, Vec<diagnostics::Diagnostic>>
    {
        program.finish(&[], &mut Vec::new(), true, |terminal, request| {
            super::driver::compile(terminal, request, &Default::default())
                .map(|(_, originals)| originals)
        })
    }
}

/// The emitted image and the checks requested against its stage inputs.
pub struct NativeEmission {
    pub image: native_artifact::FinishedNativeImage,
    pub validations: Vec<stage_validators::StageValidationRow>,
}

/// A native invocation whose target provider demand was matched to its authorized
/// program. Its reviewed assumptions travel to the same entry and installation checks.
pub struct NativeProgram {
    retain_object_readback: bool,
    policy_source: driver::inputs::published_application::ProductPolicySource, // Governs how product policies are resolved.
    terminal: RetainedTerminalArtifact, // Authorized Psi artifact and its target proposal.
    suppliers: driver::inputs::components::VerifiedSuppliers, // Verified component suppliers matched to provider demand.
    permissions: provider_admission::TerminalAuthorityPermissionPolicy, // Accepted package-level authority permissions.
    terminal_authority_policy: Option<provider_admission::TerminalAuthorityPolicy>, // Overrides default mechanism classification when set.
    terminal_authority_permission_policy:
        Option<provider_admission::TerminalAuthorityPermissionPolicy>, // Optional explicit permission override.
    isolated_execution_grant: Option<provider_admission::IsolatedExecutionGrant>, // Present only when isolated execution was granted.
    installation_assumptions: Vec<installation_conditions::InstallationEnvironmentAssumption>, // Reviewed target environment assumptions.
}

impl NativeProgram {
    /// Keep the final function fragments and decoded effects needed to inspect
    /// this image later. Intermediate compiler stages still stream normally.
    pub fn with_object_readback(mut self) -> Self {
        self.retain_object_readback = true;
        self
    }

    /// Supply an explicit receiving mechanism-classification policy for this
    /// realization (for example, classifying a device-backed port or table).
    pub fn with_terminal_authority_policy(
        mut self,
        policy: provider_admission::TerminalAuthorityPolicy,
    ) -> Self {
        self.terminal_authority_policy = Some(policy);
        self
    }

    pub fn check_target(&self) -> Result<(), Vec<Diagnostic>> {
        driver::inputs::check_target_inputs(&self.terminal, &mut Vec::new()).map(|_| ())
    }

    /// The settled permissions and binding selections used by both execution paths.
    pub fn native_realization_proposal(
        &self,
    ) -> &target_bound_proposal::TerminalNativeRealizationProposal {
        self.terminal.native_realization_proposal()
    }

    /// The checked Terminal Psi module retained by this prepared native program.
    pub fn semantic_module(&self) -> &terminal_psi::TerminalModule {
        self.terminal.artifact().semantic_module()
    }

    /// Portable supplier descriptions proposed to the receiving source Product.
    pub fn component_descriptions(
        &self,
    ) -> impl Iterator<
        Item = (
            semantic_vocabulary::PackageKeyIdentity,
            &component_description::VerifiedComponent,
        ),
    > {
        self.suppliers
            .iter()
            .map(|(package, supplier)| (*package, supplier.component.as_ref()))
    }

    pub fn emit(
        self,
        entry_memory: &[PrivateEntryRamInitialization],
        validators: &stage_validators::StageValidatorRequest,
    ) -> Result<NativeEmission, stage_validators::NativeValidationError> {
        self.emit_with_timings(entry_memory, validators, &mut Default::default())
    }

    pub fn emit_with_timings(
        self,
        entry_memory: &[PrivateEntryRamInitialization],
        validators: &stage_validators::StageValidatorRequest,
        timings: &mut artifacts::compile_timings::CompileTimings,
    ) -> Result<NativeEmission, stage_validators::NativeValidationError> {
        let clock = driver::observations::NativeTimings::for_request(timings);
        let profile = self.native_realization_proposal().target_profile();
        let result = self.finish(
            entry_memory,
            &mut Vec::new(),
            !validators.is_empty(),
            |terminal, request| driver::compile(terminal, request, &clock),
        );
        clock.report(timings);
        let (image, originals) = result?;
        let validations = validators.check(profile, &image, &originals)?;
        Ok(NativeEmission { image, validations })
    }

    pub fn emit_cohort_with_timings(
        self,
        cohort_entries: &[semantic_vocabulary::MachineId],
        entry_memory: &[PrivateEntryRamInitialization],
        timings: &mut artifacts::compile_timings::CompileTimings,
    ) -> Result<native_artifact::FinishedNativeImage, Vec<Diagnostic>> {
        let clock = driver::observations::NativeTimings::for_request(timings);
        let result = self.finish(entry_memory, &mut Vec::new(), false, |terminal, request| {
            driver::compile_cohort(terminal, request, cohort_entries, &clock)
        });
        clock.report(timings);
        result
    }

    pub fn admit_runtime(
        self,
        entry_memory: &[PrivateEntryRamInitialization],
        accounting: &mut impl Extend<provider_realization::scalar_applications::EvaluationReceipt>,
    ) -> Result<AdmittedRuntimeProgram, Vec<Diagnostic>> {
        self.finish(entry_memory, accounting, false, driver::admit_runtime)
    }

    fn finish<T>(
        self,
        private_entry_ram: &[PrivateEntryRamInitialization],
        accounting: &mut impl Extend<provider_realization::scalar_applications::EvaluationReceipt>,
        retain_native_stage_inputs: bool,
        finish: impl FnOnce(
            RetainedTerminalArtifact,
            NativeCompileRequest<'_>,
        ) -> Result<T, Vec<Diagnostic>>,
    ) -> Result<T, Vec<Diagnostic>> {
        let Self {
            retain_object_readback,
            terminal,
            policy_source,
            suppliers,
            permissions,
            terminal_authority_policy,
            terminal_authority_permission_policy,
            isolated_execution_grant,
            installation_assumptions,
        } = self;
        let mut receipts = Vec::new();
        let request = NativeCompileRequest {
            policy_source,
            suppliers: &suppliers,
            retain_native_stage_inputs,
            retain_object_readback,
            installation_assumptions: &installation_assumptions,
            private_entry_ram,
            isolated_execution_grant: isolated_execution_grant.as_ref(),
            terminal_authority_policy: terminal_authority_policy
                .unwrap_or_else(current_terminal_authority_policy),
            accepted_package_terminal_authority_permission_policy: permissions,
            terminal_authority_permission_policy,
            image_request: driver::request::image_request(terminal.native_realization_proposal())?,
            scalar_receipts: &mut receipts,
        };
        let product = finish(terminal, request);
        accounting.extend(receipts);
        product
    }
}

/// Release thread-local native register-allocation scratch retained on this thread.
pub fn purge_thread_local_scratch() {
    allocation::purge_thread_local_scratch();
}
