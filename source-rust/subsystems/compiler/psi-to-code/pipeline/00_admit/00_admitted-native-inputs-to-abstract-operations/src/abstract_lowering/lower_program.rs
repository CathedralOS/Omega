// Mechanism:
// This is the Stage 02 entry module (`abstract_lowering`) that turns selected,
// authorized Terminal Psi bodies into `AbstractOperationPlan`s and admits their
// providers and executable entry boundary. Every production caller enters
// through the single sealed `lower` function by passing one of four request
// structs (`NativeRootLowering`, `NativeCallableLowering`,
// `NativeRealizationAdmission`, `ExecutableEntryAdmission`) that dispatch to
// the private submodules (`admit_providers`, `entry_receiver`, `operations`,
// `selected_execution`, `selected_input`).
//
// Scope boundary:
// We keep all internal lowering and admission submodules private and expose
// only the sealed `LoweringRequest` trait so callers cannot bypass root/entry
// validation or invoke retired direct entry points (enforced by the
// `compile_fail` doc-tests below).

//! Stage 02 of the native pipeline: lower selected, authorized Psi bodies to
//! abstract operations and admit their providers and executable entry.
//!
//! All production callers enter through the single sealed [`lower`] entry point.
//!
//! Internal stage modules stay private:
//! ```compile_fail,E0603
//! use admitted_native_inputs_to_abstract_operations::abstract_lowering::admit_providers;
//! ```
//! ```compile_fail,E0603
//! use admitted_native_inputs_to_abstract_operations::abstract_lowering::entry_receiver;
//! ```
//! ```compile_fail,E0603
//! use admitted_native_inputs_to_abstract_operations::abstract_lowering::operations;
//! ```
//! ```compile_fail,E0603
//! use admitted_native_inputs_to_abstract_operations::abstract_lowering::selected_execution;
//! ```
//! ```compile_fail,E0603
//! use admitted_native_inputs_to_abstract_operations::abstract_lowering::selected_input;
//! ```
//!
//! Retired direct entry functions are not exported:
//! ```compile_fail,E0432
//! use admitted_native_inputs_to_abstract_operations::abstract_lowering::lower_native_root;
//! ```
//! ```compile_fail,E0432
//! use admitted_native_inputs_to_abstract_operations::abstract_lowering::lower_native_callable;
//! ```
//! ```compile_fail,E0432
//! use admitted_native_inputs_to_abstract_operations::abstract_lowering::admit_prepared_native_realization;
//! ```
//! ```compile_fail,E0432
//! use admitted_native_inputs_to_abstract_operations::abstract_lowering::admit_executable_entry;
//! ```
//!
//! Module layout:
//! - `admit_providers`: prepare retained provider bindings and admit providers against the authorized artifact.
//! - `entry_receiver`: admit executable program-entry settlements and receiver custody.
//! - `operations`: lower machines, operations, terminators, scalar applications, storage, and assembly adjacency into `AbstractOperationPlan`.
//! - `selected_execution`: single-pass lowering for prepared roots and independently bound callables.
//! - `selected_input`: retain authorized execution scopes, access-view establishments, and scalar applications.

mod admit_providers;
mod entry_receiver;
#[path = "operations/operations.rs"]
mod operations;
mod selected_execution;
mod selected_input;

pub use admit_providers::{
    AdmittedNativeRealization, NativeAdmissionRequest, PreparedRetainedNativeProviders,
    RetainedNativeProviderInputs,
};
pub use selected_input::{NativeScalarApplications, VerifiedNativeArtifactInput};

use diagnostics::Diagnostic;
use provider_admission::NativeCallbackArgumentProposal;
use selected_input::{
    ArtifactLoweringError, NativeExecutionSelection, TerminalAccessViewEstablishment,
};
use target_bound_program::entry_settlement::{
    NativeProgramEntrySettlement, ValidatedNativeProgramEntrySettlement,
    validate_native_program_entry_settlement,
};
use target_bound_program::{BoundNativeCallable, NativeExecutionScope, SelectedProviderAdapter};
use target_bound_proposal::TerminalNativeRealizationProposal;

mod sealed {
    pub trait LoweringRequestSealed {
        type Output;

        fn execute(self) -> Result<Self::Output, Vec<diagnostics::Diagnostic>>;
    }
}

/// Sealed Stage 02 lowering and admission requests accepted by [`lower`].
pub trait LoweringRequest: sealed::LoweringRequestSealed {}

/// Execute one Stage 02 target-bound lowering or admission request.
pub fn lower<R: LoweringRequest>(request: R) -> Result<R::Output, Vec<Diagnostic>> {
    request.execute()
}

/// Lower a native compilation root and prepare retained providers from that execution.
pub struct NativeRootLowering<'input, 'ram, 'scalars, Workers> {
    pub workers: Workers,
    pub proposal: &'input TerminalNativeRealizationProposal,
    pub inputs: RetainedNativeProviderInputs<'input>,
    pub private_entry_ram: &'ram [psi_entry_memory::CheckedPrivateEntryRamRecipe],
    pub scalars: Option<NativeScalarApplications<'scalars>>,
}

impl<'input, Workers: optimization_core::function_ranges::FunctionRanges>
    sealed::LoweringRequestSealed for NativeRootLowering<'input, '_, '_, Workers>
{
    type Output = (
        VerifiedNativeArtifactInput,
        PreparedRetainedNativeProviders<'input>,
    );

    fn execute(self) -> Result<Self::Output, Vec<Diagnostic>> {
        admit_providers::lower_native_root::<Workers>(
            self.proposal,
            self.inputs,
            self.private_entry_ram,
            self.scalars,
        )
    }
}

impl<Workers: optimization_core::function_ranges::FunctionRanges> LoweringRequest
    for NativeRootLowering<'_, '_, '_, Workers>
{
}

/// Lower one independently bound callable to abstract operations.
pub struct NativeCallableLowering<'a, 'scalars> {
    pub callable: BoundNativeCallable<'a, TerminalNativeRealizationProposal>,
    pub scalars: Option<NativeScalarApplications<'scalars>>,
}

impl sealed::LoweringRequestSealed for NativeCallableLowering<'_, '_> {
    type Output = (
        VerifiedNativeArtifactInput,
        boundary_applications::TerminalBoundaryApplicationCoverage,
    );

    fn execute(self) -> Result<Self::Output, Vec<Diagnostic>> {
        selected_execution::lower_native_callable(self.callable, self.scalars)
    }
}

impl LoweringRequest for NativeCallableLowering<'_, '_> {}

/// Admit a lowered artifact input against its selected providers and behavior exclusions.
pub struct NativeRealizationAdmission<'a, 'request, 'execution> {
    pub input: VerifiedNativeArtifactInput,
    pub artifact: &'a terminal_codec::CanonicalTerminalArtifact,
    pub request: &'a NativeAdmissionRequest<'request, 'execution>,
}

impl<'execution> sealed::LoweringRequestSealed for NativeRealizationAdmission<'_, '_, 'execution> {
    type Output = AdmittedNativeRealization<'execution>;

    fn execute(self) -> Result<Self::Output, Vec<Diagnostic>> {
        admit_providers::admit_prepared_native_realization(self.input, self.artifact, self.request)
    }
}

impl LoweringRequest for NativeRealizationAdmission<'_, '_, '_> {}

/// Admit a lowered artifact input while reusing a shared `ModuleAnalyses` bundle.
pub struct NativeRealizationAdmissionWithAnalyses<'a, 'analyses, 'request, 'execution, Workers> {
    pub workers: Workers,
    pub input: VerifiedNativeArtifactInput,
    pub artifact: &'a terminal_codec::CanonicalTerminalArtifact,
    pub request: &'a NativeAdmissionRequest<'request, 'execution>,
    pub shared_analyses: Option<&'analyses terminal_semantics::ModuleAnalyses<'a>>,
}

impl<'execution, Workers: optimization_core::function_ranges::FunctionRanges>
    sealed::LoweringRequestSealed
    for NativeRealizationAdmissionWithAnalyses<'_, '_, '_, 'execution, Workers>
{
    type Output = AdmittedNativeRealization<'execution>;

    fn execute(self) -> Result<Self::Output, Vec<Diagnostic>> {
        admit_providers::admit_prepared_native_realization_with_analyses::<Workers>(
            self.input,
            self.artifact,
            self.request,
            self.shared_analyses,
        )
    }
}

impl<Workers: optimization_core::function_ranges::FunctionRanges> LoweringRequest
    for NativeRealizationAdmissionWithAnalyses<'_, '_, '_, '_, Workers>
{
}

/// Admit an executable `ProgramEntry` settlement against the lowered root input.
pub struct ExecutableEntryAdmission<'a> {
    pub input: &'a VerifiedNativeArtifactInput,
    pub artifact: &'a terminal_codec::CanonicalTerminalArtifact,
    pub program_entry: NativeProgramEntrySettlement<'a>,
    pub native_target: target::NativeTarget,
}

impl sealed::LoweringRequestSealed for ExecutableEntryAdmission<'_> {
    type Output = Option<ValidatedNativeProgramEntrySettlement>;

    fn execute(self) -> Result<Self::Output, Vec<Diagnostic>> {
        entry_receiver::admit_executable_entry(
            self.input,
            self.artifact,
            self.program_entry,
            self.native_target,
        )
    }
}

impl LoweringRequest for ExecutableEntryAdmission<'_> {}

#[cfg(any(test, feature = "test-support"))]
pub mod test_support;
