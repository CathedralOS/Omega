/*
  Preparing native code must not drop selected providers, callbacks or the
  program entry. Publish this proposal only after their canonical joins pass;
  scope preparation then borrows the complete immutable result.
*/
use diagnostics::Diagnostic;
use provider_correspondence::callbacks::TerminalCallbackOccurrenceProposal;
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalNativeProviders {
    pub direct_boundary_leaves: Vec<direct_boundary_bindings::DirectBoundaryLeaf>,
    pub native_bindings: native_binding_admission::RetainedNativeBindings,
    pub selection: std::sync::Arc<build_providers::selections::SelectedProviderPlanFacts>,
    pub checked_adapters: target_bound_program::SelectedProviderAdapters,
    pub external_bindings: Vec<calling_conventions::ExternalBindingRow>,
    pub intrinsic_executions:
        Vec<Vec<Option<native_intrinsics::CompilerIntrinsicExecutionIdentity>>>,
    pub x86_features: target::X86FeatureSet,
    pub x86_scalar_fma: Option<target::AdmittedX86ScalarFmaProvider>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalNativeOccurrences {
    pub callbacks: std::sync::Arc<[TerminalCallbackOccurrenceProposal]>,
    pub installed_interrupts: Vec<provider_admission::InstalledInterruptNativeEntryProposal>,
    pub callback_arguments: Option<Vec<provider_admission::NativeCallbackArgumentProposal>>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalNativeBoundaryApplications {
    pub calling: Vec<calling_conventions::BoundaryCallingApplication>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct TerminalNativeBodyProposal {
    providers: TerminalNativeProviders,
    occurrences: TerminalNativeOccurrences,
    boundary_applications: TerminalNativeBoundaryApplications,
    behavior_exclusions: native_behavior_exclusions::BehaviorExclusions,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalNativeRealizationProposal {
    imports: Vec<crate::ComponentImport>,
    application: target::NativeApplicationMetadata,
    scope_source: std::sync::Arc<target_bound_program::NativeScopeSource>,
    post_terminal_optimizations:
        optimization_selections::PostTerminalOptimizationSelectionProjection,
    providers: TerminalNativeProviders,
    occurrences: TerminalNativeOccurrences,
    boundary_applications: TerminalNativeBoundaryApplications,
    package_terminal_authority_permissions:
        Vec<build_providers::acceptance::ServiceTerminalAuthorityPermission>,
    package_terminal_authority_permission_identities: terminal_psi::TerminalIdentityTable,
    behavior_exclusions: native_behavior_exclusions::BehaviorExclusions,
    target_provider: target_provider_admission::TerminalTargetProviderProposal,
}

impl TerminalNativeRealizationProposal {
    pub fn component_imports(&self) -> &[crate::ComponentImport] {
        &self.imports
    }

    pub fn target_profile(&self) -> target::TargetProfile {
        self.scope_source.root().target()
    }

    pub fn target_provider_proposals(
        &self,
    ) -> &[target_provider_admission::TerminalTargetProviderProposal] {
        std::slice::from_ref(&self.target_provider)
    }

    pub const fn x86_scalar_fma(&self) -> Option<target::AdmittedX86ScalarFmaProvider> {
        self.providers.x86_scalar_fma
    }

    pub fn native_target(&self) -> target::NativeTarget {
        self.target_profile().native_target()
    }

    pub const fn application(&self) -> &target::NativeApplicationMetadata {
        &self.application
    }

    pub fn program_entry(&self) -> Option<&crate::ValidatedNativeProgramEntrySettlement> {
        self.scope_source.root().program()
    }

    /// Target callable named by the checked program entry and its optional physical adapter.
    pub fn root_callable(&self) -> terminal_psi::TargetMachineCallable {
        self.scope_source.root().callable()
    }

    pub const fn scope_source(&self) -> &std::sync::Arc<target_bound_program::NativeScopeSource> {
        &self.scope_source
    }

    pub fn settle_scoped_boundary_applications(
        &self,
        artifact: &terminal_codec::CanonicalTerminalArtifact,
        scope: &crate::NativeExecutionScope,
        selection: &build_providers::selections::SelectedProviderPlanFacts,
        provenance: &[provider_correspondence::CompilerIntrinsicPlanProvenance<'_>],
    ) -> Result<boundary_applications::TerminalBoundaryApplicationCoverage, Vec<Diagnostic>> {
        let coverage = crate::settlement::boundary_application_settlement::settle(
            artifact,
            selection,
            provenance,
            &self.boundary_applications().calling,
            &self.providers().native_bindings,
            Some(self.target_profile()),
            scope,
        )?;
        crate::settlement::comparison_settlement::settle_comparison_occurrences(
            artifact.semantic_module(),
            selection,
            &coverage,
            scope.reach().machines(),
        )?;
        Ok(coverage)
    }

    pub const fn post_terminal_optimizations(
        &self,
    ) -> &optimization_selections::PostTerminalOptimizationSelectionProjection {
        &self.post_terminal_optimizations
    }

    pub const fn providers(&self) -> &TerminalNativeProviders {
        &self.providers
    }

    pub const fn occurrences(&self) -> &TerminalNativeOccurrences {
        &self.occurrences
    }

    pub const fn boundary_applications(&self) -> &TerminalNativeBoundaryApplications {
        &self.boundary_applications
    }

    pub fn package_terminal_authority_permissions(
        &self,
    ) -> &[build_providers::acceptance::ServiceTerminalAuthorityPermission] {
        &self.package_terminal_authority_permissions
    }

    pub const fn package_terminal_authority_permission_identities(
        &self,
    ) -> &terminal_psi::TerminalIdentityTable {
        &self.package_terminal_authority_permission_identities
    }

    pub const fn behavior_exclusions(&self) -> &native_behavior_exclusions::BehaviorExclusions {
        &self.behavior_exclusions
    }
}

mod proposal;

pub use proposal::{NativeRootNomination, TerminalNativeProposalRequest};

#[derive(Debug, PartialEq, Eq)]
pub struct RetainedTerminalArtifact {
    artifact: psi_authorization::AdmittedTerminalArtifact,
    native_realization_proposal: TerminalNativeRealizationProposal,
}

impl RetainedTerminalArtifact {
    pub fn artifact(&self) -> &terminal_codec::CanonicalTerminalArtifact {
        self.artifact.artifact()
    }

    pub fn shared_artifact(&self) -> &std::sync::Arc<terminal_codec::CanonicalTerminalArtifact> {
        self.artifact.shared_artifact()
    }

    pub const fn authorization(&self) -> &psi_authorization::AdmittedTerminalArtifact {
        &self.artifact
    }

    pub const fn native_realization_proposal(&self) -> &TerminalNativeRealizationProposal {
        &self.native_realization_proposal
    }
}
