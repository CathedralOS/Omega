// We publish the immutable Stage 01 native realization proposal
// (`TerminalNativeRealizationProposal`) paired with its authorized artifact
// (`RetainedTerminalArtifact`). Construction lives in `proposal.rs`
// (`RetainedTerminalArtifact::project` / `project_with_cohort_entries`), which
// closes checked provider specializations, binds direct boundary leaves and
// local adapters, settles foreign and installed callback placements and
// registrar imports, validates callback thunk joins, and admits the root
// `NativeScopeSource` before returning. Downstream scope preparation and
// Stage 02 lowering then borrow the settled proposal without re-running joins.

// This module owns Stage 01 proposal projection and scoped boundary-application
// settlement; it does not run reachability traversal or construct
// `AbstractOperationPlan`s.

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
    pub x86_disabled_features: target::X86FeatureSet,
    pub aarch64_features: target::Aarch64FeatureSet,
    pub aarch64_disabled_features: target::Aarch64FeatureSet,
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
    imports: Vec<crate::ComponentImport>, // Admitted independent component imports verified against `scope_source`.
    application: target::NativeApplicationMetadata, // Target application metadata (including foreign shared-library exports).
    scope_source: std::sync::Arc<target_bound_program::NativeScopeSource>, // Admitted root, provider closure, and callback inputs shared by all entry scopes.
    post_terminal_optimizations:
        optimization_selections::PostTerminalOptimizationSelectionProjection, // Selected post-Terminal optimization flags.
    providers: TerminalNativeProviders, // Closed provider plans, native bindings, direct leaves, and x86 feature/FMA selections.
    occurrences: TerminalNativeOccurrences, // Settled callback occurrences, installed interrupt entries, and callback arguments.
    boundary_applications: TerminalNativeBoundaryApplications, // Retained calling applications for boundary settlement.
    package_terminal_authority_permissions:
        Vec<build_providers::acceptance::ServiceTerminalAuthorityPermission>, // Sorted by `(service_schema, requirement_identity)` at projection time.
    package_terminal_authority_permission_identities: terminal_psi::TerminalIdentityTable, // Identity table backing `package_terminal_authority_permissions`.
    behavior_exclusions: native_behavior_exclusions::BehaviorExclusions, // Authored behavior exclusions resolved against the Terminal module.
    target_provider: target_provider_admission::TerminalTargetProviderProposal, // Target-level provider proposal carried forward to emission.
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

struct OffloadedSharedAnalyses(
    std::sync::Mutex<Option<terminal_semantics::module_analyses::ReusableModuleAnalyses>>,
);

impl Drop for OffloadedSharedAnalyses {
    fn drop(&mut self) {
        if let Ok(mut guard) = self.0.lock()
            && let Some(reusable) = guard.take()
        {
            let _ = std::thread::Builder::new()
                .name("omega-drop-analyses".into())
                .spawn(move || drop(reusable));
        }
    }
}

pub struct RetainedTerminalArtifact {
    artifact: psi_authorization::AdmittedTerminalArtifact, // Authorized canonical Terminal artifact.
    native_realization_proposal: TerminalNativeRealizationProposal, // Complete Stage 01 proposal projected from `artifact`.
    shared_analyses: OffloadedSharedAnalyses, // Cached lifetime-free `ModuleAnalyses` for `artifact`, offloaded on drop.
}

impl std::fmt::Debug for RetainedTerminalArtifact {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("RetainedTerminalArtifact")
            .field("artifact", &self.artifact)
            .field(
                "native_realization_proposal",
                &self.native_realization_proposal,
            )
            .finish()
    }
}

impl PartialEq for RetainedTerminalArtifact {
    fn eq(&self, other: &Self) -> bool {
        self.artifact == other.artifact
            && self.native_realization_proposal == other.native_realization_proposal
    }
}

impl Eq for RetainedTerminalArtifact {}

impl RetainedTerminalArtifact {
    /// Decompose this retained artifact into its authorized artifact handle,
    /// Stage 01 realization proposal, and any carried reusable analyses so the
    /// native driver can compact and release `TerminalModule` right after Native 03.
    pub fn into_parts(
        self,
    ) -> (
        psi_authorization::AdmittedTerminalArtifact,
        TerminalNativeRealizationProposal,
        Option<terminal_semantics::module_analyses::ReusableModuleAnalyses>,
    ) {
        let shared = self.take_shared_analyses();
        (self.artifact, self.native_realization_proposal, shared)
    }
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

    pub fn store_shared_analyses(
        &self,
        analyses: terminal_semantics::module_analyses::ReusableModuleAnalyses,
    ) {
        if let Ok(mut guard) = self.shared_analyses.0.lock() {
            *guard = Some(analyses);
        }
    }

    pub fn take_shared_analyses(
        &self,
    ) -> Option<terminal_semantics::module_analyses::ReusableModuleAnalyses> {
        self.shared_analyses
            .0
            .lock()
            .ok()
            .and_then(|mut guard| guard.take())
    }
}
