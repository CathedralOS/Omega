//! Issued target-bound execution and callable records produced by stage 01 and
//! consumed by stage 02 and the native driver.
// Role: capability-gated `PreparedNativeExecution` and `BoundNativeCallable` outputs constructed only by stage 01 via `TargetBindingIssuer`.
use crate::issuer::TargetBindingIssuer;
use crate::{
    NativeExecutionScope, ScopedProviderBindings, ScopedProviderSelection, SelectedProviderAdapter,
    builtins::SelectedCompilerBuiltin,
};
use diagnostics::Diagnostic;

/// A native program whose reachable provider bindings stage 01 completed.
/// Only stage 01 holds the issuer capability needed to construct it.
///
/// ```compile_fail,E0308
/// fn bypass(
///     checked: target_bound_program::ScopedProviderSelection,
///     providers: target_bound_program::ScopedProviderBindings,
/// ) {
///     let _ = target_bound_program::PreparedNativeExecution::from_binding((), checked, providers);
/// }
/// ```
pub struct PreparedNativeExecution {
    checked: ScopedProviderSelection, // Authorized artifact, scope, and verified provider selection.
    providers: ScopedProviderBindings, // External bindings, builtins, and boundary coverage checked against `checked`.
}

impl PreparedNativeExecution {
    pub fn from_binding(
        _issuer: TargetBindingIssuer,
        checked: ScopedProviderSelection,
        providers: ScopedProviderBindings,
    ) -> Result<Self, Vec<Diagnostic>> {
        if providers.boundary_application_coverage.demands()
            != checked.scope().reach().boundary_application_demands()
        {
            return Err(vec![
                Diagnostic::error("native provider coverage belongs to another execution scope")
                    .with_refusal_kind(diagnostics::NativeRefusalKind::NativeProposalInvalid),
            ]);
        }
        let artifact = checked.authorization().artifact();
        if let Some(evidence) = artifact.encoded_evidence() {
            // Validate even dormant seals before any lowering filters the module.
            evidence
                .validate_all(artifact.semantic_module(), artifact.view().identity())
                .map_err(|error| {
                    let message = match error {
                        terminal_codec::EvidenceSealValidationError::ModuleIdentityMismatch => {
                            "operation evidence belongs to another canonical artifact".to_owned()
                        }
                        other @ terminal_codec::EvidenceSealValidationError::Codec(_)
                        | other @ terminal_codec::EvidenceSealValidationError::UnknownSelectedMachine(_)
                        | other @ terminal_codec::EvidenceSealValidationError::DuplicateSeal { .. }
                        | other @ terminal_codec::EvidenceSealValidationError::UnownedSeal { .. }
                        | other @ terminal_codec::EvidenceSealValidationError::SealMismatch { .. } => {
                            format!("canonical operation evidence: {other}")
                        }
                    };
                    vec![
                        Diagnostic::error(message).with_refusal_kind(
                            diagnostics::NativeRefusalKind::NativeProposalInvalid,
                        ),
                    ]
                })?;
        }
        Ok(Self { checked, providers })
    }

    pub const fn checked_providers(&self) -> &ScopedProviderSelection {
        &self.checked
    }

    pub const fn authorization(&self) -> &psi_authorization::AdmittedTerminalArtifact {
        self.checked.authorization()
    }

    pub fn evidence(&self) -> Option<&std::sync::Arc<terminal_codec::EvidenceSeals>> {
        self.authorization().artifact().published_evidence()
    }

    pub fn selection(&self) -> &build_providers::selections::SelectedProviderPlanFacts {
        self.checked.selection()
    }

    pub const fn scope(&self) -> &NativeExecutionScope {
        self.checked.scope()
    }

    pub fn external_bindings(&self) -> &[calling_conventions::ExternalBindingRow] {
        &self.providers.external_bindings
    }

    pub fn demands(&self) -> &[std::sync::Arc<str>] {
        &self.providers.demands
    }

    pub fn compiler_builtins(&self) -> &[SelectedCompilerBuiltin] {
        &self.providers.compiler_builtins
    }

    pub fn local_adapters(&self) -> &[SelectedProviderAdapter] {
        self.scope().local_adapters()
    }

    pub fn boundary_application_coverage(
        &self,
    ) -> &boundary_applications::TerminalBoundaryApplicationCoverage {
        &self.providers.boundary_application_coverage
    }
}

/// An independently lowered callable inheriting the selected providers of its owning execution.
pub struct BoundNativeCallable<'a, Proposal> {
    proposal: &'a Proposal, // Owning native proposal being lowered.
    execution: &'a PreparedNativeExecution, // Parent execution whose provider bindings this callable inherits.
    artifact: &'a terminal_codec::CanonicalTerminalArtifact, // Canonical artifact containing `entry`.
    entry: terminal_psi::TargetMachineCallable,              // Callable entry lowered in isolation.
    scope: NativeExecutionScope, // Private execution scope rooted at `entry`.
    coverage: boundary_applications::TerminalBoundaryApplicationCoverage, // Boundary coverage for `scope`.
}

impl<'a, Proposal> BoundNativeCallable<'a, Proposal> {
    pub fn from_binding(
        _issuer: TargetBindingIssuer,
        proposal: &'a Proposal,
        execution: &'a PreparedNativeExecution,
        artifact: &'a terminal_codec::CanonicalTerminalArtifact,
        entry: terminal_psi::TargetMachineCallable,
        scope: NativeExecutionScope,
        coverage: boundary_applications::TerminalBoundaryApplicationCoverage,
    ) -> Self {
        Self {
            proposal,
            execution,
            artifact,
            entry,
            scope,
            coverage,
        }
    }

    pub fn into_parts(
        self,
    ) -> (
        &'a Proposal,
        &'a PreparedNativeExecution,
        &'a terminal_codec::CanonicalTerminalArtifact,
        terminal_psi::TargetMachineCallable,
        NativeExecutionScope,
        boundary_applications::TerminalBoundaryApplicationCoverage,
    ) {
        (
            self.proposal,
            self.execution,
            self.artifact,
            self.entry,
            self.scope,
            self.coverage,
        )
    }
}
