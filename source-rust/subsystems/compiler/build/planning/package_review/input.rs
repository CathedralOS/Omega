//! Owners retained only while deriving the policy of a checked occurrence.
use diagnostics::Diagnostic;
#[cfg(feature = "legacy-typed-trees")]
use source_compiler::publication::AcceptedTerminalSource;
#[cfg(feature = "legacy-typed-trees")]
use source_compiler::representations::source_state::TypedTrees;

#[cfg(feature = "legacy-typed-trees")]
pub(super) struct PolicySource<'a> {
    pub(super) carried_types: super::carried_types::CarriedTypes,
    pub(super) declarations: &'a source_compiler::CheckedPackageDeclarations,
    pub(super) accepted: &'a AcceptedTerminalSource,
    pub(super) sources: &'a package_compilation::CheckedSourceCustody,
    pub(super) restricted_build_requests: Vec<package_compilation::RestrictedBuildRequest>,
    pub(super) evaluation: &'a crate::build_execution::EvaluatedBuild,
}

#[cfg(feature = "legacy-typed-trees")]
impl<'a> PolicySource<'a> {
    pub(super) fn checked(
        declarations: &'a source_compiler::CheckedPackageDeclarations,
        sources: &'a package_compilation::CheckedSourceCustody,
        product: &'a crate::PlannedProduct,
        inputs: &package_compilation::PackageCompilationInputs,
        target: target::TargetProfile,
    ) -> Result<Self, Vec<Diagnostic>> {
        let accepted = declarations.accepted()?;
        sources
            .require_owner(accepted.source())
            .map_err(|diagnostic| vec![diagnostic])?;
        if accepted.is_invocation() || sources.package_identity().is_none() {
            return Err(vec![
                Diagnostic::error("package review requires a complete checked package")
                    .with_refusal_kind(diagnostics::BuildRefusalKind::PackageReviewInvalid),
            ]);
        }
        Ok(Self {
            carried_types: super::carried_types::CarriedTypes::new(inputs, target)?,
            declarations,
            accepted,
            sources,
            restricted_build_requests: product.reviewed_build_requests(target)?,
            evaluation: product.evaluated(),
        })
    }
    pub(super) fn typed(&self) -> &'a TypedTrees {
        self.accepted.source()
    }
    pub(super) fn sources(&self) -> &'a package_compilation::CheckedSourceCustody {
        self.sources
    }
    pub(super) fn accepted(&self) -> &'a AcceptedTerminalSource {
        self.accepted
    }
    pub(super) fn build(&self) -> &crate::build_evaluation_result::ComputedBuildConfig {
        &self.evaluation.configuration
    }
}

/// Source-free package review input backed by `TerminalModule` + source-free
/// `CheckedSourceCustody` without retaining `AcceptedTerminalSource` / `TypedTrees`.
#[allow(dead_code)]
pub(super) struct SourceFreePolicySource<'a> {
    pub(super) carried_types: super::carried_types::CarriedTypes,
    pub(super) module: &'a terminal_psi::TerminalModule,
    pub(super) sources: &'a package_compilation::CheckedSourceCustody,
    pub(super) source_map: Option<&'a source_compiler::representations::source_inputs::SourceMap>,
    pub(super) restricted_build_requests: Vec<package_compilation::RestrictedBuildRequest>,
    pub(super) evaluation: &'a crate::build_execution::EvaluatedBuild,
}

#[allow(dead_code)]
impl<'a> SourceFreePolicySource<'a> {
    /// Construct a source-free package review input directly from Stage 07's
    /// [`source_compiler::publication::AcceptedTerminalSummary`] without touching
    /// legacy `AcceptedTerminalSource` or `TypedTrees`.
    pub(super) fn from_accepted_summary(
        summary: &'a source_compiler::publication::AcceptedTerminalSummary,
        owner_token: [u8; 32],
        sources: &'a package_compilation::CheckedSourceCustody,
        product: &'a crate::PlannedProduct,
        inputs: &package_compilation::PackageCompilationInputs,
        target: target::TargetProfile,
    ) -> Result<Self, Vec<Diagnostic>> {
        Self::checked(
            summary.module(),
            summary.is_invocation(),
            owner_token,
            sources,
            summary.source_map().map(std::sync::Arc::as_ref),
            product,
            inputs,
            target,
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn checked(
        module: &'a terminal_psi::TerminalModule,
        is_invocation: bool,
        owner_token: [u8; 32],
        sources: &'a package_compilation::CheckedSourceCustody,
        source_map: Option<&'a source_compiler::representations::source_inputs::SourceMap>,
        product: &'a crate::PlannedProduct,
        inputs: &package_compilation::PackageCompilationInputs,
        target: target::TargetProfile,
    ) -> Result<Self, Vec<Diagnostic>> {
        sources
            .require_source_free_owner(owner_token)
            .map_err(|diagnostic| vec![diagnostic])?;
        if is_invocation || sources.package_identity().is_none() {
            return Err(vec![
                Diagnostic::error("package review requires a complete checked package")
                    .with_refusal_kind(diagnostics::BuildRefusalKind::PackageReviewInvalid),
            ]);
        }
        Ok(Self {
            carried_types: super::carried_types::CarriedTypes::new(inputs, target)?,
            module,
            sources,
            source_map,
            restricted_build_requests: product.reviewed_build_requests(target)?,
            evaluation: product.evaluated(),
        })
    }

    pub(super) fn module(&self) -> &'a terminal_psi::TerminalModule {
        self.module
    }

    pub(super) fn sources(&self) -> &'a package_compilation::CheckedSourceCustody {
        self.sources
    }

    pub(super) fn source_map(
        &self,
    ) -> Option<&'a source_compiler::representations::source_inputs::SourceMap> {
        self.source_map
    }

    pub(super) fn build(&self) -> &crate::build_evaluation_result::ComputedBuildConfig {
        &self.evaluation.configuration
    }
}
