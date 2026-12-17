// Pre-build (`BuildSourceCustody`) and final checked (`CheckedSourceCustody`) source-consumption custody.
//
// `BuildSourceCustody` tracks the frontend's source file count, admitted build
// execution profile, dependency-generated source custody, and base source-consumption
// commitment while checking the frozen source view. Once the
// immutable typed source is retained, `BuildSourceCustody::seal`
// derives the final `PackageCompilationSubject` and `exact_toolchain_sources`
// without reopening the host filesystem. `package_build_handoff` exports only the
// activation's own generated sources (`own_generated_sources`) bound to the
// compilation's `PackageSourceConsumptionCommitment`.

#[cfg(feature = "legacy-typed-trees")]
use super::derive_package_compilation_subject_from_map;
use super::{
    PackageCompilationSubject, PackageSourceConsumptionCommitment,
    derive_package_compilation_subject,
};
use crate::{PackageBuildHandoff, PackageCompilationInputs};
use diagnostics::Diagnostic;
#[cfg(feature = "legacy-typed-trees")]
use source_compiler::representations::source_state::{FrozenTypedTrees, ProductSourceIdentity};
#[cfg(feature = "legacy-typed-trees")]
use std::sync::Arc;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BuildSourceCustody {
    pub source_file_count: usize,
    pub build_execution_profile: Option<target::TargetProfile>,
    pub generated_source_custody: Vec<(
        source_text::SourceId,
        build_consent::build_output::PackageGeneratedSource,
    )>,
    pub base_source_consumption_commitment: Option<PackageSourceConsumptionCommitment>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum CheckedSourceOwner {
    #[cfg(feature = "legacy-typed-trees")]
    Legacy(ProductSourceIdentity),
    SourceFree([u8; 32]),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckedSourceCustody {
    owner: CheckedSourceOwner,
    build: BuildSourceCustody,
    package_purpose: Option<crate::build_declarations::DependencyPurpose>,
    package_subject: Option<PackageCompilationSubject>,
    exact_toolchain_sources: Vec<(source_text::SourceId, [u8; 32])>,
    // These are the consumer-scoped decisions supplied to this compilation,
    // not nominations reconstructed from names after checking. Retaining them
    // with their source owner lets review describe the exact input decisions.
    accepted_semantic_bindings: Vec<crate::AcceptedSemanticBinding>,
}

impl BuildSourceCustody {
    /// Export the activation's own generated sources bound to the compilation's
    /// source consumption commitment without touching legacy `TypedTrees`.
    pub fn package_build_handoff_from_source_files<'a>(
        &self,
        source_files: impl IntoIterator<Item = &'a source_admission::SourceFile>,
        inputs: &PackageCompilationInputs,
        target: target::TargetProfile,
        own_generated_sources: Vec<build_consent::build_output::PackageGeneratedSource>,
    ) -> Result<PackageBuildHandoff, Vec<Diagnostic>> {
        let subject = derive_package_compilation_subject(
            source_files,
            inputs,
            &self.generated_source_custody,
        )?;
        Ok(PackageBuildHandoff::from_source_consumption(
            subject.root(),
            inputs.compilation_purpose(),
            target,
            self.build_execution_profile,
            subject.dependency_closure().clone(),
            subject.source_consumption_commitment(),
            own_generated_sources,
        ))
    }

    #[cfg(feature = "legacy-typed-trees")]
    #[cfg(feature = "legacy-typed-trees")]
    pub fn package_build_handoff(
        &self,
        program: &source_compiler::representations::source_state::TypedTrees,
        inputs: &PackageCompilationInputs,
        target: target::TargetProfile,
        own_generated_sources: Vec<build_consent::build_output::PackageGeneratedSource>,
    ) -> Result<PackageBuildHandoff, Vec<Diagnostic>> {
        if let Some(source_map) = program.symbols.source_map() {
            let subject = derive_package_compilation_subject_from_map(
                source_map.selected_files(),
                &source_map,
                inputs,
                &self.generated_source_custody,
            )?;
            return Ok(PackageBuildHandoff::from_source_consumption(
                subject.root(),
                inputs.compilation_purpose(),
                target,
                self.build_execution_profile,
                subject.dependency_closure().clone(),
                subject.source_consumption_commitment(),
                own_generated_sources,
            ));
        }
        self.package_build_handoff_from_source_files(
            program.symbols.source_files(),
            inputs,
            target,
            own_generated_sources,
        )
    }

    /// Seal source-consumption custody directly from admitted source files,
    /// exact toolchain source identities, and an owner digest without retaining
    /// legacy `FrozenTypedTrees`.
    pub fn seal_source_free<'a>(
        self,
        source_files: impl IntoIterator<Item = &'a source_admission::SourceFile>,
        exact_toolchain_sources: Vec<(source_text::SourceId, [u8; 32])>,
        owner_token: [u8; 32],
        package_inputs: Option<&PackageCompilationInputs>,
    ) -> Result<CheckedSourceCustody, Vec<Diagnostic>> {
        let package_subject = package_inputs
            .map(|inputs| {
                derive_package_compilation_subject(
                    source_files,
                    inputs,
                    &self.generated_source_custody,
                )
            })
            .transpose()?;
        Ok(CheckedSourceCustody {
            owner: CheckedSourceOwner::SourceFree(owner_token),
            build: self,
            package_purpose: package_inputs.map(PackageCompilationInputs::compilation_purpose),
            package_subject,
            exact_toolchain_sources,
            accepted_semantic_bindings: package_inputs
                .into_iter()
                .flat_map(PackageCompilationInputs::accepted_semantic_bindings)
                .cloned()
                .collect(),
        })
    }

    #[cfg(feature = "legacy-typed-trees")]
    pub fn seal(
        self,
        program: &Arc<FrozenTypedTrees>,
        package_inputs: Option<&PackageCompilationInputs>,
    ) -> Result<CheckedSourceCustody, Vec<Diagnostic>> {
        let package_subject = package_inputs
            .map(|inputs| match program.symbols.source_map() {
                Some(source_map) => derive_package_compilation_subject_from_map(
                    source_map.selected_files(),
                    &source_map,
                    inputs,
                    &self.generated_source_custody,
                ),
                None => derive_package_compilation_subject(
                    program.symbols.source_files(),
                    inputs,
                    &self.generated_source_custody,
                ),
            })
            .transpose()?;
        let exact_toolchain_sources = program
            .symbols
            .toolchain_source_identities()
            .map(<[(source_text::SourceId, [u8; 32])]>::to_vec)
            .map_err(|reason| vec![Diagnostic::error(reason)])?;
        Ok(CheckedSourceCustody {
            owner: CheckedSourceOwner::Legacy(ProductSourceIdentity::new(program)),
            build: self,
            package_purpose: package_inputs.map(PackageCompilationInputs::compilation_purpose),
            package_subject,
            exact_toolchain_sources,
            accepted_semantic_bindings: package_inputs
                .into_iter()
                .flat_map(PackageCompilationInputs::accepted_semantic_bindings)
                .cloned()
                .collect(),
        })
    }
}

impl CheckedSourceCustody {
    pub fn accepted_semantic_binding(
        &self,
        role: crate::AcceptedSemanticBindingRole,
    ) -> Option<&crate::AcceptedSemanticBinding> {
        self.accepted_semantic_bindings
            .iter()
            .find(|binding| binding.role() == role)
    }

    pub fn is_source_free(&self) -> bool {
        matches!(self.owner, CheckedSourceOwner::SourceFree(_))
    }

    /// Source consumption records do not certify semantic acceptance. Their
    /// exact owner must still match the source the route independently judged.
    #[cfg(feature = "legacy-typed-trees")]
    pub fn require_owner(&self, program: &Arc<FrozenTypedTrees>) -> Result<(), Diagnostic> {
        let matches = match &self.owner {
            CheckedSourceOwner::Legacy(identity) => identity.is_for(program),
            CheckedSourceOwner::SourceFree(_) => false,
        };
        if !matches {
            return Err(Diagnostic::error(
                "source consumption custody belongs to another typed source owner",
            )
            .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid));
        }
        Ok(())
    }

    /// Verify that a source-free custody record matches `owner_token`, failing
    /// closed on legacy-sealed custody or mismatched tokens.
    pub fn require_source_free_owner(&self, owner_token: [u8; 32]) -> Result<(), Diagnostic> {
        let matches =
            matches!(self.owner, CheckedSourceOwner::SourceFree(token) if token == owner_token);
        if !matches {
            return Err(Diagnostic::error(
                "source consumption custody belongs to another source-free owner",
            )
            .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid));
        }
        Ok(())
    }

    #[cfg(feature = "legacy-typed-trees")]
    pub fn source_identity(&self) -> Option<&ProductSourceIdentity> {
        match &self.owner {
            CheckedSourceOwner::Legacy(identity) => Some(identity),
            CheckedSourceOwner::SourceFree(_) => None,
        }
    }

    pub const fn source_file_count(&self) -> usize {
        self.build.source_file_count
    }

    pub const fn package_subject(&self) -> Option<&PackageCompilationSubject> {
        self.package_subject.as_ref()
    }

    pub const fn package_identity(&self) -> Option<semantic_vocabulary::PackageKeyIdentity> {
        match self.package_subject.as_ref() {
            Some(subject) => Some(subject.root()),
            None => None,
        }
    }

    pub const fn dependency_closure(&self) -> Option<&crate::PackageDependencyClosure> {
        match self.package_subject.as_ref() {
            Some(subject) => Some(subject.dependency_closure()),
            None => None,
        }
    }

    pub const fn source_consumption_commitment(
        &self,
    ) -> Option<PackageSourceConsumptionCommitment> {
        match self.package_subject.as_ref() {
            Some(subject) => Some(subject.source_consumption_commitment()),
            None => None,
        }
    }

    pub const fn base_source_consumption_commitment(
        &self,
    ) -> Option<PackageSourceConsumptionCommitment> {
        self.build.base_source_consumption_commitment
    }

    pub fn exact_toolchain_sources(&self) -> &[(source_text::SourceId, [u8; 32])] {
        &self.exact_toolchain_sources
    }

    pub fn accepted_semantic_bindings(&self) -> &[crate::AcceptedSemanticBinding] {
        &self.accepted_semantic_bindings
    }

    pub fn package_build_handoff(
        &self,
        selected_target: Option<target::TargetProfile>,
        own_generated_sources: Vec<build_consent::build_output::PackageGeneratedSource>,
    ) -> Result<PackageBuildHandoff, &'static str> {
        let subject = self
            .package_subject
            .as_ref()
            .ok_or("generated-source bundles require package-aware compilation")?;
        let target =
            selected_target.ok_or("generated-source bundles require one selected target")?;
        Ok(PackageBuildHandoff::from_checked(
            subject.root(),
            self.package_purpose
                .ok_or("generated-source bundles require a checked package purpose")?,
            target,
            self.build.build_execution_profile,
            subject.dependency_closure().clone(),
            subject.source_consumption_commitment(),
            own_generated_sources,
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn build() -> BuildSourceCustody {
        BuildSourceCustody {
            source_file_count: 0,
            build_execution_profile: None,
            generated_source_custody: Vec::new(),
            base_source_consumption_commitment: None,
        }
    }

    #[cfg(feature = "legacy-typed-trees")]
    #[test]
    fn source_seal_binds_the_exact_frozen_owner_without_claiming_a_verdict() {
        let program = Arc::new(FrozenTypedTrees::from(
            source_compiler::representations::source_state::TypedTrees::default(),
        ));
        let other = Arc::new(program.as_ref().clone());
        let seal = build().seal(&program, None).unwrap();
        assert!(seal.require_owner(&program).is_ok());
        assert!(seal.require_owner(&other).is_err());
        assert_eq!(seal, seal.clone());
        assert_ne!(seal, build().seal(&other, None).unwrap());
        assert!(seal.package_subject().is_none());
        assert!(seal.exact_toolchain_sources().is_empty());
    }

    #[test]
    fn source_free_seal_binds_owner_and_fails_closed_across_modes() {
        let token = [42u8; 32];
        let other_token = [99u8; 32];
        let seal = build()
            .seal_source_free(std::iter::empty(), Vec::new(), token, None)
            .unwrap();
        assert!(seal.is_source_free());
        #[cfg(feature = "legacy-typed-trees")]
        assert!(seal.source_identity().is_none());
        assert!(seal.require_source_free_owner(token).is_ok());
        assert!(seal.require_source_free_owner(other_token).is_err());

        // Cross-mode check against a legacy FrozenTypedTrees fails closed.
        #[cfg(feature = "legacy-typed-trees")]
        {
            let program = Arc::new(FrozenTypedTrees::from(
                source_compiler::representations::source_state::TypedTrees::default(),
            ));
            assert!(seal.require_owner(&program).is_err());

            // Legacy seal fails closed against source-free owner checks.
            let legacy_seal = build().seal(&program, None).unwrap();
            assert!(!legacy_seal.is_source_free());
            assert!(legacy_seal.require_source_free_owner(token).is_err());
        }
    }
}
