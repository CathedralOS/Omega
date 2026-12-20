// Tracks pre-build (`BuildSourceCustody`) and sealed (`CheckedSourceCustody`) source-consumption custody and mints `PackageBuildHandoff` bundles without reopening the host filesystem.

use super::{
    PackageCompilationSubject, PackageSourceConsumptionCommitment,
    derive_package_compilation_subject,
};
use crate::{PackageBuildHandoff, PackageCompilationInputs};
use diagnostics::Diagnostic;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BuildSourceCustody {
    pub source_file_count: usize,
    pub build_execution_profile: Option<target::TargetProfile>, // Host profile under which Build ran, if any.
    pub generated_source_custody: Vec<(
        source_text::SourceId,
        build_consent::build_output::PackageGeneratedSource,
    )>, // Dependency- and root-generated files admitted into the checked view.
    pub base_source_consumption_commitment: Option<PackageSourceConsumptionCommitment>, // Pre-extension commitment captured before generated files.
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckedSourceCustody {
    owner_token: [u8; 32], // Fingerprint of the checked program that owns these sources.
    build: BuildSourceCustody,
    package_purpose: Option<crate::build_declarations::DependencyPurpose>,
    package_subject: Option<PackageCompilationSubject>, // `Some` for package-aware compilations; `None` for standalone runs.
    exact_toolchain_sources: Vec<(source_text::SourceId, [u8; 32])>,
    // These are the consumer-scoped decisions supplied to this compilation,
    // not nominations reconstructed from names after checking. Retaining them
    // with their source owner lets review describe the exact input decisions.
    accepted_semantic_bindings: Vec<crate::AcceptedSemanticBinding>,
}

impl BuildSourceCustody {
    /// Export the activation's own generated sources bound to the compilation's
    /// source consumption commitment.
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

    /// Seal source-consumption custody directly from admitted source files,
    /// exact toolchain source identities, and the checked program fingerprint.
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
            owner_token,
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

    /// Require the fingerprint of the program that sealed this custody record.
    pub fn require_source_free_owner(&self, owner_token: [u8; 32]) -> Result<(), Diagnostic> {
        if self.owner_token != owner_token {
            return Err(Diagnostic::error(
                "source consumption custody belongs to another source-free owner",
            )
            .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid));
        }
        Ok(())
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

    #[test]
    fn source_custody_binds_the_full_program_fingerprint() {
        let token = [42u8; 32];

        let seal = build()
            .seal_source_free(std::iter::empty(), Vec::new(), token, None)
            .unwrap();
        assert!(seal.require_source_free_owner(token).is_ok());
        for byte_index in 0..token.len() {
            let mut other_token = token;
            other_token[byte_index] ^= 1;
            assert!(seal.require_source_free_owner(other_token).is_err());
        }
    }
}
