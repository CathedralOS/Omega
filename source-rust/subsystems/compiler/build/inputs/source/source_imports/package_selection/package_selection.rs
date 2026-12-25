// We validate a package-scoped file import against `PackageCompilationInputs`
// under the requesting stage's dependency grants, and map each source instance's
// `DependencyScope` to its owning package's `DependencyPurpose`.
//
// `ReconciledPackageImportRequest::exact_file` checks package ownership and
// dependency-Build prohibition both before and after `files::captured_file`
// canonicalizes symlinks. Checking both paths guarantees that a captured symlink
// inside package A cannot smuggle a file owned by package B or a dependency's
// Build-only entry.

// Provenance: target entry-contract seeding lives in `entry_contract_seed.rs`,
// and pre-closure target projection lives in `source_targets.rs`.

use crate::PackageCompilationInputs;
use crate::build_declarations::DependencyPurpose;
use crate::source_assembly::RecordedPath;
use diagnostics::Diagnostic;
use source_provenance::DependencyScope;
use std::path::{Path, PathBuf};

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub(crate) struct ReconciledPackageImportRequest {
    pub(super) package: semantic_vocabulary::PackageKeyIdentity, // Owning package expected to hold the resolved file.
    pub(super) expected_root: RecordedPath, // Admitted source root for `package`.
    pub(super) relative_path: RecordedPath, // Package-relative `.omg` path from the authored import.
    dependency_build_forbidden: bool, // True for foreign-package imports so dependency Build files cannot be loaded.
    requesting_source: RecordedPath,  // Importing file path, kept only for refusal diagnostics.
}

impl ReconciledPackageImportRequest {
    pub(super) fn file(
        package: semantic_vocabulary::PackageKeyIdentity,
        root: &Path,
        relative: &str,
        requester: &Path,
        foreign: bool,
    ) -> Self {
        Self {
            package,
            expected_root: RecordedPath::from(root),
            relative_path: RecordedPath::from(relative),
            dependency_build_forbidden: foreign,
            requesting_source: RecordedPath::from(requester),
        }
    }

    pub(super) fn exact_file(
        &self,
        packages: &PackageCompilationInputs,
    ) -> Result<Option<PathBuf>, Vec<Diagnostic>> {
        let selected = self.expected_root.join(&self.relative_path);
        self.reject_dependency_build_import(&selected, packages)?;
        self.reject_foreign_source_owner(&selected, packages)?;
        let resolved = super::files::captured_file(
            &self.expected_root,
            &self.relative_path,
            packages.source_filesystem(),
        )?;
        if let Some(path) = &resolved
            && path != &selected
        {
            self.reject_foreign_source_owner(path, packages)?;
            self.reject_dependency_build_import(path, packages)?;
        }
        Ok(resolved)
    }

    fn reject_foreign_source_owner(
        &self,
        resolved: &Path,
        packages: &PackageCompilationInputs,
    ) -> Result<(), Vec<Diagnostic>> {
        if packages.package_for_source(resolved) != Some(self.package) {
            return Err(vec![Diagnostic::error(format!(
                "package source {} belongs to a different reconciled package than the import requested",
                resolved.display(),
            )).with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid)]);
        }
        Ok(())
    }

    fn reject_dependency_build_import(
        &self,
        resolved: &Path,
        packages: &PackageCompilationInputs,
    ) -> Result<(), Vec<Diagnostic>> {
        if self.dependency_build_forbidden && packages.dependency_build_file(self.package, resolved)
        {
            return Err(vec![
                Diagnostic::error(format!(
                    "package import in {} may not load dependency build file {}",
                    self.requesting_source.display(),
                    resolved.display(),
                ))
                .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
            ]);
        }
        Ok(())
    }
}

pub(crate) fn source_import_scope(
    packages: &PackageCompilationInputs,
    instance_scope: DependencyScope,
    source_path: &Path,
) -> DependencyPurpose {
    let requested = match instance_scope {
        DependencyScope::Product => DependencyPurpose::Product,
        DependencyScope::Build => DependencyPurpose::Build,
    };
    packages
        .package_for_source(source_path)
        .map_or(DependencyPurpose::Product, |requester| {
            packages.declaration_selection_purpose(requester, requested)
        })
}
