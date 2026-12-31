// We resolve an authored `use` filename in its owning package, a directly granted
// dependency, or the installed `{omega}` toolchain roots (`build/` in Build scope,
// `compiler/` in both Build and Product scopes, `language/core/` otherwise).
//
// `FileImport::standalone` and `FileImport::reconciled` classify each import into
// an immediately selected captured file (`FileSelection::Selected`), a deferred
// package request (`FileSelection::Package`) checked against `PackageCompilationInputs`,
// or an unbound placeholder (`FileSelection::Unbound`). Every captured lookup runs
// through `captured_file`, which canonicalizes symlinks inside the mounted
// `SourceFileSystem` and rejects any target that escapes its package root, so
// every spelling of a file selects its single admitted source.

// Scope boundary: in `Build` scope, a missing `{omega}/build/` file or a missing
// direct dependency returns `FileSelection::Unbound` rather than failing upfront,
// because the same written import may be satisfied by a designated Product operand
// or deferred until an ordinary Build use demands it. `Product` scope fails closed
// immediately.

// Provenance: Product-operand file lookup lives in `product_operand.rs`; unit tests
// for captured roots, symlinks, and generated-file collisions live in
// `capture_tests.rs` and `generated_tests.rs`.

mod admitted;
mod core_files;
pub(crate) use core_files::{CoreFiles, SharedCoreFiles};
mod product_operand;
pub(crate) use admitted::build_product_file_imports;
pub(crate) use product_operand::product_file_sources;

use super::bindings::{ImportOccurrence, PendingPackageImport, ResolvedSourceImport};
use super::package_selection::ReconciledPackageImportRequest;
use crate::PackageCompilationInputs;
use crate::build_declarations::DependencyPurpose;
use build_consent::source_acquisition::capture::SourceFileSystem;
use diagnostics::Diagnostic;
use semantic_vocabulary::PackageKeyIdentity;
use source_compiler::{ParsedSourceSummary, SourceImport};
use source_provenance::DependencyScope;
use std::path::{Path, PathBuf};

pub(super) struct FileImport<'a> {
    pub root: Option<&'a str>, // `None` for package-local imports; `Some("omega")` or a dependency alias for rooted imports.
    pub path: &'a str,         // Package-relative `.omg` path spelling from the `use` statement.
    pub alias: &'a str,        // Local binding name introduced in the importing source.
    import: &'a SourceImport,
    source: &'a ParsedSourceSummary,
    core_files: Option<&'a core_files::CoreFiles>,
    build_library_files: Option<&'a core_files::CoreFiles>,
    compiler_library_files: Option<&'a core_files::CoreFiles>,
}

pub(super) enum FileSelection {
    Selected(ResolvedSourceImport), // Resolved directly to a canonical path in a mounted capture.
    Package(PendingPackageImport), // Deferred to reconciled package-graph checks and target handoffs.
    Unbound, // Ignored in this scope or left pending for Build-time admission.
}

impl<'a> FileImport<'a> {
    pub fn from(source: &'a ParsedSourceSummary, import: &'a SourceImport) -> Self {
        Self {
            root: import.target.root.as_deref(),
            path: &import.target.path,
            alias: &import.target.alias,
            import,
            source,
            core_files: None,
            build_library_files: None,
            compiler_library_files: None,
        }
    }

    pub(super) fn with_core_files(mut self, files: Option<&'a core_files::CoreFiles>) -> Self {
        self.core_files = files;
        self
    }

    pub(super) fn with_build_library_files(
        mut self,
        files: Option<&'a core_files::CoreFiles>,
    ) -> Self {
        self.build_library_files = files;
        self
    }

    pub(super) fn with_compiler_library_files(
        mut self,
        files: Option<&'a core_files::CoreFiles>,
    ) -> Self {
        self.compiler_library_files = files;
        self
    }

    fn occurrence(&self) -> ImportOccurrence {
        let spelling = self.root.map_or_else(
            || self.path.to_owned(),
            |root| format!("{{{root}}}/{}", self.path),
        );
        ImportOccurrence::file(
            self.source.source_id,
            self.import,
            spelling,
            self.alias,
            self.root,
        )
    }

    fn error(&self, message: String) -> Vec<Diagnostic> {
        vec![
            Diagnostic::error(message)
                .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid)
                .with_source_span(source_text::SourceSpan::new(
                    self.source.source_id,
                    self.import.span,
                )),
        ]
    }

    fn lookup_captured(
        &self,
        root: &Path,
        relative: &str,
        filesystem: &SourceFileSystem,
    ) -> Result<Option<PathBuf>, Vec<Diagnostic>> {
        match self
            .core_files
            .and_then(|files| files.resolve(root, relative))
            .or_else(|| {
                self.build_library_files
                    .and_then(|files| files.resolve(root, relative))
            })
            .or_else(|| {
                self.compiler_library_files
                    .and_then(|files| files.resolve(root, relative))
            }) {
            Some(path) => Ok(Some(path)),
            None => captured_file(root, Path::new(relative), filesystem),
        }
    }

    fn select_captured(
        &self,
        root: &Path,
        relative: &str,
        filesystem: &SourceFileSystem,
    ) -> Result<FileSelection, Vec<Diagnostic>> {
        let selected = self.lookup_captured(root, relative, filesystem)?;
        let Some(path) = selected else {
            if self.source.scope == DependencyScope::Build {
                return Ok(FileSelection::Unbound);
            }
            return Err(self.error(format!(
                "no admitted logical file `{}` in {}",
                relative,
                root.display()
            )));
        };
        Ok(FileSelection::Selected(ResolvedSourceImport {
            occurrence: self.occurrence(),
            path: path.into(),
        }))
    }

    /// Selects a captured file and always fails closed when absent, in both
    /// `Build` and `Product` scopes (never leaving missing `{omega}/compiler/`
    /// imports unbound or searching project/Git fallbacks).
    fn select_captured_fail_closed(
        &self,
        root: &Path,
        relative: &str,
        filesystem: &SourceFileSystem,
    ) -> Result<FileSelection, Vec<Diagnostic>> {
        let Some(path) = self.lookup_captured(root, relative, filesystem)? else {
            return Err(self.error(format!(
                "no admitted toolchain compiler library `{}` in {}",
                relative,
                root.display()
            )));
        };
        Ok(FileSelection::Selected(ResolvedSourceImport {
            occurrence: self.occurrence(),
            path: path.into(),
        }))
    }

    fn toolchain(&self, filesystem: &SourceFileSystem) -> Result<FileSelection, Vec<Diagnostic>> {
        if self.source.scope == DependencyScope::Build
            && let Some(relative) = self.path.strip_prefix("build/")
        {
            return self.select_captured(&super::bundled_build_root()?, relative, filesystem);
        }
        if let Some(relative) = self.path.strip_prefix("compiler/") {
            return self.select_captured_fail_closed(
                &super::bundled_compiler_root()?,
                relative,
                filesystem,
            );
        }
        let relative = core_relative_path(self.path).map_err(|reason| self.error(reason.into()))?;
        self.select_captured(&super::bundled_core_root()?, relative, filesystem)
    }

    fn unavailable(&self, purpose: DependencyPurpose) -> Result<FileSelection, Vec<Diagnostic>> {
        let root = self
            .root
            .expect("only a rooted import waits for a dependency");
        if purpose == DependencyPurpose::Build {
            return Ok(FileSelection::Unbound);
        }
        Err(self.error(format!(
            "no direct {} dependency named `{root}` supplies `{}`",
            purpose.name(),
            self.path
        )))
    }

    fn package(
        &self,
        inputs: &PackageCompilationInputs,
        package: PackageKeyIdentity,
        foreign: bool,
    ) -> Result<FileSelection, Vec<Diagnostic>> {
        let root = inputs
            .package_root(package)
            .ok_or_else(|| self.error("imported package has no admitted source root".into()))?;
        let request = ReconciledPackageImportRequest::file(
            package,
            root,
            self.path,
            &self.source.path,
            foreign,
        );
        Ok(FileSelection::Package(PendingPackageImport {
            occurrence: self.occurrence(),
            scope: self.source.scope,
            request,
        }))
    }

    pub fn standalone(
        &self,
        current_root: Option<&Path>,
        mounted: Option<&PackageCompilationInputs>,
        filesystem: &SourceFileSystem,
    ) -> Result<FileSelection, Vec<Diagnostic>> {
        if !self.import.used_in(self.source.scope) {
            return Ok(FileSelection::Unbound);
        }
        if self.root == Some("omega") {
            return self.toolchain(filesystem);
        }
        let current_root = current_root.ok_or_else(|| {
            self.error(format!(
                "file import `{}` has no admitted package root",
                self.import.target
            ))
        })?;
        match self.root {
            Some(_) if let Some(inputs) = mounted => self.package(inputs, inputs.root(), true),
            Some(_) => self.unavailable(match self.source.scope {
                DependencyScope::Build => DependencyPurpose::Build,
                DependencyScope::Product => DependencyPurpose::Product,
            }),
            None => self.select_captured(current_root, self.path, filesystem),
        }
    }

    pub fn reconciled(
        &self,
        inputs: &PackageCompilationInputs,
        requester: Option<PackageKeyIdentity>,
        purpose: DependencyPurpose,
        contract_root: Option<&Path>,
        filesystem: &SourceFileSystem,
    ) -> Result<FileSelection, Vec<Diagnostic>> {
        if !self.import.used_in(self.source.scope) {
            return Ok(FileSelection::Unbound);
        }
        if self.root == Some("omega") {
            return self.toolchain(filesystem);
        }
        let Some(requester) = requester else {
            let core = super::bundled_core_root()?;
            let root = contract_root
                .or_else(|| {
                    self.source
                        .path
                        .starts_with(&core)
                        .then_some(core.as_path())
                })
                .ok_or_else(|| self.error("file import has no admitted package owner".into()))?;
            return self.standalone(Some(root), None, filesystem);
        };
        let Some(owner) = self.package_owner(inputs, requester, purpose)? else {
            return Ok(FileSelection::Unbound);
        };
        self.package(inputs, owner, self.root.is_some())
    }

    fn package_owner(
        &self,
        inputs: &PackageCompilationInputs,
        requester: PackageKeyIdentity,
        purpose: DependencyPurpose,
    ) -> Result<Option<PackageKeyIdentity>, Vec<Diagnostic>> {
        let Some(root) = self.root else {
            return Ok(Some(requester));
        };
        if let Some(target) = inputs.dependency_target_for_purpose(requester, purpose, root) {
            return Ok(Some(target));
        }
        // The same written import may be used by a designated Product operand.
        // A missing host dependency stays pending until an ordinary Build use demands it.
        if purpose == DependencyPurpose::Build {
            return Ok(None);
        }
        if inputs
            .dependency_target_for_purpose(requester, DependencyPurpose::Build, root)
            .is_some()
        {
            return Err(self.error(format!(
                "dependency `{root}` is unavailable in the {} scope",
                purpose.name()
            )));
        }
        Err(self.error(format!(
            "no direct {} dependency named `{root}` supplies `{}`",
            purpose.name(),
            self.path
        )))
    }
}

pub(super) fn is_build_file(root: Option<&str>, path: &str) -> bool {
    root == Some("omega") && path.starts_with("build/")
}

pub(super) fn is_compiler_file(root: Option<&str>, path: &str) -> bool {
    root == Some("omega") && path.starts_with("compiler/")
}

impl super::SourceStorage {
    /// Capture the selected installation before resolving its first authored Build import.
    /// Closed custody keeps the loaded declarations local to their directory and file bindings.
    pub(super) fn capture_imported_build_library(
        &mut self,
        parsed: &source_compiler::ParsedSourceBatch,
    ) -> Result<(), Vec<Diagnostic>> {
        if parsed
            .sources
            .span_or_empty(parsed.batch)
            .iter()
            .any(|unit| {
                unit.scope == DependencyScope::Build
                    && unit.imports.iter().any(|import| {
                        import.used_in(DependencyScope::Build)
                            && is_build_file(import.target.root.as_deref(), &import.target.path)
                    })
            })
        {
            self.admit_shared_build_library(&super::bundled_build_root()?)?;
        }
        Ok(())
    }

    /// Capture the installed `{omega}/compiler/` toolchain library root on demand
    /// before resolving any `{omega}/compiler/...` import in either Build or Product scope.
    pub(super) fn capture_imported_compiler_library(
        &mut self,
        parsed: &source_compiler::ParsedSourceBatch,
    ) -> Result<(), Vec<Diagnostic>> {
        if parsed
            .sources
            .span_or_empty(parsed.batch)
            .iter()
            .any(|unit| {
                unit.imports.iter().any(|import| {
                    import.used_in(unit.scope)
                        && is_compiler_file(import.target.root.as_deref(), &import.target.path)
                })
            })
        {
            self.admit_shared_compiler_library(&super::bundled_compiler_root()?)?;
        }
        Ok(())
    }
}

pub(super) fn core_relative_path(path: &str) -> Result<&str, &'static str> {
    if path.starts_with("build/") {
        Err("installed Build files are available only in Build scope")
    } else {
        path.strip_prefix("language/core/")
            .ok_or("expected an installed language/core/ file under {omega}")
    }
}

/// Resolve links inside the package's captured tree so every spelling of a file
/// selects its single admitted source.
pub(super) fn captured_file(
    root: &Path,
    relative: &Path,
    filesystem: &SourceFileSystem,
) -> Result<Option<PathBuf>, Vec<Diagnostic>> {
    if !relative
        .components()
        .all(|component| matches!(component, std::path::Component::Normal(_)))
        || relative.extension().and_then(|value| value.to_str()) != Some("omg")
    {
        return Err(vec![
            Diagnostic::error("a logical file must be a package-relative .omg filename")
                .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
        ]);
    }
    if !filesystem.has_captured_namespace(root) {
        return Err(vec![
            Diagnostic::error(format!(
                "file import requires an allowed source for {}",
                root.display()
            ))
            .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
        ]);
    }
    let path = root.join(relative);
    let resolved = match filesystem.canonicalize(&path) {
        Ok(resolved) => resolved,
        Err(error)
            if matches!(
                error.kind(),
                std::io::ErrorKind::NotFound | std::io::ErrorKind::NotADirectory
            ) =>
        {
            return Ok(None);
        }
        Err(error) => {
            return Err(vec![
                Diagnostic::error(format!(
                    "cannot resolve captured source {}: {error}",
                    path.display()
                ))
                .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
            ]);
        }
    };
    if !resolved.starts_with(root) {
        return Err(vec![
            Diagnostic::error(format!(
                "captured source {} resolves outside its package root",
                path.display()
            ))
            .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
        ]);
    }
    Ok(
        (resolved.extension().is_some_and(|ext| ext == "omg") && filesystem.is_file(&resolved))
            .then_some(resolved),
    )
}

#[cfg(test)]
mod capture_tests;
#[cfg(test)]
mod generated_tests;
