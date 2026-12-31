// Resolves a file alias named by an executed Build's Product operand against the
// author's Product dependency graph so static bindings and declaration queries
// share one import resolution path.

use super::super::SourceStorage;
use super::super::bindings::{ImportOccurrence, PendingPackageImport};
use super::super::package_selection::ReconciledPackageImportRequest;
use super::{captured_file, core_relative_path};
use crate::PackageCompilationInputs;
use diagnostics::Diagnostic;
use source_compiler::SourceImportTarget;
use source_text::SourceSpan;
use std::path::PathBuf;

pub(crate) fn product_file_sources<'graph>(
    storage: &mut SourceStorage,
    occurrence: SourceSpan,
    alias: &str,
    graphs: impl IntoIterator<Item = &'graph PackageCompilationInputs>,
) -> Result<Vec<PathBuf>, Vec<Diagnostic>> {
    let author = occurrence.source_id;
    let import = storage
        .source_roots
        .iter()
        .find(|(_, roots)| roots.source_id == author)
        .and_then(|(_, roots)| {
            roots
                .build_imports
                .iter()
                .find(|import| import.target.alias.as_ref() == alias)
        });
    let Some(import) = import else {
        return Ok(Vec::new());
    };
    let SourceImportTarget { root, path, .. } = &import.target;
    let import_span = import.span;
    let capture = |filesystem: &build_consent::source_acquisition::capture::SourceFileSystem,
                   root: &std::path::Path,
                   logical: &str| {
        captured_file(root, std::path::Path::new(logical), filesystem)?
            .map(|file| vec![file])
            .ok_or_else(|| {
                vec![
                    Diagnostic::error(format!("no allowed source file `{logical}`"))
                        .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid)
                        .with_source_span(SourceSpan::new(author, import_span)),
                ]
            })
    };
    if root.as_deref() == Some("omega") {
        if let Some(relative) = path.strip_prefix("compiler/") {
            let relative = relative.to_owned();
            let compiler_root = super::super::bundled_compiler_root()?;
            storage.admit_shared_compiler_library(&compiler_root)?;
            return capture(&storage.filesystem, &compiler_root, &relative);
        }
        return capture(
            &storage.filesystem,
            &super::super::bundled_core_root()?,
            core_relative_path(path).map_err(|reason| {
                vec![
                    Diagnostic::error(reason)
                        .with_refusal_kind(diagnostics::BuildRefusalKind::SourceImportInvalid),
                ]
            })?,
        );
    }
    let requester = storage
        .sources
        .get(author)
        .expect("the Build author was just rejoined");
    let package = match root.as_deref() {
        None => storage.sources.product_owner_at(occurrence),
        Some(alias) => storage.sources.product_dependency_at(occurrence, alias),
    };
    let selected = package.and_then(|owner| {
        graphs
            .into_iter()
            .find_map(|graph| graph.package_root(owner).map(|root| (owner, root, graph)))
    });
    if let Some((owner, source_root, graph)) = selected {
        let request = PendingPackageImport {
            occurrence: ImportOccurrence::file(
                author,
                import,
                import.target.to_string(),
                alias,
                root.as_deref(),
            ),
            scope: source_provenance::DependencyScope::Product,
            request: ReconciledPackageImportRequest::file(
                owner,
                source_root,
                path,
                &requester.path,
                root.is_some(),
            ),
        };
        return request
            .resolve_for_exact_target(graph, &storage.sources)
            .map(|resolved| {
                resolved
                    .into_iter()
                    .map(|file| file.path.to_path_buf())
                    .collect()
            });
    }
    if root.is_none() {
        // Unrooted local file when no reconciled graph owns the requester's package.
        capture(&storage.filesystem, &requester.package_root, path)
    } else {
        Ok(Vec::new())
    }
}
