// Provides fail-closed package-review refusal helpers, scope ownership checks, and source-free nominal identity construction.

use diagnostics::Diagnostic;
use review_evidence::record::PackageReviewNominalIdentity;
use semantic_vocabulary::PackageKeyIdentity;

pub(in crate::planning::package_review) fn unavailable(
    what: impl std::fmt::Display,
) -> Vec<Diagnostic> {
    vec![
        Diagnostic::error(format!(
            "package review cannot retain {what} from the accepted declaration"
        ))
        .with_refusal_kind(diagnostics::BuildRefusalKind::PackageReviewInvalid),
    ]
}

/// Source-free package ownership predicate matching `source_subjects::contains`
/// for Product/Build review without touching `TypedTrees`.
pub(in crate::planning::package_review) fn owns_in_scope_from_file(
    file: &source_admission::SourceFile,
    source_is_selected: bool,
    package: PackageKeyIdentity,
    scope: source_provenance::DependencyScope,
) -> bool {
    source_is_selected
        && !file.origin.is_toolchain()
        && file.dependency_scope == scope
        && file.package_identity == Some(package)
}

/// Source-free nominal identity builder matching `compiler::reviewed_nominal_identity`
/// over `(SourceFile, declaration_path, toolchain_sources)` without `TypedTrees`.
pub(in crate::planning::package_review) fn domain_path(
    declarations: &source_compiler::compile_product::PackageDeclarations,
    files: &source_compiler::representations::source_inputs::SourceMap,
    file: &source_admission::SourceFile,
    domain: &syntax_trees::item::DomainDefinition,
) -> Result<String, Vec<Diagnostic>> {
    let ast = &declarations.syntax.ast;
    let logical = file.logical_filename().map_err(unavailable)?;
    let local = domain.name.as_str(ast);
    let overloaded = ast
        .root_item_handles()
        .iter()
        .filter(|&&handle| {
            let syntax_trees::item::Item::Domain(other) = ast.root_item(handle) else {
                return false;
            };
            other.name.as_str(ast) == local
                && files
                    .file_at(other.name.source_span())
                    .is_some_and(|other_file| other_file.source_id == file.source_id)
        })
        .take(2)
        .count()
        > 1;
    if overloaded {
        let target = crate::planning::package_review::callables::declared_type(
            declarations,
            files,
            domain.target_type,
            None,
        )?;
        Ok(format!("{logical}::{target}::{local}"))
    } else {
        Ok(format!("{logical}::{local}"))
    }
}

pub(in crate::planning::package_review) fn nominal_identity_from_parts(
    file: &source_admission::SourceFile,
    declaration_path: &str,
    toolchain_sources: &[(source_text::SourceId, [u8; 32])],
) -> Result<PackageReviewNominalIdentity, Vec<Diagnostic>> {
    use review_evidence::record::{
        PackageReviewNominalOwner, PackageReviewToolchainSourceIdentity,
    };

    if declaration_path.is_empty() {
        return Err(unavailable("a declaration without a stable path"));
    }
    let owner = if let Some(package) = file.package_identity {
        PackageReviewNominalOwner::Package(package)
    } else if file.origin.is_toolchain() {
        let position = lookup_sorted_toolchain_source(toolchain_sources, file.source_id.0)
            .ok_or_else(|| unavailable("a toolchain declaration without its exact source"))?;
        PackageReviewNominalOwner::ToolchainSource(PackageReviewToolchainSourceIdentity {
            digest: toolchain_sources[position].1,
        })
    } else {
        return Err(unavailable(
            "a declaration without package or toolchain custody",
        ));
    };
    Ok(PackageReviewNominalIdentity {
        owner,
        path: declaration_path.to_owned(),
    })
}

// Requires `toolchain_sources` to be sorted ascending by `SourceId`. Checks endpoints
// first to avoid binary search on small (1-2 element) or boundary-hit tables.
fn lookup_sorted_toolchain_source(
    toolchain_sources: &[(source_text::SourceId, [u8; 32])],
    target: usize,
) -> Option<usize> {
    let first = toolchain_sources.first()?;
    match first.0.0.cmp(&target) {
        std::cmp::Ordering::Equal => return Some(0),
        std::cmp::Ordering::Greater => return None,
        std::cmp::Ordering::Less => {}
    }
    let last_index = toolchain_sources.len() - 1;
    if last_index == 0 {
        return None;
    }
    match toolchain_sources[last_index].0.0.cmp(&target) {
        std::cmp::Ordering::Equal => Some(last_index),
        std::cmp::Ordering::Less => None,
        std::cmp::Ordering::Greater => (last_index > 1)
            .then(|| {
                toolchain_sources[1..last_index]
                    .binary_search_by_key(&target, |(source, _)| source.0)
                    .ok()
                    .map(|offset| 1 + offset)
            })
            .flatten(),
    }
}
