//! Reads declaration facts for review from the source the package judgment
//! accepted. It infers no behavior from syntax: callable behavior is read
//! separately from the retained module, and an unhandled declaration form makes
//! the review incomplete instead of vanishing from its inventory.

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
#[allow(dead_code)]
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
#[allow(dead_code)]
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
