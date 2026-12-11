// Verify that accepted lock records match the current source closure and loaded compiler/toolchain identity. `require_current_compiler` also runs before any Build activation; `require_current_acceptance` runs at admission once the executed graph is closed.
// Request-path spellings (`.` vs. an absolute path) are navigation rather than compiler input, whereas package identity, immutable resolution, root role, dependency selections, and every occurrence's compiler identity must match exactly.

use crate::lock::PackageLockTarget;
use crate::resolution::graph::{
    CanonicalSourceClosureSubject, CanonicalSourceClosureSubjectLimits,
    ExactTargetPackageSourceClosure,
};

/// Package review and ordinary builds bind the same compiler and loaded Omega library.
pub(crate) fn compiler_input_identity() -> Result<[u8; 32], String> {
    let library = package_compilation::toolchain_library::identity()?;
    let mut digest =
        wire::digest_encoder::DomainDigestEncoder::new(b"omega-accepted-compiler-inputs-v1\0");
    digest.raw(&compiler_identity::compiler_identity());
    digest.raw(library.as_bytes());
    Ok(digest.finish())
}

pub(super) fn require_current_acceptance(
    closure: &ExactTargetPackageSourceClosure<'_>,
    accepted: &PackageLockTarget,
    compiler_identity: [u8; 32],
) -> Result<(), String> {
    let source = CanonicalSourceClosureSubject::from_resolved(
        closure,
        CanonicalSourceClosureSubjectLimits::default(),
    )
    .map_err(|error| error.to_string())?;
    let root_name = source.root().selected().key().name().as_str();
    let stale = |package: &str, reason: &str| {
        format!(
            "accepted package `{package}` {reason}; run `omega packages update` for fresh review before compiling"
        )
    };
    if accepted.target() != source.target_profile()
        || accepted.execution_profile() != target::TargetProfile::host_if_supported()
    {
        return Err(stale(
            root_name,
            "was reviewed for a different compilation context",
        ));
    }
    if accepted.source().root().selected().key() != source.root().selected().key()
        || accepted.source().root_role() != source.root_role()
    {
        return Err(stale(
            root_name,
            "has a different accepted root identity or role",
        ));
    }
    let accepted_packages = accepted.source().packages();
    for (index, current) in source.packages().iter().enumerate() {
        let previous = accepted_packages
            .get(index)
            .filter(|previous| previous.key() == current.key())
            .or_else(|| {
                accepted_packages
                    .iter()
                    .find(|previous| previous.key() == current.key())
            })
            .ok_or_else(|| {
                stale(
                    current.key().name().as_str(),
                    "has no accepted source identity",
                )
            })?;
        if previous.resolution() != current.resolution() {
            return Err(stale(
                current.key().name().as_str(),
                "source identity changed",
            ));
        }
        if accepted
            .source()
            .package_dependency_projection(current.key())
            != source.package_dependency_projection(current.key())
            || accepted.source().package_navigation(current.key())
                != source.package_navigation(current.key())
        {
            return Err(stale(
                current.key().name().as_str(),
                "source selection changed",
            ));
        }
    }
    if accepted.source().packages().len() != source.packages().len()
        || accepted.source().dependency_requests() != source.dependency_requests()
        || !accepted.source().same_catalog_dependencies(&source)
    {
        return Err(stale(root_name, "dependency selections changed"));
    }
    require_current_compiler(accepted, compiler_identity)?;
    Ok(())
}

/// Refuse a lock whose accepted occurrences were compiled by another compiler
/// or toolchain library. Compilation calls this before any Build runs, and
/// again at admission.
pub(crate) fn require_current_compiler(
    accepted: &PackageLockTarget,
    compiler_identity: [u8; 32],
) -> Result<(), String> {
    let source = accepted.source();
    for occurrence in accepted.occurrences() {
        if occurrence.compilation().compiler_identity() != compiler_identity {
            let package = source
                .packages()
                .iter()
                .find(|package| package.key().identity() == occurrence.acceptance().package())
                .unwrap_or(source.root().selected())
                .key()
                .name()
                .as_str();
            return Err(format!(
                "accepted package `{package}` compiler identity changed; run `omega packages update` for fresh review before compiling"
            ));
        }
    }
    Ok(())
}
