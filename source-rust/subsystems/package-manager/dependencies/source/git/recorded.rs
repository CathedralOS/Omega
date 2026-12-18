// We recover authenticated historical Git bytes under their accepted metadata
// without issuing a fresh `Build` declaration or re-interpreting old source
// text. For workspace member navigation, the accepted subject already selected
// the exact member path at this pin, and SDK tree inspection authenticates it.

use crate::declarations::dependencies::read::DependencyProjections;
use crate::declarations::{BuildDeclarationKind, PackageKey};
use crate::resolution::source::{
    PackageSourceCustody, PackageSourceMaterialization, PackageSourceNavigation,
    PackageSourceSelectionEvidence, ResolvePackageSourceError,
};
use build_consent::source_acquisition::git::resolution::{
    GitExactRevisionAcquisition, GitWorkspaceSession, resolve_git_source_at_revision_in_lane,
};
use build_consent::source_acquisition::{
    GitSourceRequest, ImmutableSourceResolution, LocalSourceLimits, SourceResolver,
};
use std::sync::Arc;

// Accepted metadata from the lock/subject; verified against the recovered
// snapshot before `PackageSourceCustody` is returned.
pub(crate) struct RecordedGitPackage<'record> {
    pub key: &'record PackageKey,
    pub resolution: &'record ImmutableSourceResolution,
    pub navigation: &'record PackageSourceNavigation,
    pub role: BuildDeclarationKind,
    pub dependencies: &'record DependencyProjections,
}

pub(crate) fn recover_recorded_git_source(
    storage: &SourceResolver,
    request: &GitSourceRequest,
    recorded: RecordedGitPackage<'_>,
    acquisition: GitExactRevisionAcquisition,
) -> Result<PackageSourceCustody, ResolvePackageSourceError> {
    let refuse = |message: &str| ResolvePackageSourceError::RecordedGitPin {
        locator: request.locator_identity().to_owned(),
        revision: request.requested_revision().to_owned(),
        message: message.to_owned(),
    };
    if request.lineage() != recorded.key.source_lineage() {
        return Err(refuse(
            "recorded Git request origin does not match its accepted package",
        ));
    }
    let ImmutableSourceResolution::Git { commit, tree, .. } = recorded.resolution else {
        return Err(refuse(
            "historical Git recovery requires its exact Git resolution",
        ));
    };
    let limits = LocalSourceLimits::default().compiler_bounded();
    storage.verify_path_identity()?;
    let source = match recorded.navigation {
        PackageSourceNavigation::Root => resolve_git_source_at_revision_in_lane(
            storage.primary_git()?,
            request,
            commit,
            Some(tree),
            acquisition,
            storage.git_sources(),
            limits,
        )?,
        PackageSourceNavigation::Member(path) => GitWorkspaceSession::open_at_revision(
            storage,
            request,
            commit,
            Some(tree),
            acquisition,
            limits,
            super::workspace::git_workspace_declaration_limits(),
        )?
        .open_members(storage, std::slice::from_ref(path))?
        .materialize(storage, path)?,
    };
    storage.verify_path_identity()?;
    let navigation_agrees = match recorded.navigation {
        PackageSourceNavigation::Root => source.selected_member().is_none(),
        PackageSourceNavigation::Member(path) => source.selected_member() == Some(path),
    };
    let mut hex = [0u8; 64];
    if source.lineage() != recorded.key.source_lineage()
        || source.commit() != commit.encode_hex_into(&mut hex)
        || source.tree() != tree.encode_hex_into(&mut hex)
        || !navigation_agrees
    {
        return Err(refuse(
            "recovered Git custody differs from its accepted lineage, pin, or navigation",
        ));
    }
    let materialization = PackageSourceMaterialization::from_local(source.local());
    let root = source.snapshot_root().to_path_buf();
    let limits = source.source_limits();
    Ok(PackageSourceCustody::from_resolved_parts(
        recorded.key.clone(),
        recorded.role,
        recorded.resolution.clone(),
        materialization,
        root,
        recorded.navigation.clone(),
        PackageSourceSelectionEvidence::HistoricalGit {
            _source: Arc::new(source),
        },
        limits,
        recorded.dependencies.clone(),
    ))
}
