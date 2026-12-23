// We resolve immutable source custody into one declared package source, binding
// executed declarations and historical recovery behind this facade. Each
// acquisition selects its entry from the captured tree and pairs it with
// recheckable selection evidence so later validation can verify the same
// package root without re-fetching.
//
// We also define the shared value and error types for source custody:
// `ResolvePackageSourceError` for resolution and Git-pin retention failures,
// `PackageSourceMaterialization` for the exact package subtree exposed to
// compilation (which may differ from the repository root when multiple
// workspace members share one commit tree), and `PackageSourceNavigation`
// (`Root` or `Member`) for navigating from an authenticated acquisition root
// to a package root without embedding navigation into `PackageKey` or source
// lineage identity.

// Scope boundary: this module owns source acquisition, workspace catalog
// selection, and custody retention. It does not parse lockfiles or decide
// dependency graph reconciliation; callers hand us concrete source requests and
// receive authenticated captures.

mod acquisition;
pub(crate) use acquisition::LocalWorkspaceMembers;
mod build_resolution;
mod bundled;
mod custody;
pub(crate) mod git;
mod local;
mod selection;
mod workspace_acquisition;
pub(crate) mod workspace_path;

pub(crate) use acquisition::SourceAcquisitionOrigin;
pub use acquisition::{
    AcquiredBuildSource, AcquiredSourceSelection, BuildSourceAcquisitionError,
    BuildSourceAcquisitions,
};
pub use build_resolution::{
    AcquiredBuildDependency, BuildSourceAcquisition, DeclaredBuildSource, ExecutedSourceResolution,
    PendingBuildSource, ResolvedBuildSources,
};
pub(crate) use custody::PackageSourceCustody;
pub(crate) use git::GitPackageSourceRequest;
pub(crate) use git::workspace::GitWorkspaceSelectionEvidence;
pub(crate) use git::{RecordedGitPackage, recover_recorded_git_source};
pub(crate) use local::{external_local_dependency_root, recover_cached_external_local_source};
pub(crate) use selection::PackageSourceSelectionEvidence;
pub use selection::PackageSourceSelectionEvidenceError;
pub use workspace_acquisition::{
    AcquiredWorkspaceBuild, AcquiredWorkspaceMembers, WorkspaceMemberObservation,
};
pub(crate) use workspace_acquisition::{CatalogInput, CatalogPreparation};

use build_consent::source_acquisition::{
    ResolvedLocalSource, SourceContentDigest, SourceRelativePath, SourceResolveError,
};
use std::fmt;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum ResolvePackageSourceError {
    Source(SourceResolveError),
    RecordedGitPin {
        locator: String,
        revision: String,
        message: String,
    },
}

impl fmt::Display for ResolvePackageSourceError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Source(error) => write!(formatter, "cannot resolve package source: {error}"),
            Self::RecordedGitPin {
                locator,
                revision,
                message,
            } => write!(
                formatter,
                "cannot retain Git pin for `{locator}` at `{revision}`: {message}"
            ),
        }
    }
}

impl std::error::Error for ResolvePackageSourceError {}

impl From<SourceResolveError> for ResolvePackageSourceError {
    fn from(error: SourceResolveError) -> Self {
        Self::Source(error)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct PackageSourceMaterialization {
    content: SourceContentDigest, // Digest over the exposed package subtree, not necessarily the repo root.
    pub(super) file_count: usize,
    pub(super) byte_count: u64,
}

impl PackageSourceMaterialization {
    pub(crate) fn from_local(source: &ResolvedLocalSource) -> Self {
        Self {
            content: SourceContentDigest::derive(source.content_identity.as_bytes()),
            file_count: source.file_count,
            byte_count: source.byte_count,
        }
    }

    pub const fn content(&self) -> &SourceContentDigest {
        &self.content
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum PackageSourceNavigation {
    Root,
    Member(SourceRelativePath),
}
