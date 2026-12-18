// We resolve a Git package request into exact `PackageSourceCustody`:
// `request` pairs a validated `GitSourceRequest` with its `PackageSelection`,
// `recorded` recovers historical Git bytes under accepted lock metadata
// without re-running `Build`, and `workspace` derives and revalidates
// `GitWorkspaceSelectionPlan` commitments from executed workspace declarations.

// Scope boundary: this module never executes `Build` or speaks to Git beyond
// `build_consent::source_acquisition` APIs; live workspace execution and
// per-operation caching live in `dependencies::source::acquisition`.

mod recorded;
mod request;
pub(crate) mod workspace;

pub(crate) use recorded::{RecordedGitPackage, recover_recorded_git_source};
pub(crate) use request::GitPackageSourceRequest;
