// Records the exact source request that selected a dependency graph root.

use crate::resolution::source::GitPackageSourceRequest;
use build_consent::source_acquisition::ExternalSourceContext;
use std::path::PathBuf;

// Ordinary dependency requests belong to a requester package; because the graph root has
// no requester, its originating source request is retained here separately.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum PackageRootSourceRequest {
    Bundled {
        name: crate::declarations::PackageName,
    },
    Git(GitPackageSourceRequest),
    ExternalLocal {
        requested_root: PathBuf,
        source_context: ExternalSourceContext,
    },
}
