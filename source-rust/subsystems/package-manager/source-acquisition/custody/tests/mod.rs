// Cache custody test suite organized by the invariant under test (limits,
// locks, macOS extended ACLs, publication, repository integrity, snapshots,
// traversal, and Windows ancestry/sibling reconciliation).

#[cfg(unix)]
use crate::source_acquisition::SourceResolver;
#[cfg(target_os = "macos")]
use crate::source_acquisition::custody::platform::*;
use crate::source_acquisition::custody::{lock::*, publication::*, tree::*};
use crate::source_acquisition::error::SourceResolveError;
#[cfg(unix)]
use crate::source_acquisition::error::cache_invalid;
#[cfg(unix)]
use crate::source_acquisition::git::cache::invalidation::*;
#[cfg(unix)]
use crate::source_acquisition::git::executable::*;
#[cfg(unix)]
use crate::source_acquisition::git::git_command::reconciliation::*;
use crate::source_acquisition::limits::*;
#[cfg(unix)]
use crate::source_acquisition::local::resolve_local_source_snapshot;
use crate::source_acquisition::snapshot::{construction::*, permissions::*, publication::*};
use crate::source_acquisition::test_support::*;
use crate::source_acquisition::tree::filesystem::*;
#[cfg(target_os = "macos")]
use std::fs::OpenOptions;

mod limits;
mod locks;
#[cfg(target_os = "macos")]
mod macos_acl;
mod publication;
mod repository_integrity;
mod snapshots;
#[cfg(unix)]
mod traversal;
#[cfg(windows)]
mod windows_ancestry;
#[cfg(windows)]
mod windows_siblings;
