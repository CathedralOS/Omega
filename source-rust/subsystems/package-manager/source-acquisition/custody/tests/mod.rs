// Cache custody test suite organized by the invariant under test (limits,
// locks, macOS extended ACLs, publication, repository integrity, snapshots,
// traversal, and Windows ancestry/sibling reconciliation).

#[cfg(unix)]
use crate::SourceResolver;
#[cfg(target_os = "macos")]
use crate::custody::platform::*;
use crate::custody::{lock::*, publication::*, tree::*};
use crate::error::SourceResolveError;
#[cfg(unix)]
use crate::error::cache_invalid;
#[cfg(unix)]
use crate::git::cache::invalidation::*;
#[cfg(unix)]
use crate::git::executable::*;
#[cfg(unix)]
use crate::git::git_command::reconciliation::*;
use crate::limits::*;
#[cfg(unix)]
use crate::local::resolve_local_source_snapshot;
use crate::snapshot::{construction::*, permissions::*, publication::*};
use crate::test_support::*;
use crate::tree::filesystem::*;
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
