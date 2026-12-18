// We group local-source tests by resolver responsibility so each suite can
// share imports from `local` and `source_acquisition::test_support`.
//
// Submodules:
// - `capture`: Unix `nofollow` resistance against mid-capture symlink swaps.
// - `limits`: entry, byte, depth, and compiler-bounded ceiling enforcement.
// - `observation`: resolution observation stability and domain separation.
// - `path_policy`: exclusions, symlinks, and non-portable path handling.
// - `selected`: selective capture membership and obligation checks.
// - `snapshots`: snapshot publication, reuse, custody, and topology checks.
// - `staging`: single-file candidate staging without mutating the live root.

use super::{operations::*, resolution_observations::*, snapshot::*};
use crate::source_acquisition::error::SourceResolveError;
use crate::source_acquisition::identity::*;
use crate::source_acquisition::limits::*;
use crate::source_acquisition::snapshot::permissions::*;
use crate::source_acquisition::test_support::*;
use crate::source_acquisition::tree::capture::*;
#[cfg(unix)]
use crate::source_acquisition::tree::filesystem::*;
#[cfg(unix)]
use platform_custody::capability::ambient_authority;
#[cfg(unix)]
use platform_custody::capability::fs::Dir as CapabilityDirectory;
#[cfg(unix)]
use std::ffi::OsStr;
#[cfg(unix)]
use std::path::PathBuf;
#[cfg(unix)]
use std::time::{SystemTime, UNIX_EPOCH};

mod capture;
mod limits;
mod observation;
mod path_policy;
mod selected;
mod snapshots;
mod staging;
