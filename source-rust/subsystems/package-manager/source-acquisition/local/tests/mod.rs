// Local-source behavior tests grouped by resolver responsibility.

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
