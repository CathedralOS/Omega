// Unit tests for Git resolution acquisition and issuance seams.

use super::{issuance::*, repository::*};
use crate::source_acquisition::custody::tree::*;
use crate::source_acquisition::error::SourceResolveError;
use crate::source_acquisition::git::cache::{
    creation::{create_git_cache_entry, parse_git_remote_object_format},
    identity::*,
};
use crate::source_acquisition::git::executable::test_system_git_executor;
use crate::source_acquisition::git::request::*;
use crate::source_acquisition::identity::*;
use crate::source_acquisition::limits::*;
use crate::source_acquisition::observations::resolved::*;
use crate::source_acquisition::snapshot::permissions::*;
use crate::source_acquisition::test_support::*;
use crate::source_acquisition::tree::filesystem::open_absolute_directory_nofollow;
use std::process::Command;

mod fetch;
mod resolution;
