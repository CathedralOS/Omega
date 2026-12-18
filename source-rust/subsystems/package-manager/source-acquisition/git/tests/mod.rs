// Integration test suite for Git source acquisition, partitioned by resolver
// invariant (`exact_revision`, `exact_workspace`, `request`, `root_pin`,
// `snapshot`, `tree_session`, `validation`, and `workspace`).
//
// `fixture_storage` binds each test's hardened `SourceResolver` base to the
// explicitly selected system Git executable so every test runs deterministically
// against the same Git binary without probing ambient PATH state.

use super::cache::identity::*;
use super::executable::test_system_git_executor;
use super::objects::{batch::*, tree::*, *};
use super::request::*;
use super::resolution::*;
use super::snapshot::*;
use super::workspace::*;
#[cfg(unix)]
use super::*;
use crate::source_acquisition::PrimaryGitChoices;
use crate::source_acquisition::SourceResolver;
use crate::source_acquisition::error::SourceResolveError;
use crate::source_acquisition::identity::*;
use crate::source_acquisition::limits::*;
use crate::source_acquisition::snapshot::permissions::*;
use crate::source_acquisition::test_support::*;
#[cfg(unix)]
use crate::source_acquisition::tree::capture::resolve_materialized_source;
#[cfg(unix)]
use crate::source_acquisition::tree::filesystem::raw_os_bytes;
use std::path::{Path, PathBuf};
use std::sync::Arc;

mod exact_revision;
mod exact_workspace;
mod request;
mod root_pin;
mod snapshot;
mod tree_session;
mod validation;
mod workspace;

pub(super) fn fixture_storage(storage_base: &Path, request: &GitSourceRequest) -> SourceResolver {
    let executor =
        test_system_git_executor(request.execution_transport()).expect("select fixture Git");
    SourceResolver::for_hardened_base(
        storage_base,
        PrimaryGitChoices {
            explicit_git: Some(executor.execution_backend.executable()),
            ..PrimaryGitChoices::default()
        },
    )
    .expect("retain resolver storage")
}
