// Regression tests for sealed Git command execution, bounded output capture,
// policy flags, and executable launchability/budget enforcement.

#[cfg(unix)]
use super::*;
use super::{policy::*, reconciliation::*};
use crate::source_acquisition::error::SourceResolveError;
use crate::source_acquisition::git::executable::*;
use crate::source_acquisition::git::execution::ResolverExecutionPhase;
use crate::source_acquisition::git::request::GitExecutionTransport;
#[cfg(unix)]
use crate::source_acquisition::limits::*;
#[cfg(unix)]
use crate::source_acquisition::test_support::*;

mod bounded;
mod configuration;
mod executable;
