//! Selected entries and component providers share the linear Token-Wait DAG.
#![deny(clippy::wildcard_enum_match_arm)]

mod verdict;
pub use verdict::{PausedCall, PrivateWaitFailure, ProgressFailure, ProgressScope, ProgressStart};
#[path = "linear/linear.rs"]
mod linear;
pub use linear::{TokenCall, TokenSummary, component_tokens, token_wait_failure};
pub mod sync_executable;
pub mod sync_executable_v2;
#[path = "sync_model/sync_model.rs"]
mod sync_model;

pub(crate) fn purge_thread_local_scratch() {
    linear::purge_thread_local_scratch();
}
