//! Lossless span-based source rewriting primitives for `omega source rewrite`.
//!
//! Semantic applicability analysis belongs to the compiler (`source-to-psi`).
//! This module owns the exact rule registry, token-accurate comment-preserving
//! span planning, overlap/conflict rejection, and durable transactional file
//! commits with concurrent-edit detection and rollback recovery.

mod plan;
mod rules;
mod transaction;

#[cfg(test)]
mod tests;

pub use plan::{PlannedEdit, RewriteCandidate, RewriteTarget, apply_edits, plan_file_edits};
pub use rules::RewriteRule;
pub use transaction::{
    FileRewriteCommit, commit_file_edits, pending_recovery_journal, rollback_recovery_journal,
};
