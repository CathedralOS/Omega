// Lossless span-based source rewriting primitives for `omega source rewrite`.
//
// The module splits rewriting into four parts:
// - `rules.rs` defines the closed registry of named rewrite rules.
// - `tokens.rs` indexes non-trivia positions in the parser's original token stream.
// - `plan.rs` uses that index to turn compiler-reported `RewriteCandidate`
//   anchors into exact, sorted, non-overlapping byte-span `PlannedEdit`s while preserving
//   every comment and untouched byte, then applies them in one O(N) forward pass.
// - `transaction.rs` commits a multi-file batch atomically through a synced
//   `.omega-rewrite-recovery/` backup journal, checking every file for concurrent external
//   edits before writing and rolling back on failure.

// Scope boundary: proving that a call marker, `terminates?`, effect opt-out, or `invokes`
// clause is semantically redundant belongs to `source-to-psi`, not here. This module only
// maps already-verified findings onto exact token spans and refuses ambiguous, missing,
// bare-guaranteed, or overlapping edits rather than guessing.

// Unit tests for the rule registry, span planner, and crash-recovery transaction journal
// live in `rewrite/tests.rs`.

mod plan;
mod rules;
mod tokens;
mod transaction;

#[cfg(test)]
mod tests;

pub use plan::{PlannedEdit, RewriteCandidate, RewriteTarget, apply_edits, plan_file_edits};
pub use rules::RewriteRule;
pub use transaction::{
    FileRewriteCommit, commit_file_edits, pending_recovery_journal, rollback_recovery_journal,
};
