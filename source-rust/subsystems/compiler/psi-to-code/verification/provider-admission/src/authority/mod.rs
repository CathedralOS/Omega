// Terminal-authority classification, permission policy, closure review, and
// isolated-execution reconciliation for `provider-admission`.
//
// `terminal_authority_policy` classifies physical operations, compiler
// intrinsics, normalized foreign imports, and Linux syscalls into host
// authority classes. `terminal_authority_permission_policy` enforces the
// deny-by-absence receiving permission policy and package custody.
// `terminal_authority_review` walks the admitted call graph to review every
// reachable leaf and mint a `TerminalAuthorityClosureReviewReceipt`.
// `isolated_execution` reconciles that reviewed closure against the bounded
// `IsolatedExecutionGrant` supplied by an isolated runner.

pub(crate) mod isolated_execution;
pub(crate) mod terminal_authority_permission_policy;
#[path = "terminal_authority_policy/terminal_authority_policy.rs"]
pub(crate) mod terminal_authority_policy;
#[path = "terminal_authority_review/terminal_authority_review.rs"]
pub(crate) mod terminal_authority_review;
