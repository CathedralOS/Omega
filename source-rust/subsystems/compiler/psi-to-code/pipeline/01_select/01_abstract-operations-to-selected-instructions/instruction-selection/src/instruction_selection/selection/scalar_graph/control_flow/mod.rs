// Control-flow terminator lowering, branch-suffix planning, and intra-operation block splitting for Stage 05.
//
// `control` is the main terminator dispatcher: it lowers `Jump`, `Conditional`, `Return` /
// `ReturnCleanup`, `Crash`, `EliminateEmpty`, and `PrivilegeExit`, and builds successor edge
// bindings (including known-condition Boolean materialization and `FLOAT64` edge transport).
// Before a block's instructions are lowered, `control::plan_branch_with_uses` walks backward
// from a `Conditional` terminator using `BranchUseSummary` to fuse single-use comparisons,
// `BooleanNot` chains, and `BooleanGuards` into flag-setting branch suffixes. Specialized
// terminators delegate to `structural_case` (discriminant tag chains and payload transport),
// `no_normal` (`InvokeNoNormal` non-returning calls), and `process_exit` (`ExternalCompletion`
// process exit). Operations that expand into internal control flow (such as loops, traps, or
// refusal regions) split the active block through `operation_control`.

// Scope boundary: this module handles terminator selection and intra-operation block splits
// during scalar-graph construction. Post-selection CFG jump contraction and tail-call
// promotion run later as separate passes.

pub(crate) mod control;
pub(crate) mod no_normal;
pub(crate) mod operation_control;
pub(crate) mod process_exit;
pub(crate) mod structural_case;
mod successor_edges;
