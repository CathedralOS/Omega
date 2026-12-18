// Plans, lowers, checks, publishes, and interprets pure compile-time calls
// directly from frozen syntax and Stage 02–04 side-tables. `side_table.rs`
// drives the Stage 05 -> Stage 06 (`judge_publication`) -> Stage 07
// (`publish_checked_program`) -> `terminal_interpreter` pipeline and projects
// arguments and results across the `BuildTimeValue` boundary, while
// `execution.rs` constructs the work-budgeted pure Terminal Psi sponsor.

// Only pure invocations with no host imports or external completions run here;
// any attempt to touch `NativeCodeLayout` is refused immediately with
// `LATE_CODE_LAYOUT_REASON` so layout-dependent queries cannot slip through
// before native realization.

mod execution;
pub(crate) mod side_table;
