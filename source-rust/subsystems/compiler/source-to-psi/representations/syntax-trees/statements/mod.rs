//! Executable statements, inline assembly records, and root bindings.

// Statement syntax is split by representation concern:
// - `control_flow`: `StatementTable` arenas, executable `StatementNode` rows,
//   dispatches, transitions, and proof-output selectors.
// - `assembly`: authored inline assembly syntax and its lowered control-flow
//   graph records (`AssemblyTable`), nested inside `StatementTable`.
// - `root_bindings`: syntactic recognition and operand extraction for
//   `Build::bind` root-slot binding statements.

pub mod assembly;
pub mod control_flow;
pub mod root_bindings;
