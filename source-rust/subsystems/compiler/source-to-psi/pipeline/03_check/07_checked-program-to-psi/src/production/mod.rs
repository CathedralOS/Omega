// Turns Stage 06's `CheckedProgram` into a published `ProducedTerminalProgram`
// — either a portable `PSITERM\0` artifact or an invocation-local program — and
// handles the companion metadata that travels with it.
//
// The module splits publication into three parts:
// - `accepted`: extracts Build companions and machine provenance from
//   `Elaboration`, prepares and publishes `CheckedProgram`, and exposes
//   `AcceptedTerminalSummary` for source-free boundary/provider queries.
// - `custody`: owns `ProducedTerminalProgram` and seals portable publications with
//   `PSIOEVD\0` evidence and entry custody.
// - `shape`: validates and publishes plain record storage shapes for Build
//   declaration-description queries.

pub(crate) mod accepted;
pub(crate) mod custody;
mod shape;
