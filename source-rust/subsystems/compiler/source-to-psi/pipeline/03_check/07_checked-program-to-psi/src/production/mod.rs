// Turns Stage 06's `CheckedProgram` into a published `ProducedTerminalProgram`
// — either a portable `PSITERM\0` artifact or an invocation-local program — and
// handles the companion metadata that travels with it.
//
// The module splits publication into three parts:
// - `accepted`: extracts Build companions and machine provenance from
//   `Elaboration`, prepares and publishes `CheckedProgram`, and exposes
//   `AcceptedTerminalSummary` for source-free boundary/provider queries.
// - `custody`: owns `ProducedTerminalProgram`, seals portable publications with
//   `PSIOEVD\0` evidence and entry custody, and emits Section 6 interface
//   bundles (`PSISUM\0\0` + 64-byte-aligned `PSIALN\0\0`) and modular `.psi`.
// - `shape`: validates and publishes plain record storage shapes for Build
//   declaration-description queries.

pub(crate) mod accepted;
pub(crate) mod custody;
mod shape;
