// Turns Stage 06's `CheckedProgram` into a published `ProducedTerminalProgram`
// — either a portable `PSITERM\0` artifact or an invocation-local program — and
// handles the companion metadata that travels with it.
//
// The module splits publication into four parts:
// - `accepted`: extracts Build companions and machine provenance from
//   `Elaboration`, prepares and publishes `CheckedProgram`, and exposes
//   `AcceptedTerminalSummary` for source-free boundary/provider queries.
// - `custody`: owns `ProducedTerminalProgram`, seals portable publications with
//   `PSIOEVD\0` evidence and entry custody, and emits Section 6 interface
//   bundles (`PSISUM\0\0` + 64-byte-aligned `PSIALN\0\0`) and modular `.psi`.
// - `invocation_site`: authenticates generated compile-time caller sites
//   against the published `TerminalModule` before issuing receipt inputs.
// - `shape`: validates and publishes plain record storage shapes for Build
//   declaration-description queries.

pub(crate) mod accepted;
pub(crate) mod custody;
pub(crate) mod invocation_site;
mod shape;
