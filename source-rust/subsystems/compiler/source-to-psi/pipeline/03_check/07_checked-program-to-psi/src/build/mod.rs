// Build host companions retained beside a published Terminal Psi program.
//
// When Stage 07 publishes a Build program, we carry four pieces alongside the
// checked code:
// - `bindings`: custody-gated records for Build binding calls, queries,
//   requests, filesystem protocol calls, and native locators.
// - `operands`: lowers Stage 05's `LoweredBuildOperand` trees into
//   `ProductDeclarationOperand` without re-reading source text or syntax trees.
// - `receiver`: verifies that a Build entry machine takes one mutable borrow of
//   the toolchain `BuildPlan` type before the host lends its plan.
// - `shape`: recovers owned `TerminalBuildValueShape` descriptors from the
//   published module's structural type table while refusing cyclic or linear
//   storage.

// Scope boundary: these companions only describe the data a Build host must
// inspect or supply. None of them grants checking or execution authority; every
// accessor checks `TerminalExecutionView::custody_identity` before handing out
// its rows.

pub(crate) mod bindings;
pub(crate) mod operands;
pub(crate) mod receiver;
pub(crate) mod shape;
