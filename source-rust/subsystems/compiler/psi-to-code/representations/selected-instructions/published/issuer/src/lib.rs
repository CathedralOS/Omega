#![forbid(unsafe_code)]

// Capability token gating construction of `SelectedFacts` and `SelectedBody`. Because
// `SelectedBodyIssuer`'s unit field is private, only crates granted access to `SELECTED_BODY`
// (selected optimization) can issue the completed handoff into register allocation.

pub struct SelectedBodyIssuer(());
pub const SELECTED_BODY: SelectedBodyIssuer = SelectedBodyIssuer(());
