#![forbid(unsafe_code)]

// Capability token gating construction of `SelectedInstructionBody`. Because
// `SelectionIssuer`'s unit field is private, only stage 05 (instruction selection) can
// import `INSTRUCTION_SELECTION` and issue the handoff consumed by selected optimization.

pub struct SelectionIssuer(());

pub const INSTRUCTION_SELECTION: SelectionIssuer = SelectionIssuer(());
