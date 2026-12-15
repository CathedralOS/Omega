//! Instruction selection alone issues the selected body consumed by selected optimization.
#![forbid(unsafe_code)]

pub struct SelectionIssuer(());

pub const INSTRUCTION_SELECTION: SelectionIssuer = SelectionIssuer(());
