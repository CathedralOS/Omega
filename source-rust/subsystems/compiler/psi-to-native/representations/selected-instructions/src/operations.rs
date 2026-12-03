//! Target-selected instruction forms, atomic operations, ABI call contracts, and virtual register values.

pub(crate) mod atomic;
pub mod calls;
#[path = "operations/instructions/instructions.rs"]
pub mod instructions;
pub mod values;
