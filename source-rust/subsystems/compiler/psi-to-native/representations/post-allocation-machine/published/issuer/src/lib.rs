//! Post-allocation machine lowering alone issues the machine body consumed by frame planning.
#![forbid(unsafe_code)]

pub struct MachineBodyIssuer(());

pub const POST_ALLOCATION_MACHINE: MachineBodyIssuer = MachineBodyIssuer(());
