// We house the operational instruction semantics of the Terminal Psi
// interpreter across seven modules: `vm` and `execution` drive step dispatch
// and scalar/arithmetic ops, `calls` handles direct/indirect/boundary/component
// calls, `activation` owns caller-stepped park/resume/lease frames, `frame_store`
// holds the active and parked call-frame arena, `structural` executes record/sum/
// array/reference/byte operations, and `terminators` finishes blocks and returns.

#[path = "instructions/activation/activation.rs"]
pub(crate) mod activation;
#[path = "instructions/calls/calls.rs"]
pub(crate) mod calls;
#[path = "instructions/execution/execution.rs"]
pub(crate) mod execution;
pub(crate) mod frame_store;
pub(crate) mod structural;
#[path = "instructions/terminators/terminators.rs"]
pub(crate) mod terminators;
pub(crate) mod vm;
