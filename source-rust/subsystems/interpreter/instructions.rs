//! Execution stepping, call frames, activation parking, structural operations,
//! and block terminators for the Terminal Psi interpreter.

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
