//! Call sites, callables, calling policies and ABIs, clause calls, and source operators.

pub(in crate::read) mod callables;
pub(crate) mod calling;
pub(crate) mod calling_abis;
#[path = "invocations/calls/calls.rs"]
pub(in crate::read) mod calls;
#[cfg(test)]
mod calls_visibility_tests;
pub(in crate::read) mod clause_calls;
pub(in crate::read) mod source_operators;
