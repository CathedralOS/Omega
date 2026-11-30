//! Host embedding surface, boundary values, structural inputs, effects, call
//! observations, layout target records, and suspension tokens for the Terminal
//! Psi interpreter.

pub(crate) mod adapters;
pub(crate) mod boundary_effects;
pub(crate) mod boundary_inputs;
pub(crate) mod boundary_storage_inputs;
pub(crate) mod boundary_values;
pub(crate) mod call_observations;
pub(crate) mod instance;
pub(crate) mod layout_target;
pub(crate) mod program;
#[cfg(test)]
mod reference_completion_tests;
pub(crate) mod suspension;
