//! Host embedding surface, boundary values, structural inputs, effects, call
//! observations, layout target records, and suspension tokens for the Terminal
//! Psi interpreter.

pub(crate) mod adapters;
#[path = "embedding/boundary_effects/boundary_effects.rs"]
pub(crate) mod boundary_effects;
#[path = "embedding/boundary_inputs/boundary_inputs.rs"]
pub(crate) mod boundary_inputs;
#[path = "embedding/boundary_storage_inputs/boundary_storage_inputs.rs"]
pub(crate) mod boundary_storage_inputs;
pub(crate) mod boundary_values;
pub(crate) mod call_observations;
#[path = "embedding/instance/instance.rs"]
pub(crate) mod instance;
pub(crate) mod layout_target;
#[path = "embedding/program/program.rs"]
pub(crate) mod program;
#[cfg(test)]
mod reference_completion_tests;
pub(crate) mod suspension;
