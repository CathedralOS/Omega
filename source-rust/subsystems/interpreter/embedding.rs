// Host embedding surface for the Terminal Psi interpreter.
//
// Everything a host needs to load, supply, run, pause, and observe an admitted
// Terminal Psi program lives under this module:
// - `program` and `instance` manage admitted code and live execution instances.
// - `boundary_values` defines the scalar, structural, aggregate, crash, and
//   error vocabulary that crosses the host/guest boundary.
// - `boundary_inputs` validates and installs host-supplied entry storage before
//   execution starts.
// - `boundary_effects` and `boundary_storage_inputs` stage pre-call loans,
//   dispatch external effects through `adapters`, check host responses against
//   declared contracts, and commit authorized writebacks.
// - `call_observations`, `layout_target`, and `suspension` expose call traces,
//   target layout records, and suspension/resumption tokens.

// Scope boundary: this module owns only the host-facing contract and boundary
// staging. Instruction execution and guest-internal custody live in `engine/`,
// and backing data structures live in `storage/`.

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
pub(crate) mod runtime_callables;
pub(crate) mod suspension;
