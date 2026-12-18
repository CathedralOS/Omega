// Inbound entry, activation, and interrupt-installation admission modules.
//
// Each submodule settles a distinct non-ordinary entry or runtime activation
// surface against the canonical Terminal Psi module and target ABI:
// - `callback_entries`: projects native callback arguments and admits inbound
//   handler entry ABIs shared by foreign registrations and interrupt arrivals.
// - `fixed_activations`: settles reached caller-funded activation boundaries
//   (`Prepare`, `Step*`, `Park*`, `Resume*`, `OpenLease`, `LeaseGet*`).
// - `installed_interrupt_helpers`: pre-computes verified interrupt-helper
//   answers once from an admitted cohort for stage 04 preparation.
// - `static_interrupts`: admits guarded x86 static-interrupt installation
//   scopes, handler entries, and arrival helper token associations.
// - `task_activations`: admits task-activation boundaries.

pub(crate) mod callback_entries;
pub(crate) mod fixed_activations;
pub mod installed_interrupt_helpers;
#[path = "static_interrupts/static_interrupts.rs"]
pub(crate) mod static_interrupts;
#[path = "task_activations/task_activations.rs"]
pub(crate) mod task_activations;
