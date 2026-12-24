// Execution contracts, dynamic dispatch, existential packages, serial
// protocol checks, coroutine suspension, and unoptimized behavior records.
// Mirrors `source/subsystems/compiler/psi/execution/semantics/`.

pub(super) mod contracts;
pub(super) mod dynamic_dispatch;
pub(super) mod packages;
pub(super) mod serial_protocol;
pub(super) mod suspension;
pub mod unoptimized_behavior;
