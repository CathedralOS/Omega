// Call-side foundation checks run on a decoded `TerminalModule`:
// - `call_foundations` validates call operations, `InvokeNoNormal`, `ExternalCompletion`,
//   `BoundaryCall`, port/register access, and guarded outcome subjects against declared contracts.
// - `callable_contracts` validates callable scalar types, machine/boundary callable envelopes,
//   and bodyless vs. body-owned `MachineContract` records.
// - `installed_interrupts` verifies a 1:1 match between `StaticInterruptInstall` calls and
//   `installed_interrupt_registrations`, their control service, slot commitments, and callbacks.
// - `task_activation` validates prepared task-activation storage demands, frame graphs, and
//   suspension crossings.

// These validators enforce structural, arity, and published-contract consistency at the wire
// admission boundary; full proof discharge and body dataflow live in the lowered-form checker.

pub(crate) mod call_foundations;
pub(crate) mod callable_contracts;
pub(crate) mod installed_interrupts;
pub(crate) mod task_activation;
