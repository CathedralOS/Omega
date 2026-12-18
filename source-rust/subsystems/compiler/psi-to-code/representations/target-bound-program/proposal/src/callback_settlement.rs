// We settle native callback placements and registrar imports before Stage 02
// lowering:
// - `placement`: indexes each `TerminalCallbackApplication`'s registrar
//   operation via `CallbackTerminalOperations` (sorted `(MachineId, OperationId)`
//   table checking exact multiplicity 1), joins inbound and registrar
//   `BoundaryCallingApplication`s through `TerminalCallingTelescope`, and
//   derives direct or field-level private callback materializations.
// - `installed_placement`: runs the same placement join for installed
//   interrupt registrations and verifies that exactly one callback destination
//   matches the registration's timer slot commitment and encoding.
// - `registrar_imports`: pairs each ordered registrar occurrence with its
//   outbound calling plan and selected import row.

// This module verifies and pairs callback calling plans and registrar
// occurrences; it does not synthesize callback thunks or patch interrupt
// tables.

mod operations;
mod placement;
pub use placement::settle_native_callback_placements;
mod installed_placement;
pub use installed_placement::settle_installed_callback_placements;
mod registrar_imports;
pub use operations::CallbackTerminalOperations;

pub use registrar_imports::{CallbackRegistrarOccurrence, settle_callback_registrar_imports};
