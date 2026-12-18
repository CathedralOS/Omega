//! Unit tests for receiving foundation validation.

// We cover five focused receiving-validation invariants here:
// - `callback_registrar_owner_tests`: callback registrars stay scoped to their owning machine
//   even when local operation IDs repeat across machines.
// - `declaration_observation_tests`: bodyless declaration contract predicates resolve against
//   input and result declarations and reject write-only roots.
// - `installed_interrupt_owner_tests`: installed interrupt registrations and callbacks stay
//   bound to their exact owning machine and core installation call.
// - `owned_replacement_tests`: whole-root `ReplaceDiscardable` stores require discardable
//   prior contents without linear claims or nominal cleanup.
// - `service_parent_tests`: service parent graphs enforce full transitive ancestor closure,
//   iterative cycle detection, and distinct live identity table entries.

mod callback_registrar_owner_tests;
mod declaration_observation_tests;
mod installed_interrupt_owner_tests;
mod owned_replacement_tests;
mod service_parent_tests;
