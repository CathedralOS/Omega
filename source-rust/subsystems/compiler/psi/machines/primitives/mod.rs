// Structured primitive operation payloads embedded in `OperationKind`:
// - `atomic`: atomic memory access events, RMW kinds, and ordering legality checks.
// - `float_result_policy`: trapping vs. saturating post-processing of raw IEEE floats.
// - `register_access`: privileged and unprivileged architectural register/port events.
// - `trapping_integer`: integer arithmetic, shift, and conversion ops that may trap.
//
// Each payload owns its own operand iteration and `map_operands` remapping so
// `OperationKind::map_scalar_uses` delegates cleanly without duplicating variant arms.

//! Atomic, float-policy, register-access, and trapping-integer machine primitives.

pub(crate) mod atomic;
pub(crate) mod float_result_policy;
pub(crate) mod register_access;
pub(crate) mod trapping_integer;
