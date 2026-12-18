// Call lowering, ABI argument marshaling, result capture, and tail-call promotion for Stage 05.
//
// We route each legalized call form to its dedicated emitter: `scalar_call` for calls
// returning a single scalar, `unit_call` for unit and aggregate-returning calls (including
// register-fragment capture and indirect hidden-pointer results), `cleanup_call` for owned
// affine/linear cleanup actions on exit edges, and `normalized_foreign` for boundary calls
// that marshal callbacks, floating-point control save/restore, and foreign result buffers.
// All of them share `call_arguments` to validate call constraint keys, marshal scalar/wide/
// structural operands into ABI-ordered virtual registers or outgoing stack slots, and notify
// `live_float_registers` of call barriers. After block lowering and jump contraction finish,
// `tail_call::promote_with_register_flags` rewrites strict-tail direct internal calls into
// `SelectedTerminator::TailCall`.

// Scope boundary: this module lowers direct calls, cleanup calls, and normalized foreign
// invocations. Non-returning `InvokeNoNormal` and `ProcessExit` terminators live in
// `control_flow/`, and raw aggregate memory staging lives in `aggregates/`.

pub(crate) mod call_arguments;
pub(crate) mod cleanup_call;
#[path = "normalized_foreign/normalized_foreign.rs"]
pub(crate) mod normalized_foreign;
pub(crate) mod scalar_call;
pub(crate) mod tail_call;
pub(crate) mod unit_call;
