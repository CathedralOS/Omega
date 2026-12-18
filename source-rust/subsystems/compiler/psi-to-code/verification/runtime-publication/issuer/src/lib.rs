// We define the zero-sized private-field capability token `RuntimeInputIssuer`
// so only `verified-optimization-input` (which depends on this private issuer
// crate) can construct an `AdmittedRuntimeInput`. Because the inner `()` field
// is private and `RUNTIME_INPUT_ISSUER` is only exposed through this crate,
// downstream callers cannot forge runtime input custody.

// This crate carries no runtime state and performs no validation; its sole
// role is compile-time issuance control.

#![forbid(unsafe_code)]

#[derive(Debug, Clone, Copy)]
pub struct RuntimeInputIssuer(());

pub const RUNTIME_INPUT_ISSUER: RuntimeInputIssuer = RuntimeInputIssuer(());
