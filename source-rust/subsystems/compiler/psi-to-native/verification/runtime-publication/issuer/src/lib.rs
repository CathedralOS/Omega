//! Private issuer token held only by `verified-optimization-input`.
#![forbid(unsafe_code)]

#[derive(Debug, Clone, Copy)]
pub struct RuntimeInputIssuer(());

pub const RUNTIME_INPUT_ISSUER: RuntimeInputIssuer = RuntimeInputIssuer(());
