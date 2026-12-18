//! Private issuer token held only by stage 01 (`admitted-native-inputs-to-abstract-operations`).

// We mint a zero-sized capability token (`TargetBindingIssuer`) in its own
// crate so only stage 01 can depend on `BINDER` and construct
// `PreparedNativeExecution` or `BoundNativeCallable`. Its private unit field
// prevents any other crate from fabricating a token via struct literal syntax.

#![forbid(unsafe_code)]

#[derive(Debug, Clone, Copy)]
pub struct TargetBindingIssuer(());

pub const BINDER: TargetBindingIssuer = TargetBindingIssuer(());
