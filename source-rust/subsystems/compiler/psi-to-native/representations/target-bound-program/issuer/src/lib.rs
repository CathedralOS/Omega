//! Private issuer token held only by stage 01 (`admitted-native-inputs-to-abstract-operations`).
#![forbid(unsafe_code)]

#[derive(Debug, Clone, Copy)]
pub struct TargetBindingIssuer(());

pub const BINDER: TargetBindingIssuer = TargetBindingIssuer(());
