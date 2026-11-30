//! Private issuer token held only by stage 12 (`selected-form-encoding-to-resolved-layout`).
#![forbid(unsafe_code)]

#[derive(Debug, Clone, Copy)]
pub struct LayoutIssuer(());

pub const RESOLVER: LayoutIssuer = LayoutIssuer(());
