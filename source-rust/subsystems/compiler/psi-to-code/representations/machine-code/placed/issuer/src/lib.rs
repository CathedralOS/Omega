//! Private issuer token held only by stage 12 (`selected-form-encoding-to-resolved-layout`).
#![forbid(unsafe_code)]

#[derive(Debug, Clone, Copy)]
pub struct PlacementIssuer(());

pub const PLACER: PlacementIssuer = PlacementIssuer(());
