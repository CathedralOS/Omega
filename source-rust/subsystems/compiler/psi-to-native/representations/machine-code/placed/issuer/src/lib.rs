//! Private issuer token held only by stage 13 (`function-layout`).
#![forbid(unsafe_code)]

#[derive(Debug, Clone, Copy)]
pub struct PlacementIssuer(());

pub const PLACER: PlacementIssuer = PlacementIssuer(());
