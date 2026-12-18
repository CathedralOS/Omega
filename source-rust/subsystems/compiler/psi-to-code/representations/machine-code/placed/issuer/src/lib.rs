// Private capability token restricting `placed_body` construction to stage 12.
//
// `PlacementIssuer` has a private unit field so external crates cannot mint it
// directly; only crates granted access to `PLACER` (stage 12,
// `selected-form-encoding-to-resolved-layout`) can call `from_placement`
// constructors in `placed_body`.

// This crate carries no layout state or verification logic — only the zero-sized
// token that enforces constructor custody across the stage boundary.

#![forbid(unsafe_code)]

#[derive(Debug, Clone, Copy)]
pub struct PlacementIssuer(());

pub const PLACER: PlacementIssuer = PlacementIssuer(());
