/*
Pre-erasure resolved-tree validation and proposition typing: bare case equality
rejection (`equality`), case-dispatch exhaustiveness (`exhaustiveness`), and proposition
formulas (`proposition`).
*/

pub(crate) mod equality;

#[path = "equality_and_exhaustiveness/exhaustiveness/exhaustiveness.rs"]
pub(crate) mod exhaustiveness;

pub(crate) mod proposition;

#[cfg(test)]
mod equality_identity_tests;
