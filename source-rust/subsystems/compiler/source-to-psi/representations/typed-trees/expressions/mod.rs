//! Typed value expressions, access plans and constant encodings.

pub(crate) mod access_views_and_commitments;
#[cfg(test)]
mod canonical_const_carrier_tests;
pub(crate) mod canonical_values;
pub(crate) mod constant_values;
#[path = "references/references.rs"]
pub mod references;
pub mod values;
