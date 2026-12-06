//! Proof search fact tables, reachability, splitting, structural rules, translation, and transport.

pub(super) mod fact_tables;
pub(super) mod reach;
pub(super) mod splitting;
pub(super) mod structural;
pub(super) mod translation;
pub(super) mod transport;

pub use fact_tables::ProofSearchActivity;
