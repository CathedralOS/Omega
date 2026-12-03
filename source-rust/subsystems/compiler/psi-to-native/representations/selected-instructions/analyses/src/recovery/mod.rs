//! Spill choice, pressure recovery classification, reanalysis, and operand rewriting.

pub(crate) mod allocation_recovery_catalog;
#[path = "recovery_classification/recovery_classification.rs"]
pub mod recovery_classification;
pub(crate) mod recovery_reanalysis;
#[path = "rewriting/rewriting.rs"]
pub mod rewriting;
#[path = "spill_choice/spill_choice.rs"]
pub mod spill_choice;
