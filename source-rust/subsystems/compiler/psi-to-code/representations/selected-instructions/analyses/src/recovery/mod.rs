// Pre-allocation register-pressure recovery and incremental reanalysis.
// `allocation_recovery_catalog` maps optimization flags to recovery procedures
// and availability requirements; `spill_choice` selects pressure victims;
// `recovery_classification` determines whether a chosen victim qualifies for
// immediate rematerialization; `rewriting` provides block/edge and operand
// rewrite helpers over `SelectedInstructionPlan`; and `recovery_reanalysis`
// incrementally recomputes liveness, live ranges, and allocation legality for
// only the functions changed by a rewrite.

//! Spill choice, pressure recovery classification, reanalysis, and operand rewriting.

pub(crate) mod allocation_recovery_catalog;
#[path = "recovery_classification/recovery_classification.rs"]
pub mod recovery_classification;
pub(crate) mod recovery_reanalysis;
#[path = "rewriting/rewriting.rs"]
pub mod rewriting;
#[path = "spill_choice/spill_choice.rs"]
pub mod spill_choice;
