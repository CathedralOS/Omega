//! Stage 06 control flow checker tests.

pub(super) mod branch_warnings;
pub(super) mod build_purpose;
pub(super) mod every_refusal;
pub(super) mod fuel_recursion;
pub(super) mod guard_contradiction;
pub(super) mod loops;
pub(super) mod optimization;
pub(super) mod parallel_checks;
pub(crate) mod rankings;
pub(super) mod rule_violations;
pub(super) mod scalar_joins;
pub(super) mod synchronization;
pub(super) mod table_faults;
pub(super) mod termination;
pub(super) mod uninhabited_results;
