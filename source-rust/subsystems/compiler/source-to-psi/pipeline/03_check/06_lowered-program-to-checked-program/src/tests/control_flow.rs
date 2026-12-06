//! Stage 06 control flow checker tests.

#[path = "control_flow/branches/branch_warnings.rs"]
pub(super) mod branch_warnings;
pub(super) mod build_purpose;
#[path = "control_flow/diagnostics/every_refusal.rs"]
pub(super) mod every_refusal;
#[path = "control_flow/termination/fuel_recursion.rs"]
pub(super) mod fuel_recursion;
#[path = "control_flow/branches/guard_contradiction.rs"]
pub(super) mod guard_contradiction;
#[path = "control_flow/termination/loops.rs"]
pub(super) mod loops;
pub(super) mod optimization;
pub(super) mod parallel_checks;
#[path = "control_flow/termination/rankings/rankings.rs"]
pub(crate) mod rankings;
#[path = "control_flow/diagnostics/rule_violations.rs"]
pub(super) mod rule_violations;
#[path = "control_flow/branches/scalar_joins.rs"]
pub(super) mod scalar_joins;
pub(super) mod synchronization;
#[path = "control_flow/diagnostics/table_faults.rs"]
pub(super) mod table_faults;
#[path = "control_flow/termination/termination.rs"]
pub(super) mod termination;
#[path = "control_flow/branches/uninhabited_results.rs"]
pub(super) mod uninhabited_results;
