// Entry point for product optimization requests and subtractive release
// overlays (`optimization_requests`).
//
// Re-exports `OptimizationSelections`, `OptimizationReportRequest`, and the
// `rollback` overlay types so build orchestration can validate rollback scope
// against the requested product phase and settle effective selections before
// compilation begins.

// Scope boundary: native programs receive only the settled selections and
// never interpret rollback or report requests.

#![forbid(unsafe_code)]
mod report_request;
#[path = "rollback/rollback.rs"]
mod rollback;
use optimization_selections::Optimization;
pub use optimization_selections::OptimizationSelections;
pub use report_request::OptimizationReportRequest;
pub use rollback::{
    OptimizationRollback, OptimizationRollbackInputError, OptimizationRollbackReceipt,
    OptimizationRollbackSettlement, RollbackScope,
};
