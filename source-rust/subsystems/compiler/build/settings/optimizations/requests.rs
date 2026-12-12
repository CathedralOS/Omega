//! Product optimization requests and subtractive release overlays.
//! Native programs carry the settled selections; they never interpret these requests.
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
