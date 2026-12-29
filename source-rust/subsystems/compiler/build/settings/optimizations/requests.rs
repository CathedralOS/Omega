// Build owns the selected optimizations and the optional human report.

#![forbid(unsafe_code)]
mod report_request;
pub use optimization_selections::{Optimization, OptimizationSelections};
pub use report_request::OptimizationReportRequest;
