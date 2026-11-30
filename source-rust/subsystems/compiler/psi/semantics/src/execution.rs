//! Control-flow graphs, evaluation scope and crashes, operation catalog, static reach, and suspension frontiers.

pub mod control_graph;
pub mod evaluation_crashes;
pub mod evaluation_scope;
pub(crate) mod operations;
pub mod static_reach;
pub mod suspension_frontier;
