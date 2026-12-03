//! Control-flow graphs, evaluation scope and crashes, operation catalog, static reach, and suspension frontiers.

#[path = "execution/control_graph/control_graph.rs"]
pub mod control_graph;
pub mod evaluation_crashes;
pub mod evaluation_scope;
pub(crate) mod operations;
pub mod static_reach;
#[path = "execution/suspension_frontier/suspension_frontier.rs"]
pub mod suspension_frontier;
