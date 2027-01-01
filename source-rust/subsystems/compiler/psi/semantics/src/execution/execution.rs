// Execution semantics over lowered `TerminalPsi` machines and modules.
//
// We group the six execution-layer analyses here: intra- and inter-machine
// control-flow graphs and dominance (`control_graph`), build-time evaluation
// scope and crash-freedom checks (`evaluation_scope`, `evaluation_crashes`),
// the canonical operation semantic table (`operations`), static service and
// operational effect reach (`static_reach`), and live frontiers/loans across
// suspending calls (`suspension_frontier`).

#[path = "control_graph/control_graph.rs"]
pub mod control_graph;
pub mod evaluation_crashes;
pub mod evaluation_scope;
pub(crate) mod operations;
pub mod secret_flow;
pub mod static_reach;
#[path = "suspension_frontier/suspension_frontier.rs"]
pub mod suspension_frontier;
