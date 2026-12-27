// Semantic judgments for borrowed byte/element descriptors, reference lifetimes,
// storage backing origins, and domain membership preservation.
//
// The submodules form a layered pipeline:
// - `descriptor_lifetimes`: canonical descriptor locations, path projections,
//   and per-step flow graphs for observable lifetimes and value locations.
// - `descriptor_results`: adapts `TerminalMachine`s into `DescriptorMachine`
//   rows, resolves payload histories and path versions, and checks value identity.
// - `dataflow`: runs fixed-point interprocedural origin and access propagation
//   over adapted `DescriptorMachine` rows.
// - `row_source`: shares adapted descriptor rows and type indexes through
//   `ModuleAnalyses` so multiple semantic checks avoid rebuilding closures.
// - `membership_presentations` and `primitive_store_memberships`: judge domain
//   membership preservation across carrier presentations and primitive stores.

#[path = "dataflow/dataflow.rs"]
pub(crate) mod dataflow;

#[path = "descriptor_lifetimes/descriptor_lifetimes.rs"]
pub mod descriptor_lifetimes;
pub(crate) mod membership_presentations;
#[path = "primitive_store_memberships/primitive_store_memberships.rs"]
pub(crate) mod primitive_store_memberships;
pub(crate) mod row_source;

#[path = "descriptor_results/descriptor_results.rs"]
pub mod descriptor_results;

pub(crate) fn purge_thread_local_scratch() {
    dataflow::purge_thread_local_scratch();
    descriptor_lifetimes::purge_thread_local_scratch();
}
