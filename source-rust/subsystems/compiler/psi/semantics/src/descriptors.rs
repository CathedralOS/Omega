/*
Semantic judgments for borrowed byte/element descriptors, observable descriptor lifetimes
(`descriptor_lifetimes`), returned descriptor backing origins and payload histories
(`descriptor_results`), and membership presentations across selections and primitive stores.
*/

#[path = "descriptors/dataflow/dataflow.rs"]
pub(crate) mod dataflow;

#[path = "descriptors/descriptor_lifetimes/descriptor_lifetimes.rs"]
pub mod descriptor_lifetimes;
pub(crate) mod membership_presentations;
#[path = "descriptors/primitive_store_memberships/primitive_store_memberships.rs"]
pub(crate) mod primitive_store_memberships;
pub(crate) mod row_source;

#[path = "descriptors/descriptor_results/descriptor_results.rs"]
pub mod descriptor_results;
