//! The production kernel consumes token snapshots from the linear analysis.
//! The older protocol kernels remain paired with their extractor tests.

#[cfg(test)]
mod kernel;
#[cfg(test)]
mod masked_cycles;
#[cfg(test)]
mod predicates;

#[cfg(test)]
pub(in crate::storage::synchronization) use kernel::{
    async_entry_is_enabled, check_lock_order_acyclic, check_protocol_composition,
    lock_resource_must_equal, resource_is_async_backed,
};
#[cfg(test)]
pub(in crate::storage::synchronization) use masked_cycles::{
    MaskedCfgEdge, masked_subgraph_is_acyclic,
};
#[cfg(test)]
pub(in crate::storage::synchronization) use predicates::{
    ValuePredicate, WriteEffect, scalar_to_u64,
};

pub(super) mod token_wait_dag;
