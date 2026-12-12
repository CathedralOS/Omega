//! Foundation types and universal (`∀`) witness-checking kernel for the
//! Unified Synchronization Verifier.
//!
//! See `wiki/drafts/designs/unified_synchronization_verifier.md`.

mod kernel;
mod masked_cycles;
mod predicates;

pub(in crate::storage::synchronization) use kernel::{
    async_entry_is_enabled, check_lock_order_acyclic, check_protocol_composition,
    lock_resource_must_equal, resource_is_async_backed,
};
pub(in crate::storage::synchronization) use masked_cycles::{
    MaskedCfgEdge, masked_subgraph_is_acyclic,
};
pub(in crate::storage::synchronization) use predicates::{
    ValuePredicate, WriteEffect, scalar_to_u64,
};
