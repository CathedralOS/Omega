//! Foundation types for the Unified Synchronization Verifier.
//!
//! See `wiki/drafts/designs/unified_synchronization_verifier.md`.

mod masked_cycles;
mod predicates;

pub(in crate::storage::synchronization) use masked_cycles::{
    MaskedCfgEdge, masked_subgraph_is_acyclic,
};
pub(in crate::storage::synchronization) use predicates::{
    ValuePredicate, WriteEffect, scalar_to_u64,
};
