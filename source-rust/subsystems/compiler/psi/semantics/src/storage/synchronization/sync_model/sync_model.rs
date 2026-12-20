// Anchor for `storage::synchronization::sync_model`: re-exports the Layer 3
// universal (`∀`) witness-checking kernel for the Unified Synchronization
// Verifier. `predicates.rs` defines exact 64-bit `ValuePredicate` and
// `WriteEffect` implication; `kernel.rs` checks lock-order acyclicity over
// `ConflictCheck`, monotone fixed-point wait discharge, async-worker enabling,
// and compositional signal/capacity-pool progress; `masked_cycles.rs` checks
// that interrupt-masked CFG subgraphs are acyclic.

// Scope boundary: this module only verifies already-extracted graphs,
// predicates, and protocols. Extracting lock edges, wait predicates, and CFG
// edges from `TerminalModule` belongs to the sibling `lock_order`,
// `private_cells`, `spin`, and `composition` modules.

// Design reference: `wiki/drafts/designs/unified_synchronization_verifier.md`.
// Exhaustive unit tests live alongside each submodule (`predicates.rs`,
// `masked_cycles.rs`, `kernel.rs`, and `token_wait_dag.rs`).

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

// Compile the closed-composition checker in tests until the caller cutover.
#[cfg(test)]
pub(super) mod token_wait_dag;
