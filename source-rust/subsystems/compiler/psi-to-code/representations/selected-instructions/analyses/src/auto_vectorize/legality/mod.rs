//! Loop legality, container, disjointness, and memory-index analyses.
//!
//! Directory map (mirrors `source/.../selected-instructions/analyses/auto_vectorize/legality/`):
//! - `containers` (`containers.rs`): loop CFG and structural container legality helpers.
//! - `disjointness` (`disjointness.rs`): Stage-03 exclusivity and indexed array-field disjointness proofs.
//! - `memory_index` (`memory_index.rs`): loop CFG predecessors, pointer origins, and access-by-instruction maps.

use super::*;

pub(super) mod containers;
pub(super) mod disjointness;
pub(super) mod memory_index;
