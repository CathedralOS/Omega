//! We link compiler rows with typed handles (`Handle<T>`). Two 32-bit
//! coordinates name a 1-based slot and its nonzero generation in the issuing
//! arena, so backing buffers can grow without invalidating stored references. A
//! dense `Arena` starts with one generation for all its rows and allocates no
//! per-slot metadata until a row is retired; retiring a row materializes
//! occupancy and generation tables and advances the slot's generation so
//! reusing the slot issues a distinct handle.
//!
//! Slot zero names absence. `Arena::get` reads the shared default at zero and
//! panics on an unresolved nonzero handle; `Arena::get_mut` refuses handle zero
//! too so the shared default can never be mutated. Use `Arena::try_get` when a
//! handle may be stale. Generation checks catch stale slots within one arena
//! and across distinct starting generations, but two separate arenas minted
//! with the same generation remain the caller's responsibility to keep apart.
//!
//! Beyond the dense `Arena`, this crate provides specialized storage for
//! different sharing and ordering shapes:
//! - `HierarchyArena` stores a parent's children as a contiguous handle span.
//! - `OrderedRootArena` keeps an explicit root order over retained storage.
//! - `PagedArenaSet` routes handles to per-generation pages shared via `Arc`,
//!   alongside `OwnedInterner` and `OwnedTextInterner`.
//! - `RetainedArena` lets continuations append rows in private pages while
//!   sharing published pages under stable absolute slot numbers.
//! - `RootedArena` shares immutable record batches across forks and projected
//!   rosters, exposed through `RootRows` and `RetainedRows`.
//! - `HandleSet`, `HandleKeyMap`, `IdTable`, `IdSet`, and
//!   `NormalizedIdentitySet` provide compact sets and maps over handles and
//!   dense numeric IDs.
//!
//! Four plain-data primitives serve every compiler stage. Use them before
//! writing a private copy:
//! - `EpochMarks` flags dense `u32` IDs and clears in O(1).
//! - `CsrTable` packs variable-length rows into flat offsets and items.
//! - `DirectProbeTable` maps sparse keys inline and clears in O(1).
//! - `FlatSlab` holds a 64-byte-aligned, pointer-free format that
//!   `AlignedSlabCursor` reads in place.
//!
//! Unit tests live alongside each module (`arena/tests.rs`, `paged/tests.rs`,
//! `retained/tests.rs`, `rooted/tests.rs`), and contiguous span integration
//! tests live in `tests/handle_spans.rs`.
//!
//! Insert a row, edit it, retire it, and verify that reusing the slot issues a
//! new generation that rejects the retired handle:
//!
//! ```
//! use arena::Arena;
//!
//! let mut rows = Arena::new();
//! let first = rows.insert(7u64);
//! assert_eq!(*rows.get(first), 7);
//!
//! *rows.get_mut(first) = 11;
//! assert_eq!(*rows.get(first), 11);
//!
//! assert!(rows.free(first));
//! let next = rows.insert(9);
//! assert_eq!(next.arena_index(), first.arena_index());
//! assert!(rows.try_get(first).is_none());
//! assert_eq!(*rows.get(next), 9);
//! ```

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

#[path = "arena/arena.rs"]
mod arena;
mod index_map;
#[path = "paged/paged.rs"]
mod paged;
mod retained;
mod retained_rows;
#[path = "rooted/rooted.rs"]
mod rooted;
pub use retained::{RetainedArena, RetainedArenaSplitHeader};
pub use retained_rows::{RetainedRows, RetainedRowsIter};
pub use rooted::{RootRows, RootRowsIter, RootedArena};

pub use arena::{
    Arena, ArenaIter, ArenaSlotStorage, ArenaSpanInserter, ArenaStorageView, Handle, HandleSpan,
    HierarchyArena, HierarchyNode, HierarchyStorage, OrderedRootArena, OrderedRootArenaIter,
    SpanHandles,
};
pub use index_map::{BuildIndexHasher, HandleKeyMap, IndexHasher};
pub use paged::{OwnedInterner, OwnedTextInterner, PagedArenaFrontier, PagedArenaSet};

mod csr_table;
pub use csr_table::{CsrBuilder, CsrError, CsrFill, CsrTable};

mod direct_probe;
pub use direct_probe::DirectProbeTable;

mod epoch_marks;
pub use epoch_marks::EpochMarks;

mod flat_slab;
pub use flat_slab::{
    AlignedSlabCursor, FlatSlab, FlatSlabWriter, SLAB_ALIGNMENT, SlabError, SlabHeader,
};

mod handle_set;
pub use handle_set::{HandleSet, HandleSetIntoIter};

mod id_table;
pub use id_table::{IdSet, IdTable, IdTableBuildError, NonDenseIdentities, NumericId};

mod inline_probe_table;
pub use inline_probe_table::InlineProbeTable;

mod normalized_set;
pub use normalized_set::NormalizedIdentitySet;

mod fnv_table;
pub use fnv_table::{
    FlatFnvMap, FlatStrFnvMap, FnvKey, fnv1a_hash_bytes, fnv1a_hash_scoped_str, fnv1a_mix_bytes,
    fnv1a_mix_u32, fnv1a_mix_u64,
};
