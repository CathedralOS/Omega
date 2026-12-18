//! We link compiler rows with typed handles. The two 32-bit coordinates name a
//! slot and its generation in the issuing arena, so the backing buffer can grow
//! without invalidating those links. A dense `Arena` starts with one generation
//! for all its rows. When we retire a row, we track its occupancy and advance
//! its generation. Reusing the slot then gives the new row a different handle.
//!
//! Slot zero names absence. `Arena::get` reads the shared default at zero and
//! rejects an unresolved nonzero handle. Use `Arena::try_get` when a handle may
//! be stale.
//!
//! `HierarchyArena` stores a parent's children as a contiguous handle span.
//! `OrderedRootArena` maintains a root order over its backing arena.
//! `RetainedArena` lets a continuation append rows while sharing published
//! pages. `RootedArena` lets different declaration rosters share record
//! batches, which `RetainedRows` can expose in logical order.
//!
//! The unit tests in `arena.rs` and `paged.rs` cover handle reuse, stale
//! lookups, and revision tracking.
//!
//! Insert a row, edit it, retire it, and verify that reusing the slot gives a
//! new handle whose generation rejects the retired handle.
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

mod handle_set;
pub use handle_set::{HandleSet, HandleSetIntoIter};

mod id_table;
pub use id_table::{IdSet, IdTable, IdTableBuildError, NonDenseIdentities, NumericId};

mod normalized_set;
pub use normalized_set::NormalizedIdentitySet;

mod fnv_table;
pub use fnv_table::{
    FlatFnvMap, FlatStrFnvMap, FnvKey, fnv1a_hash_bytes, fnv1a_hash_scoped_str, fnv1a_mix_bytes,
    fnv1a_mix_u32, fnv1a_mix_u64,
};
