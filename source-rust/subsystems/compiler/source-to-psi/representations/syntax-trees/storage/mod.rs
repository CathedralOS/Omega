//! Syntax-tree structural equality, page relocation, paged table macros, and dense side-tables.

// Shared storage infrastructure for `SyntaxTrees`:
// - `paged_tables`: the `paged_roster!` macro that keeps all `PagedArenaSet`
//   arenas and nested rosters synchronized across checkpoints, page creation,
//   adoption, and relocation.
// - `relocation`: `SyntaxRelocate` and `PageRelocation`, which rebase a
//   standalone single-page forest's handles and `SourceId`s onto admitted
//   coordinates.
// - `equality`: `SyntaxEquivalent`, which compares trees by logical spelling
//   across independent `SyntaxTextOwner` instances.
// - `side_table`: `DenseHandleIndex`, `DenseSyntaxIndex`, `DenseSideTable`, and
//   `DenseSentinelTable` for O(1) dense indexing over frozen paged arenas.

pub(crate) mod equality;
pub(crate) mod paged_tables;
pub(crate) mod relocation;
pub(crate) mod side_table;
