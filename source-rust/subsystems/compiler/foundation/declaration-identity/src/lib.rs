// Durable declaration identities, builtin rosters, and retained symbol spellings.
//
// We centralize the compiler's source-free and authored declaration identity
// vocabulary here so every stage speaks the same handles and slot ordinals:
// - `builtin`: closed `BuiltinTypeAtom` / `BuiltinType` / `BuiltinTypeMember`
//   rosters and fixed `core::*` mathematical declarations (`FixedCoreDeclaration`),
//   each pinned to an exact root-child ordinal.
// - `primitive`: scalar projection (`PrimitiveType`) shared by tree stages and
//   the lowered reader.
// - `symbol`: `Symbol` hierarchy records, `SymbolKind`, `SymbolPath`, and
//   `SymbolName` (borrowing slices from `Arc<str>` source buffers when possible).
// - `root_grants`: authored root-grant records preserved for binding verification.
// - `fnv_table`: open-addressed `SpanDeclHashTable` with O(dirty) resets for
//   per-scope / per-machine `(span, parent_decl)` lookups.

// Name resolution, lexical scoping, and cross-package selection authority belong
// to `source-compiler` and `declaration-scope`, not this crate. We store only the
// identities, spellings, and fixed root-slot contracts.

// Roster and root-ordinal contracts are tested in `tests/builtin_contracts.rs`;
// `fnv_table`, `primitive`, and `symbol::name` carry inline unit tests.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]
mod builtin;
pub mod fnv_table;
mod primitive;
mod symbol;
pub use builtin::{
    BUILTIN_TYPE_COUNT, BuiltinType, BuiltinTypeAtom, BuiltinTypeMember, FixedCoreDeclaration,
};
pub use fnv_table::{SpanDeclHashTable, SpanDeclKey};
pub use language_core::BuiltinFunction;
pub use primitive::PrimitiveType;
pub mod root_grants;
pub use symbol::kind::SymbolKind;
pub use symbol::name::{SymbolName, SymbolNameRef};
pub use symbol::path::SymbolPath;
pub use symbol::{Symbol, SymbolHandle, SymbolNameHandle, SymbolSpan};
/// One exact formal occurrence within its source callable's ordered telescope.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ParameterOccurrence {
    pub ordinal: usize, // Zero-based position in the owning callable's formal telescope.
    pub symbol: SymbolHandle, // Exact parameter symbol handle at `ordinal`.
}
