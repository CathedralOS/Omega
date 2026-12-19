#![deny(clippy::wildcard_enum_match_arm)]
// Object plans, symbol and section naming rules, target policy rows, and
// relocation-free object validation shared between stage 14 (`object-file`)
// and stage 15 (`image-emission`).
//
// We separate two layers of object representation: `ObjectPlan` + `RelocationPlan`
// hold the arena-backed mutable sections, symbols, unwind frames, and relocations
// consumed by container/image builders, while `RelocationFreeObjectPlan` captures
// a dense, validated text-section object whose internal control flow is already
// resolved and whose only remaining patch fields are explicit normalized foreign
// imports, fixed activations, or image addresses. Target-specific entry spellings,
// section names, and text alignments come from the exhaustive `object_target_policy`
// matrix so adding a new architecture or format forces an explicit policy row.
//
// Scope boundary: this crate defines object-level plans, canonical symbol naming,
// and structural validation only. Emitting ELF/Mach-O/COFF container bytes and
// rebasing object-relative offsets into final images live in stage 15.
#![forbid(unsafe_code)]

mod names;
mod object_plan;
mod relocation_free_object;
mod target_matrix;

pub use names::{
    entry_symbol_name, normalized_foreign_import_symbol_name, normalized_import_symbol_name,
    object_function_reference, object_function_symbol, object_symbol_handle_by_foreign_locator,
    object_symbol_handle_by_import_locator, object_symbol_name, private_function_symbol_name,
};
pub use object_plan::{
    FunctionSymbolPlan, FunctionUnwindPlan, ImportRelocationError, NormalizedImportPlan,
    ObjectContainerOutput, ObjectFileLayout, ObjectPlan, ObjectSymbolHandle, PlacedImportCall,
    RelocationKind, RelocationOrigin, RelocationPlan, RelocationRecord, SectionKind, SectionPlan,
    SymbolKind, SymbolPlan, SymbolSection, invocation_relocation_origin, relocation_kind_tag,
};
pub use relocation_free_object::{
    ObjectLocalSymbolId, RelocationFreeFunctionSymbol, RelocationFreeObjectError,
    RelocationFreeObjectNormalizedImport, RelocationFreeObjectPlan,
    RelocationFreeObjectRelocationRequirements, RelocationFreeObjectSymbolLinkage,
    RelocationFreeObjectSymbolPolicy, RelocationFreeObjectSymbolRole,
    RelocationFreeObjectTextSection, RelocationFreeObjectUnresolvedForeignCall,
    canonical_normalized_foreign_import_symbol_name, canonical_private_machine_symbol_name,
    validate_relocation_free_object,
};
pub use target_matrix::{ObjectTargetPolicy, object_target_policy};
