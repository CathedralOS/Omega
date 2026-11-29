//! Object plans, symbol and section naming rules, and relocation-free object
//! records produced by stage 14 and consumed by stage 15.
#![forbid(unsafe_code)]

mod names;
mod object_plan;
mod relocation_free_object;
mod target_matrix;

pub use names::{
    entry_symbol_name, normalized_foreign_import_symbol_name, normalized_import_symbol_name,
    object_function_reference, object_function_symbol, object_symbol_handle_by_foreign_locator,
    object_symbol_handle_by_import_locator, object_symbol_name, private_function_symbol_name,
    section_name,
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
