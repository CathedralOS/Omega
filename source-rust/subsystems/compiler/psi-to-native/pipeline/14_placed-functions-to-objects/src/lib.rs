/*
`publish_function_object` turns one placed native body into linkable text and
data, function and import symbols, and object-relative relocations. A
validator request also retains the placed text so the object can be rebuilt
and compared. `body_object` places literals, descriptors and private
references before image composition can bind them.
*/

/*
Image composition reads `PublishedFunctionObject`, `ObjectPlan`, and
`RelocationPlan` directly from `representations/object-file` and
`representations/object-file/published` without linking this stage.

We use the following rules when composing plans.
- `target_matrix` names one row for each of the six 64-bit `(architecture, object_format)`
  pairs (`Aarch64` and `X86_64`, each with `Elf`/`Coff`/`MachO`) in an exhaustive
  match, so a new architecture or format fails to compile instead of falling back
  to a wildcard row.
- `RelocationOrigin::SemanticOperation` and `RelocationOrigin::SemanticEdge`
  remain distinct variants even though both carry a symbol handle
  and a `u64`, because operation and edge identities live in disjoint integer
  namespaces that can collide as raw numbers.
- `object_symbol_handle_by_foreign_locator` and `object_function_symbol` scan
  the entire remaining table after a match and return an invalid handle (or
  `None`) if a duplicate exists, turning ambiguous joins into hard failures.
- Function symbol names never use source names. A placed machine is named
  `omega_terminal_machine_{MachineId}`, or the target's entry symbol for the
  semantic entry. A callback target is named from its `MachineFunctionIdentity`:
  the caller's vocabulary marker and program fingerprint plus the callback-thunk
  placement index (`private_function_symbol_name`). Identical source names
  therefore cannot collide.
*/

mod bridge_object;
pub use bridge_object::{
    build_callable_entry_transport, build_foreign_adapter_object, build_private_entry_object,
};
pub mod body_object;
mod fragment_container;
pub mod text_section;

pub use fragment_container::{
    publish_function_object, validate_optimized_relocation_free_object_container,
};
pub(crate) use native_object::{
    FunctionSymbolPlan, FunctionUnwindPlan, ImportRelocationError, ObjectLocalSymbolId, ObjectPlan,
    ObjectSymbolHandle, PlacedImportCall, RelocationFreeFunctionSymbol, RelocationFreeObjectError,
    RelocationFreeObjectNormalizedImport, RelocationFreeObjectPlan,
    RelocationFreeObjectRelocationRequirements, RelocationFreeObjectSymbolLinkage,
    RelocationFreeObjectSymbolPolicy, RelocationFreeObjectSymbolRole,
    RelocationFreeObjectTextSection, RelocationFreeObjectUnresolvedForeignCall, RelocationKind,
    RelocationOrigin, RelocationPlan, RelocationRecord, SectionKind, SectionPlan, SymbolKind,
    SymbolPlan, SymbolSection, canonical_normalized_foreign_import_symbol_name,
    canonical_private_machine_symbol_name, entry_symbol_name, invocation_relocation_origin,
    object_function_reference, object_symbol_handle_by_import_locator, object_target_policy,
    private_function_symbol_name, validate_relocation_free_object,
};
pub(crate) use published_object::{
    ObjectByteLiteralAddress, ObjectByteLiteralPool, ObjectForeignCall, ObjectPublication,
    derive_normalized_foreign_call_custody,
};
pub(crate) use text_section::{
    RelocationFreeObjectFromTextError, construct_relocation_free_object_from_text,
    validate_relocation_free_object_from_text,
};

pub mod program_entry_object;
