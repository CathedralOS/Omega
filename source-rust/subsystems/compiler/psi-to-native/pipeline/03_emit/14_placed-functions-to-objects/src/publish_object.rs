//! Publish placed native bodies and resolved entry layouts into linkable
//! objects through [`publish`].
//!
//! [`publish`] is the single producer entry point for stage 14. It accepts any
//! sealed [`PlacedForm`] — a [`placed_body::FunctionPlacement`] from stage 13
//! or one of the resolved entry records under [`resolved_layout::entries`] from
//! stage 12 — and returns the corresponding object issued by
//! [`published_object`]. Independent replay verification enters through
//! [`validate_optimized_relocation_free_object_container`].
//!
//! Module layout:
//! - [`fragment_container`]: function-body object publication and replay validation.
//! - [`body_object`]: literals, descriptors, imports, and private references.
//! - [`text_section`]: relocation-free text section construction.
//! - [`bridge_object`] and [`program_entry_object`]: adapter, callable, hosted, and physical entry objects.
//!
//! Image composition reads `PublishedFunctionObject`, `ObjectPlan`, and
//! `RelocationPlan` directly from `representations/object-file` and
//! `representations/object-file/published` without linking this stage.
//!
//! We use the following rules when composing plans:
//! - `target_matrix` names one row for each of the six 64-bit `(architecture, object_format)`
//!   pairs (`Aarch64` and `X86_64`, each with `Elf`/`Coff`/`MachO`) in an exhaustive
//!   match, so a new architecture or format fails to compile instead of falling back
//!   to a wildcard row.
//! - `RelocationOrigin::SemanticOperation` and `RelocationOrigin::SemanticEdge`
//!   remain distinct variants even though both carry a symbol handle
//!   and a `u64`, because operation and edge identities live in disjoint integer
//!   namespaces that can collide as raw numbers.
//! - `object_symbol_handle_by_foreign_locator` and `object_function_symbol` scan
//!   the entire remaining table after a match and return an invalid handle (or
//!   `None`) if a duplicate exists, turning ambiguous joins into hard failures.
//! - Function symbol names never use source names. A placed machine is named
//!   `omega_terminal_machine_{MachineId}`, or the target's entry symbol for the
//!   semantic entry. A callback target is named from its `MachineFunctionIdentity`:
//!   the caller's vocabulary marker and program fingerprint plus the callback-thunk
//!   placement index (`private_function_symbol_name`). Identical source names
//!   therefore cannot collide.
//!
//! Only a placed body issued by stage 13 or a resolved entry issued by stage 12
//! can enter object publication:
//! ```compile_fail,E0277
//! fn skip_placement(raw: machine_code::RelocationFreeTextSectionPlacement) {
//!     let _ = object_file::publish(raw);
//! }
//! ```
//! ```compile_fail,E0277
//! fn skip_layout(encoded_bytes: Vec<u8>) {
//!     let _ = object_file::publish(encoded_bytes);
//! }
//! ```
//! Only stages 12 and 13 import their respective issuers:
//! ```compile_fail,E0432
//! use placed_body_issuer::PLACER;
//! ```
//! ```compile_fail,E0432
//! use resolved_layout_issuer::RESOLVER;
//! ```
//! Internal object-assembly modules are not part of stage 14's public surface:
//! ```compile_fail,E0603
//! use object_file::body_object::assemble;
//! ```
//! ```compile_fail,E0603
//! use object_file::text_section::construct_relocation_free_object_from_text;
//! ```
//! ```compile_fail,E0603
//! use object_file::program_entry_object::build_hosted_program_object;
//! ```

#![forbid(unsafe_code)]

#[path = "body_object/body_object.rs"]
mod body_object;
mod bridge_object;
mod fragment_container;
mod program_entry_object;
mod text_section;

#[cfg(feature = "test-support")]
pub mod test_support {
    //! Test-only readback helpers for verifying body-object import relocations.
    pub use crate::body_object::{Error as BodyObjectError, imports::readback as readback_imports};
}

pub use fragment_container::validate_optimized_relocation_free_object_container;

mod sealed {
    pub trait PlacedFormSealed {
        type Published;
        fn publish_placed(self) -> Self::Published;
    }
}

/// A placed function body from stage 13 or resolved entry layout from stage 12
/// that stage 14 publishes into a [`published_object`] record.
pub trait PlacedForm: sealed::PlacedFormSealed {}

/// Publish one placed function body or resolved entry layout as an object.
pub fn publish<T: PlacedForm>(input: T) -> T::Published {
    input.publish_placed()
}

pub(crate) use native_object::{
    FunctionSymbolPlan, FunctionUnwindPlan, ImportRelocationError, ObjectLocalSymbolId, ObjectPlan,
    ObjectSymbolHandle, PlacedImportCall, RelocationFreeFunctionSymbol, RelocationFreeObjectError,
    RelocationFreeObjectNormalizedImport, RelocationFreeObjectPlan,
    RelocationFreeObjectRelocationRequirements, RelocationFreeObjectSymbolLinkage,
    RelocationFreeObjectSymbolPolicy, RelocationFreeObjectSymbolRole,
    RelocationFreeObjectTextSection, RelocationFreeObjectUnresolvedForeignCall, RelocationKind,
    RelocationOrigin, RelocationPlan, RelocationRecord, SectionKind, SectionPlan, SymbolKind,
    SymbolPlan, SymbolSection, canonical_normalized_foreign_import_symbol_name,
    canonical_private_machine_symbol_name, entry_symbol_name, object_target_policy,
    private_function_symbol_name, validate_relocation_free_object,
};
#[cfg(feature = "test-support")]
pub(crate) use native_object::{
    invocation_relocation_origin, object_function_reference, object_symbol_handle_by_import_locator,
};
pub(crate) use published_object::{
    ObjectByteLiteralAddress, ObjectByteLiteralPool, ObjectForeignCall, ObjectPublication,
    derive_normalized_foreign_call_custody,
};
pub(crate) use text_section::{
    RelocationFreeObjectFromTextError, construct_relocation_free_object_from_text,
    validate_relocation_free_object_from_text,
};
