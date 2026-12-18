// Syntax node for `TypeAliasDefinition`, retaining both the authored expansion
// and the resolved expansion handle.

use crate::identifier::Identifier;
use crate::item::{GenericConformanceBound, TypeParameter};
use crate::types::TypeReferenceHandle;
use arena::HandleSpan;

#[derive(
    Debug,
    Clone,
    syntax_trees_derive::SyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
pub struct TypeAliasDefinition {
    pub name: Identifier,
    pub is_public: bool,
    pub lifetime_parameters: Vec<Identifier>,
    pub type_parameters: HandleSpan<TypeParameter>,
    pub conformance_bounds: Vec<GenericConformanceBound>,
    pub authored_expansion: TypeReferenceHandle, // Original written RHS preserved for diagnostics and alias-origin tracking.
    pub expansion: TypeReferenceHandle, // Prepared/expanded target type reference consumed by typing.
    /// `data Count [copy] = u64;` asserts that the expansion is `copy`. The
    /// alias keeps its expansion's multiplicity either way; typing refuses an
    /// assertion the expansion does not satisfy. `None` asserts nothing.
    pub asserted_multiplicity: Option<language_core::Multiplicity>,
}
