pub use crate::alias_bodies::AliasBody;
use crate::source_resolved::data::TypeParameter;
use crate::source_resolved::machine::GenericConformanceBound;
use crate::source_resolved::name::DiagnosticName;
use crate::source_resolved::types::TypeReference;
use arena::HandleSpan;
use symbols::SymbolHandle;

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct TypeAliasDefinition {
    pub symbol: SymbolHandle,
    pub name: DiagnosticName,
    pub is_public: bool,
    pub lifetime_parameters: Vec<DiagnosticName>,
    pub type_parameters: HandleSpan<TypeParameter>,
    pub conformance_bounds: Vec<GenericConformanceBound>,
    pub expansion: TypeReference,
    pub body: AliasBody,
    /// The multiplicity `data Alias [copy] = T;` asserts; see the
    /// syntax tree's field of the same name.
    pub asserted_multiplicity: Option<language_core::Multiplicity>,
}
