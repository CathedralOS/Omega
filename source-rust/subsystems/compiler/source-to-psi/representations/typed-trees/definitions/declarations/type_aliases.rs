use crate::source_state::data::TypeParameter;
use crate::source_state::machine::GenericConformanceBound;
use crate::source_state::name::Identifier;
use crate::source_state::types::TypeReferenceHandle;
use arena::HandleSpan;
use symbols::SymbolHandle;

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct TypeAliasDefinition {
    pub symbol: SymbolHandle,
    pub name: Identifier,
    pub is_public: bool,
    pub lifetime_parameters: Vec<Identifier>,
    pub type_parameters: HandleSpan<TypeParameter>,
    pub conformance_bounds: Vec<GenericConformanceBound>,
    pub expansion: TypeReferenceHandle,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct TypeAliasApplication {
    pub instance: TypeReferenceHandle,
    pub application: TypeReferenceHandle,
    pub declaration: SymbolHandle,
    pub declaration_source: source_text::SourceSpan,
    pub reference: source_text::SourceSpan,
    pub arguments: HandleSpan<TypeReferenceHandle>,
    pub lifetime_arguments: Vec<Identifier>,
    pub supplied_operand_owner: SymbolHandle,
}
