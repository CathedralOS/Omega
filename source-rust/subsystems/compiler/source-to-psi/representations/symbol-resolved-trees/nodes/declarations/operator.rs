use crate::source_resolved::name::DiagnosticName;
use crate::source_resolved::types::TypeReference;
use arena::HandleSpan;
use language_core::operator_spelling::OperatorSpelling;
use symbols::SymbolHandle;

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct OperatorDefinition {
    pub is_public: bool,
    pub is_boundary: bool,
    pub symbol: SymbolHandle,
    pub name: HandleSpan<DiagnosticName>,
    pub lifetime_parameters: Vec<DiagnosticName>,
    pub type_parameters: HandleSpan<crate::source_resolved::data::TypeParameter>,
    pub parameters: HandleSpan<crate::source_resolved::signature::StateParameter>,
    pub return_type: Option<TypeReference>,
    pub contracts: HandleSpan<crate::source_resolved::signature::SignatureContract>,
    pub spelling: Option<OperatorSpelling>,
    pub token_count: usize,
}
