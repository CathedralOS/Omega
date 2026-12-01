use symbols::SymbolHandle;

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct ConstDeclaration {
    pub symbol: SymbolHandle,
    pub is_public: bool,
    pub declared_type: crate::source_state::types::TypeReferenceHandle,
    pub initializer_source_span: source_text::SourceSpan,
    pub pending_target_observation: bool,
    pub evaluated_value: Option<numeric_literals::EvaluatedConstant>,
    pub authored_initializer: crate::source_state::expression::ExpressionHandle,
    pub materialized_initializer: crate::source_state::expression::ExpressionHandle,
    pub evaluation_entry: arena::Handle<crate::source_state::machine::Machine>,
    pub evaluation_expression: crate::source_state::expression::ExpressionHandle,
    pub evaluated_record_conformance: SymbolHandle,
}
