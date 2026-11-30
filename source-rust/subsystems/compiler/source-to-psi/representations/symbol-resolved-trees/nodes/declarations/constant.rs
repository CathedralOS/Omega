use symbols::SymbolHandle;

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct ConstDeclaration {
    pub symbol: SymbolHandle,
    pub is_public: bool,
    pub declared_type: Option<crate::source_resolved::types::TypeReference>,
    pub initializer: crate::source_resolved::expression::ExpressionHandle,
    pub authored_initializer: crate::source_resolved::expression::ExpressionHandle,
    pub initializer_source_span: source_text::SourceSpan,
    pub pending_target_observation: bool,
    pub evaluated_value: Option<numeric_literals::EvaluatedConstant>,
}
