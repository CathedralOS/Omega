use crate::source_resolved::expression::ExpressionHandle;
use crate::source_resolved::name::DiagnosticName;
use crate::source_resolved::signature::StateParameter;
use crate::source_resolved::types::TypeReference;
use arena::HandleSpan;
use symbols::SymbolHandle;

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct MeasureDefinition {
    pub symbol: SymbolHandle,
    pub name: HandleSpan<DiagnosticName>,
    pub parameter: Option<StateParameter>,
    pub return_type: Option<TypeReference>,
    pub lexicographic: bool,
    pub body: HandleSpan<ExpressionHandle>,
}
