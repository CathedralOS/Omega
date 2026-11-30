use crate::source_state::types::TypeReferenceHandle;
use arena::HandleSpan;
use symbols::SymbolHandle;

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct MeasureDefinition {
    pub symbol: SymbolHandle,
    pub name: HandleSpan<crate::source_state::name::Identifier>,
    pub parameter: Option<crate::source_state::signature::StateParameter>,
    pub return_type: TypeReferenceHandle,
    pub lexicographic: bool,
    pub body: HandleSpan<crate::source_state::expression::ExpressionHandle>,
}
