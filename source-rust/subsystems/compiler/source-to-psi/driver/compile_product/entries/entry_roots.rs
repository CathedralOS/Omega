//! The declarations a Product nominates and the entry they become after preparation.
use symbol_resolved_trees::side_table::SymbolId;

/// Resolved root entry binding anchored to a Stage 02 [`SymbolId`] rather than
/// a legacy `TypedTrees` `SymbolHandle`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SideTableRootBinding {
    pub slot: String,
    pub implementation: String,
    pub implementation_symbol: SymbolId,
    pub source_span: Option<source_text::SourceSpan>,
}
