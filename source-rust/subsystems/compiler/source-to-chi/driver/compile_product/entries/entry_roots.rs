// Support record pairing a Build-nominated entry slot with its Stage 02 machine symbol.

use symbol_resolved_trees::side_table::SymbolId;

/// Resolved root entry binding anchored to a Stage 02 [`SymbolId`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SideTableRootBinding {
    pub slot: Box<str>, // Target-qualified `<owner>::<slot_name>` parsed by `ProgramEntrySlotName`.
    pub implementation: Box<str>, // Authored path or machine name retained for diagnostics.
    pub implementation_symbol: SymbolId, // Stage 02 symbol of the bound Product entry machine.
    pub source_span: Option<source_text::SourceSpan>, // Build binding site for error attribution.
}
