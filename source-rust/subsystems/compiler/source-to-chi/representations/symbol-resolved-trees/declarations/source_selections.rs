//! Top-level Build root-binding and wire-compatibility demand selection records.

use source_text::SourceSpan;
use symbols::SymbolHandle;

/// The realized machine selected for an authored program root.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RootBinding {
    pub slot: Box<str>,
    pub implementation: Box<str>,
    pub implementation_symbol: SymbolHandle,
    pub source_span: Option<SourceSpan>,
}

/// Compatibility checks requested for one Build-selected wire schema edge.
#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct WireCompatibilityDemand {
    pub edge: Box<str>,
    pub lineage: Box<str>,
    pub local_schema: Box<str>,
    pub peer_schema: Box<str>,
    pub require_readable: bool,
    pub require_writable: bool,
    pub require_unknown_preservation: bool,
    pub require_canonical: bool,
    pub require_complete_migration: bool,
}
