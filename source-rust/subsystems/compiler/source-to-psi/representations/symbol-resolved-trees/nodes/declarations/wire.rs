use crate::source_resolved::name::DiagnosticName;
use crate::source_resolved::types::TypeReference;
use arena::HandleSpan;
use symbols::SymbolHandle;

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct WireSchema {
    pub symbol: SymbolHandle,
    pub name: DiagnosticName,
    pub is_public: bool,
    pub encoding: Option<DiagnosticName>,
    pub members: HandleSpan<WireMember>,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub enum WireMember {
    Field(WireField),
    Reserved(WireReserved),
    Version(WireVersion),
}

impl Default for WireMember {
    fn default() -> Self {
        Self::Reserved(WireReserved::default())
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Default, record_storage::Record)]
pub struct WireField {
    pub number: u64,
    pub name: DiagnosticName,
    pub relevance: language_core::BindingRelevance,
    pub type_reference: TypeReference,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct WireReserved {
    pub number: u64,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct WireVersion {
    pub name: DiagnosticName,
    pub members: HandleSpan<WireMember>,
}
