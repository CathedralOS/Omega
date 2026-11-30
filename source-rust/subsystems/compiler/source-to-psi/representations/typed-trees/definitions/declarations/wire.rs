use crate::source_state::name::Identifier;
use crate::source_state::types;
use arena::HandleSpan;
use symbols::SymbolHandle;
use types::TypeReferenceHandle;

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct WireSchema {
    pub symbol: SymbolHandle,
    pub name: Identifier,
    pub is_public: bool,
    pub encoding: Option<Identifier>,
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

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct WireField {
    pub number: u64,
    pub name: Identifier,
    pub relevance: language_core::BindingRelevance,
    pub type_reference: TypeReferenceHandle,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct WireReserved {
    pub number: u64,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct WireVersion {
    pub name: Identifier,
    pub members: HandleSpan<WireMember>,
}
