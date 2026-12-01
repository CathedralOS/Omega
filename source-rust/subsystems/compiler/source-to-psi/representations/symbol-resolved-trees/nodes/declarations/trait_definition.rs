use crate::source_resolved::name::DiagnosticName;
use crate::source_resolved::signature::StateSignature;
use arena::HandleSpan;
use std::ops::{Deref, DerefMut};
use symbols::SymbolHandle;

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct TraitDefinition {
    pub symbol: SymbolHandle,
    pub is_boundary: bool,
    pub is_public: bool,
    pub name: DiagnosticName,
    pub storage: TraitStorage,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct TraitStorage {
    pub lifetime_parameters: Vec<DiagnosticName>,
    pub type_parameters: HandleSpan<crate::source_resolved::data::TypeParameter>,
    pub conformance_bounds: Vec<crate::source_resolved::machine::GenericConformanceBound>,
    pub requires: HandleSpan<TraitRequirement>,
    pub machines: HandleSpan<StateSignature>,
    pub fields: HandleSpan<crate::source_resolved::data::DataField>,
    pub predicate_subject_symbol: SymbolHandle,
    pub requires_facts: HandleSpan<crate::source_resolved::domain::ProofFact>,
    pub refines: Option<TraitRequirement>,
    pub refinement_clauses: Vec<TraitRefinementClause>,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct TraitRefinementClause {
    pub requirement: Option<DiagnosticName>,
    pub signature: StateSignature,
    pub service_reach_keyword_source_spans: Vec<source_text::SourceSpan>,
    pub service_reaches: Vec<TraitRequirement>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct Conformance {
    pub symbol: SymbolHandle,
    pub is_public: bool,
    pub lifetime_parameters: Vec<DiagnosticName>,
    pub type_parameters: HandleSpan<crate::source_resolved::data::TypeParameter>,
    pub trait_name: DiagnosticName,
    pub trait_symbol: SymbolHandle,
    pub trait_lifetime_arguments: Vec<DiagnosticName>,
    pub arguments: HandleSpan<crate::source_resolved::types::TypeReference>,
    pub alias: Option<DiagnosticName>,
    pub rows: Vec<ConformanceRow>,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct ConformanceRow {
    pub declaring_trait: SymbolHandle,
    pub declaring_trait_name: DiagnosticName,
    pub requirement: SymbolHandle,
    pub requirement_name: DiagnosticName,
    pub provisional_requirement_ordinal: Option<usize>,
    pub realization_machine: SymbolHandle,
    pub realization_state: SymbolHandle,
    pub realization_name: DiagnosticName,
    pub authored_realization_source_span: Option<source_text::SourceSpan>,
    pub provisional_realization_ordinal: Option<usize>,
    pub source: ConformanceRowSource,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum ConformanceRowSource {
    Inline,
    Reference,
    TraitDefault,
    Synthesized,
}

impl ConformanceRowSource {
    pub fn owns_realization(self) -> bool {
        matches!(self, Self::Inline | Self::TraitDefault | Self::Synthesized)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Default, record_storage::Record)]
pub struct TraitRequirement {
    pub symbol: SymbolHandle,
    pub name: DiagnosticName,
    pub lifetime_arguments: Vec<DiagnosticName>,
    pub arguments: HandleSpan<crate::source_resolved::types::TypeReference>,
}

deref_to_storage!(TraitDefinition => TraitStorage);
