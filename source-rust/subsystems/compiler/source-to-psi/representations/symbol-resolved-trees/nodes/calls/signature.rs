use crate::source_resolved::name::DiagnosticName;
use crate::source_resolved::types::TypeReference;
use arena::HandleSpan;
use std::ops::{Deref, DerefMut};
use symbols::SymbolHandle;

/// A callable parameter stays in the owner's scope. A service entry
/// retains its complete application from name resolution onward.
#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub enum InvocationReference {
    Name(crate::source_resolved::trait_definition::TraitRequirement),
    Service {
        name: DiagnosticName,
        service: semantic_vocabulary::ServiceReachId,
    },
}

impl Default for InvocationReference {
    fn default() -> Self {
        Self::Name(Default::default())
    }
}

impl InvocationReference {
    pub fn name(&self) -> &DiagnosticName {
        match self {
            Self::Name(written) => &written.name,
            Self::Service { name, .. } => name,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub struct AuthoredServiceReachTarget {
    pub service: semantic_vocabulary::ServiceReachId,
    pub source_span: source_text::SourceSpan,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct AuthoredServiceReachRow {
    pub owner: SymbolHandle,
    pub keyword_source_spans: Vec<source_text::SourceSpan>,
    pub targets: Vec<AuthoredServiceReachTarget>,
    pub installation_bound: bool,
}

impl source_symbol_table::owner_rows::OwnedRow for AuthoredServiceReachRow {
    fn row_owner(&self) -> SymbolHandle {
        self.owner
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct StateSignature {
    pub symbol: SymbolHandle,
    pub name: DiagnosticName,
    pub storage: StateSignatureStorage,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct StateSignatureStorage {
    pub spelling: Option<language_core::OperatorSpelling>,
    pub lifetime_parameters: Vec<DiagnosticName>,
    pub type_parameters: HandleSpan<crate::source_resolved::data::TypeParameter>,
    pub conformance_bounds: Vec<crate::source_resolved::machine::GenericConformanceBound>,
    pub is_default: bool,
    pub parameters: HandleSpan<StateParameter>,
    pub native_callback_parameters: Vec<NativeCallbackParameter>,
    pub return_type: Option<TypeReference>,
    pub invokes: HandleSpan<crate::source_resolved::signature::InvocationReference>,
    pub service_reach_row: semantic_vocabulary::ServiceReachRowId,
    pub service_reach_is_installation_bound: bool,
    pub suspends_keyword_source_spans: Vec<source_text::SourceSpan>,
    pub blocks_keyword_source_spans: Vec<source_text::SourceSpan>,
    pub suspends: bool,
    pub blocks: bool,
    pub suspend_modality: language_core::OperationalModality,
    pub block_modality: language_core::OperationalModality,
    pub admitted_same_stack_bytes: u64,
    pub contracts: HandleSpan<SignatureContract>,
    pub terminates_guarantee: bool,
    /// The signature wrote `crashes none`, which publishes no contract
    /// row; an omitted clause on a requirement defers instead.
    pub declares_no_crash_route: bool,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct NativeCallbackParameter {
    pub name: DiagnosticName,
    pub binder: DiagnosticName,
    pub native_ordinal: u32,
}

deref_to_storage!(StateSignature => StateSignatureStorage);

#[derive(Debug, Clone, PartialEq, Eq, Default, record_storage::Record)]
pub struct StateParameter {
    pub symbol: SymbolHandle,
    pub name: DiagnosticName,
    pub type_reference: TypeReference,
    pub is_const: bool,
    pub is_mutable: bool,
    pub relevance: language_core::BindingRelevance,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct SignatureContract {
    pub kind: SignatureContractKind,
    pub keyword_source_span: Option<source_text::SourceSpan>,
    pub binding: Option<DiagnosticName>,
    pub facts: arena::HandleSpan<crate::source_resolved::domain::ProofFact>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub enum SignatureContractKind {
    #[default]
    Requires,
    Ensures,
    EnsuresForResultCase {
        result_data: SymbolHandle,
        result_case: SymbolHandle,
    },
    Crashes {
        cause: CrashCause,
        modality: language_core::OperationalModality,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum CrashCause {
    Trap,
    Abort,
}
