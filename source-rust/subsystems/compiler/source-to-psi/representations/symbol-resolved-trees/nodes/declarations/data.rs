use crate::source_resolved::name::DiagnosticName;
use crate::source_resolved::types::TypeReference;
use arena::HandleSpan;
use std::ops::{Deref, DerefMut};
use symbols::SymbolHandle;

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct DataDefinition {
    pub symbol: SymbolHandle,
    pub name: DiagnosticName,
    pub is_public: bool,
    pub storage: DataDefinitionStorage,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct DataDefinitionStorage {
    pub predicate_subject_symbol: SymbolHandle,
    pub predicate_subject_type: TypeReference,
    pub supply_mode: language_core::DataSupplyMode,
    pub lifetime_parameters: Vec<DiagnosticName>,
    pub type_parameters: HandleSpan<TypeParameter>,
    pub generic_instance: Option<TypeReference>,
    pub conformance_bounds: Vec<crate::source_resolved::machine::GenericConformanceBound>,
    pub properties: DataProperties,
    pub cleanup_selection: Option<Box<crate::source_resolved::expression::StaticMachineArgument>>,
    pub quotient: Option<Box<QuotientDefinition>>,
    pub requires_facts: HandleSpan<crate::source_resolved::domain::ProofFact>,
    pub zero_gated: bool,
    pub retired_identities: Vec<u64>,
    pub members: HandleSpan<DataMember>,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct QuotientDefinition {
    pub carrier: TypeReference,
    pub relation: Vec<DiagnosticName>,
    pub relation_symbol: SymbolHandle,
    pub relation_arguments: HandleSpan<TypeReference>,
    pub equivalence: Option<QuotientEquivalenceSelection>,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct QuotientEquivalenceSelection {
    pub relation: Vec<DiagnosticName>,
    pub relation_symbol: SymbolHandle,
    pub relation_arguments: HandleSpan<TypeReference>,
    pub trait_name: DiagnosticName,
    pub trait_symbol: SymbolHandle,
    pub trait_arguments: HandleSpan<TypeReference>,
    pub conformance_name: DiagnosticName,
    pub conformance_symbol: SymbolHandle,
    pub conformance_arguments: HandleSpan<TypeReference>,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
pub struct DataProperties {
    pub multiplicity: language_core::Multiplicity,
}

deref_to_storage!(DataDefinition => DataDefinitionStorage);

impl DataDefinition {
    pub fn shape_kind_from_members(members: &[DataMember]) -> DataShapeKind {
        let mut has_fields = false;
        let mut has_variants = false;

        for member in members {
            match member {
                DataMember::Field(_) => has_fields = true,
                DataMember::Variant(_) => has_variants = true,
            }
        }

        match (has_fields, has_variants) {
            (false, false) => DataShapeKind::Empty,
            (true, false) => DataShapeKind::Record,
            (false, true) => DataShapeKind::Enum,
            (true, true) => DataShapeKind::Mixed,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DataShapeKind {
    Empty,
    Enum,
    Mixed,
    Record,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub enum DataMember {
    Field(DataField),
    Variant(DataVariant),
}

impl Default for DataMember {
    fn default() -> Self {
        Self::Variant(DataVariant::default())
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct Binder<K> {
    pub symbol: SymbolHandle,
    pub name: DiagnosticName,
    pub kind: K,
    pub bounds: DataProperties,
}

pub type TypeParameter = Binder<TypeParameterKind>;

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub enum TypeParameterKind {
    #[default]
    Type,
    /// A declaration-scoped witness chosen by each constructed value.
    SomeType,
    Implementation,
    Const {
        type_reference: TypeReference,
    },
    Value {
        type_reference: TypeReference,
    },
    Proof {
        contract: crate::source_resolved::signature::StateSignature,
    },
    Machine {
        contract: MachineParameterContract,
    },
    Proposition {
        contract: PropositionParameterSignature,
    },
}

impl TypeParameterKind {
    /// Both argument kinds own a signature's names and nested types.
    /// The kind still decides whether a use supplies proof or code.
    pub fn contract_signature(&self) -> Option<&crate::source_resolved::signature::StateSignature> {
        match self {
            Self::Proof { contract } => Some(contract),
            Self::Machine { contract } => contract.structural(),
            _ => None,
        }
    }

    pub fn contract_signature_mut(
        &mut self,
    ) -> Option<&mut crate::source_resolved::signature::StateSignature> {
        match self {
            Self::Proof { contract } => Some(contract),
            Self::Machine { contract } => contract.structural_mut(),
            _ => None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub enum MachineParameterContract {
    /// Pending declaration inference; never admitted to typed publication.
    Inferred,
    RequirementIdentity,
    Structural(crate::source_resolved::signature::StateSignature),
    AuthoredNominal {
        requirement: Vec<DiagnosticName>,
        trait_arguments: HandleSpan<crate::source_resolved::types::TypeReference>,
    },
    Nominal {
        trait_definition: SymbolHandle,
        requirement: SymbolHandle,
        authored_path: Vec<DiagnosticName>,
        trait_arguments: HandleSpan<crate::source_resolved::types::TypeReference>,
    },
}

impl Default for MachineParameterContract {
    fn default() -> Self {
        Self::Structural(crate::source_resolved::signature::StateSignature::default())
    }
}

impl MachineParameterContract {
    pub fn structural(&self) -> Option<&crate::source_resolved::signature::StateSignature> {
        match self {
            Self::Structural(signature) => Some(signature),
            Self::Inferred
            | Self::RequirementIdentity
            | Self::AuthoredNominal { .. }
            | Self::Nominal { .. } => None,
        }
    }

    pub fn structural_mut(
        &mut self,
    ) -> Option<&mut crate::source_resolved::signature::StateSignature> {
        match self {
            Self::Structural(signature) => Some(signature),
            Self::Inferred
            | Self::RequirementIdentity
            | Self::AuthoredNominal { .. }
            | Self::Nominal { .. } => None,
        }
    }
}

#[derive(Debug, Clone, Copy)]
pub enum MachineParameterContractView<'program> {
    Structural(&'program crate::source_resolved::signature::StateSignature),
    Nominal {
        trait_definition: &'program crate::source_resolved::trait_definition::TraitDefinition,
        requirement: &'program crate::source_resolved::signature::StateSignature,
    },
}

impl<'program> MachineParameterContractView<'program> {
    pub fn signature(self) -> &'program crate::source_resolved::signature::StateSignature {
        match self {
            Self::Structural(signature)
            | Self::Nominal {
                requirement: signature,
                ..
            } => signature,
        }
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct PropositionParameterSignature {
    pub name: DiagnosticName,
    pub parameters: HandleSpan<crate::source_resolved::signature::StateParameter>,
    /// The family's result sort, which typing requires to be `|proof|::Type`.
    pub result: crate::source_resolved::types::TypeReference,
}

#[derive(Debug, Clone, PartialEq, Eq, Default, record_storage::Record)]
pub struct DataField {
    pub identity: Option<u64>,
    pub symbol: SymbolHandle,
    pub name: DiagnosticName,
    pub relevance: language_core::BindingRelevance,
    pub type_reference: TypeReference,
    pub mathematical_type: Option<crate::source_resolved::mathematical::MathematicalTypeHandle>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct DataVariant {
    pub identity: Option<u64>,
    pub symbol: SymbolHandle,
    pub name: DiagnosticName,
    pub payload: HandleSpan<DataField>,
    pub requires_facts: HandleSpan<crate::source_resolved::domain::ProofFact>,
    pub retired_payload_identities: Vec<u64>,
}
