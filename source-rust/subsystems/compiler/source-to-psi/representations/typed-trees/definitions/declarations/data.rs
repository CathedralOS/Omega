use crate::source_state::name::Identifier;
use crate::source_state::types::TypeReferenceHandle;
use arena::HandleSpan;
use symbols::SymbolHandle;

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct DataDefinition {
    pub symbol: SymbolHandle,
    pub name: Identifier,
    pub is_public: bool,
    pub predicate_subject_symbol: SymbolHandle,
    pub predicate_subject_type: TypeReferenceHandle,
    pub supply_mode: language_core::DataSupplyMode,
    pub lifetime_parameters: Vec<Identifier>,
    pub type_parameters: HandleSpan<TypeParameter>,
    /// Lexical type variables instantiated by each record value, outside the public argument list.
    pub package_parameters: HandleSpan<TypeParameter>,
    pub generic_instance: Option<TypeReferenceHandle>,
    pub conformance_bounds: Vec<crate::source_state::machine::GenericConformanceBound>,
    pub properties: DataProperties,
    pub cleanup_selection: Option<crate::source_state::domain::CleanupSelection>,
    pub quotient: Option<Box<QuotientDefinition>>,
    pub requires_facts: HandleSpan<crate::source_state::domain::ProofFact>,
    pub zero_gated: bool,
    pub retired_identities: Vec<u64>,
    pub members: HandleSpan<DataMember>,
}

impl Default for DataDefinition {
    fn default() -> Self {
        Self {
            symbol: SymbolHandle::invalid(),
            name: Identifier::default(),
            is_public: false,
            predicate_subject_symbol: SymbolHandle::invalid(),
            predicate_subject_type: TypeReferenceHandle::invalid(),
            supply_mode: language_core::DataSupplyMode::CheckedShape,
            lifetime_parameters: Vec::new(),
            type_parameters: HandleSpan::empty(),
            package_parameters: HandleSpan::empty(),
            conformance_bounds: Vec::new(),
            generic_instance: None,
            properties: DataProperties::default(),
            cleanup_selection: None,
            quotient: None,
            requires_facts: HandleSpan::empty(),
            zero_gated: false,
            retired_identities: Vec::new(),
            members: HandleSpan::empty(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct QuotientDefinition {
    pub carrier: TypeReferenceHandle,
    pub relation: Vec<Identifier>,
    pub relation_symbol: SymbolHandle,
    /// The relation's generic arguments (`same_length<T>`); empty once
    /// typed preparation selects the proposition a closed application
    /// names.
    pub relation_arguments: HandleSpan<TypeReferenceHandle>,
    pub equivalence: Option<QuotientEquivalenceSelection>,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct QuotientEquivalenceSelection {
    pub relation: Vec<Identifier>,
    pub relation_symbol: SymbolHandle,
    pub relation_arguments: HandleSpan<TypeReferenceHandle>,
    pub trait_name: Identifier,
    pub trait_symbol: SymbolHandle,
    pub trait_arguments: HandleSpan<TypeReferenceHandle>,
    pub conformance_name: Identifier,
    pub conformance_symbol: SymbolHandle,
    /// The conformance's generic arguments (`SameLength<T>`); empty once
    /// typed preparation selects the closed conformance an application
    /// names.
    pub conformance_arguments: HandleSpan<TypeReferenceHandle>,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
pub struct DataProperties {
    pub multiplicity: language_core::Multiplicity,
}

impl DataDefinition {
    pub fn shape_kind_from_members<'a>(
        members: impl IntoIterator<Item = &'a DataMember>,
    ) -> DataShapeKind {
        let mut has_fields = false;
        let mut has_variants = false;

        for member in members {
            match member {
                DataMember::Field(_) => has_fields = true,
                DataMember::Variant(_) => has_variants = true,
            }
            if has_fields && has_variants {
                return DataShapeKind::Mixed;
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

impl DataMember {
    pub fn as_field(&self) -> Option<&DataField> {
        let DataMember::Field(field) = self else {
            return None;
        };
        Some(field)
    }

    pub fn as_variant(&self) -> Option<&DataVariant> {
        let DataMember::Variant(variant) = self else {
            return None;
        };
        Some(variant)
    }
}

impl Default for DataMember {
    fn default() -> Self {
        Self::Variant(DataVariant::default())
    }
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct TypeParameter {
    pub symbol: SymbolHandle,
    pub name: Identifier,
    pub kind: TypeParameterKind,
    pub bounds: DataProperties,
}

pub fn type_parameter_demands_stronger_properties(
    requirement: &TypeParameter,
    provider: &TypeParameter,
) -> bool {
    provider.bounds.multiplicity != language_core::Multiplicity::Affine
        && requirement.bounds.multiplicity != provider.bounds.multiplicity
}

impl Default for TypeParameter {
    fn default() -> Self {
        Self {
            symbol: SymbolHandle::invalid(),
            name: Identifier::default(),
            kind: TypeParameterKind::Type,
            bounds: DataProperties::default(),
        }
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub enum TypeParameterKind {
    #[default]
    Type,
    Implementation,
    Const {
        type_reference: TypeReferenceHandle,
    },
    Value {
        type_reference: TypeReferenceHandle,
    },
    Proof {
        contract: Box<crate::source_state::signature::StateSignature>,
    },
    Machine {
        contract: MachineParameterContract,
    },
    Proposition {
        contract: PropositionParameterSignature,
    },
}

impl TypeParameterKind {
    pub fn is_const_or_value(&self) -> bool {
        matches!(self, Self::Const { .. } | Self::Value { .. })
    }
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub enum MachineParameterContract {
    RequirementIdentity,
    Structural(Box<crate::source_state::signature::StateSignature>),
    Nominal {
        receiving_trait: SymbolHandle,
        receiving_arguments: Vec<crate::source_state::types::TypeReferenceHandle>,
        trait_definition: SymbolHandle,
        requirement: SymbolHandle,
        trait_arguments: Vec<crate::source_state::types::TypeReferenceHandle>,
        instantiated: Option<Box<crate::source_state::signature::StateSignature>>,
    },
}

impl Default for MachineParameterContract {
    fn default() -> Self {
        Self::Structural(Box::default())
    }
}

impl MachineParameterContract {
    pub fn structural(&self) -> Option<&crate::source_state::signature::StateSignature> {
        match self {
            Self::Structural(signature) => Some(signature),
            Self::RequirementIdentity | Self::Nominal { .. } => None,
        }
    }

    pub fn structural_mut(
        &mut self,
    ) -> Option<&mut crate::source_state::signature::StateSignature> {
        match self {
            Self::Structural(signature) => Some(signature),
            Self::RequirementIdentity | Self::Nominal { .. } => None,
        }
    }
}

#[derive(Debug, Clone, Copy)]
pub enum MachineParameterContractView<'program> {
    Structural(&'program crate::source_state::signature::StateSignature),
    Nominal {
        trait_definition: &'program crate::source_state::trait_definition::TraitDefinition,
        requirement: &'program crate::source_state::signature::StateSignature,
    },
}

impl<'program> MachineParameterContractView<'program> {
    pub fn signature(self) -> &'program crate::source_state::signature::StateSignature {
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
    pub name: Identifier,
    pub parameters: HandleSpan<crate::source_state::signature::StateParameter>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct DataField {
    pub identity: Option<u64>,
    pub symbol: SymbolHandle,
    pub name: Identifier,
    pub relevance: language_core::BindingRelevance,
    pub type_reference: TypeReferenceHandle,
    pub mathematical_type: Option<crate::source_state::mathematical::MathematicalTypeHandle>,
}

fn member_path_identity(identity: Option<u64>, name: &Identifier) -> String {
    identity
        .map(|identity| format!("#{identity}"))
        .unwrap_or_else(|| name.as_str().to_owned())
}

#[derive(Debug, Clone, Default, Eq, record_storage::Record)]
pub struct DataMemberIdentity {
    pub ordinal: Option<u64>,
    pub name: Identifier,
}

impl DataMemberIdentity {
    pub fn of_member(ordinal: Option<u64>, name: Identifier) -> Self {
        Self { ordinal, name }
    }

    pub fn of_spelling(spelling: &str) -> Self {
        if let Some(ordinal) = spelling
            .strip_prefix('#')
            .and_then(|digits| digits.parse::<u64>().ok())
        {
            return Self {
                ordinal: Some(ordinal),
                name: Identifier::default(),
            };
        }
        Self {
            ordinal: None,
            name: Identifier::generated(spelling),
        }
    }

    pub fn is_valid(&self) -> bool {
        self.ordinal.is_some() || !self.name.as_str().is_empty()
    }

    pub fn spelling(&self) -> String {
        member_path_identity(self.ordinal, &self.name)
    }
}

impl PartialEq for DataMemberIdentity {
    fn eq(&self, other: &Self) -> bool {
        match (self.ordinal, other.ordinal) {
            (Some(own), Some(theirs)) => own == theirs,
            (None, None) => self.name == other.name,
            _ => false,
        }
    }
}

impl Ord for DataMemberIdentity {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.spelling().cmp(&other.spelling())
    }
}

impl PartialOrd for DataMemberIdentity {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl std::hash::Hash for DataMemberIdentity {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.spelling().hash(state);
    }
}

impl DataField {
    pub fn path_identity(&self) -> String {
        member_path_identity(self.identity, &self.name)
    }

    pub fn member_identity(&self) -> DataMemberIdentity {
        DataMemberIdentity::of_member(self.identity, self.name.clone())
    }
}

impl DataVariant {
    pub fn path_identity(&self) -> String {
        member_path_identity(self.identity, &self.name)
    }

    pub fn member_identity(&self) -> DataMemberIdentity {
        DataMemberIdentity::of_member(self.identity, self.name.clone())
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct DataVariant {
    pub identity: Option<u64>,
    pub symbol: SymbolHandle,
    pub name: Identifier,
    pub payload: HandleSpan<DataField>,
    pub requires_facts: HandleSpan<crate::source_state::domain::ProofFact>,
    pub retired_payload_identities: Vec<u64>,
}
