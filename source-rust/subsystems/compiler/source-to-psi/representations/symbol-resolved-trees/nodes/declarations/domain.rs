use crate::source_resolved::name::DiagnosticName;
use crate::source_resolved::types::TypeReference;
use arena::HandleSpan;
use symbols::SymbolHandle;

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct DomainDefinition {
    pub symbol: SymbolHandle,
    pub name: DiagnosticName,
    pub subject_name: DiagnosticName,
    pub subject_symbol: SymbolHandle,
    pub type_parameters: HandleSpan<crate::source_resolved::data::TypeParameter>,
    pub target_type: TypeReference,
    pub index_arguments: HandleSpan<TypeReference>,
    pub is_public: bool,
    pub cleanup_selection: Option<crate::source_resolved::expression::StaticMachineArgument>,
    pub alias: Option<DomainAliasDefinition>,
    pub authored_routes: Vec<Vec<DiagnosticName>>,
    /// The policy named after `access`. Its `symbol` is the named
    /// implementation the path selects, once selection has run.
    pub access_policy: Option<crate::source_resolved::expression::StaticMachineArgument>,
    pub classification: Option<language_core::DomainClassification>,
    pub predicate_presence: language_core::DomainPredicatePresence,
    pub facts: HandleSpan<ProofFact>,
    pub operators: HandleSpan<crate::source_resolved::operator::OperatorDefinition>,
    pub semantic_id: semantic_vocabulary::SemanticDomainId,
    pub semantic_roles: source_declarations::DomainSemanticRoles,
    pub establishment_routes: Vec<source_declarations::DomainEstablishmentRoute>,
    /// Authored core Content projections must be checked against their applied owner and algebra.
    pub content_projections: Vec<SymbolHandle>,
}

impl DomainDefinition {
    /// The arguments written after the family name omit its generic carrier.
    pub fn index_binders<'a>(
        &self,
        binders: &'a [crate::source_resolved::data::TypeParameter],
    ) -> &'a [crate::source_resolved::data::TypeParameter] {
        let generic_carrier = binders.first().is_some_and(|parameter| {
            matches!(
                parameter.kind,
                crate::source_resolved::data::TypeParameterKind::Type
            ) && matches!(&self.target_type, TypeReference::Named { symbol, .. }
                    if symbol.is_valid() && *symbol == parameter.symbol)
        });
        &binders[usize::from(generic_carrier)..]
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct DomainAliasDefinition {
    pub constituents: Vec<DomainAliasConstituent>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, record_storage::Record)]
pub struct DomainAliasConstituent {
    pub domain: HandleSpan<DiagnosticName>,
    pub domain_symbol: SymbolHandle,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub enum ProofFact {
    Expression(crate::source_resolved::expression::ExpressionHandle),
    Membership(ProofMembershipFact),
}

impl Default for ProofFact {
    fn default() -> Self {
        Self::Expression(crate::source_resolved::expression::ExpressionHandle::invalid())
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, record_storage::Record)]
pub struct ProofMembershipFact {
    pub value: crate::source_resolved::expression::ExpressionHandle,
    pub domain: HandleSpan<DiagnosticName>,
    pub domain_symbol: SymbolHandle,
    pub domain_arguments: HandleSpan<TypeReference>,
    pub receiving_application: crate::source_resolved::types::ReceivingApplicationHandle,
    pub authored_domain_selection:
        Option<crate::source_selections::AuthoredDeclarationSelectionOccurrenceId>,
}
