// Syntax nodes for `domain` and domain-alias declarations, including access
// policies and predicate presence.

use crate::item::*;

#[derive(
    Debug,
    Clone,
    syntax_trees_derive::SyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
pub struct DomainDefinition {
    pub name: Identifier,
    /// Authored member retained before the parser includes a carrier or parent.
    pub qualified_member: Option<Box<Identifier>>,
    pub type_parameters: HandleSpan<TypeParameter>,
    pub target_type: crate::types::TypeReferenceHandle,
    pub index_arguments: HandleSpan<crate::types::TypeReferenceHandle>,
    pub is_public: bool,
    pub alias: Option<Box<DomainAliasDefinition>>, // `Some` for a union/alias domain combining constituent domains; `None` for a direct domain.
    pub cleanup_selection: Option<Box<crate::expression::StaticMachineArgument>>,
    /// The policy named after `access`: its plan states who may
    /// introduce the domain and who may read or write what it governs.
    pub access_policy: Option<Box<crate::expression::StaticMachineArgument>>,
    pub classification: Option<language_core::DomainClassification>,
    pub predicate_presence: language_core::DomainPredicatePresence,
    pub facts: HandleSpan<ProofFact>,
}

#[derive(
    Debug,
    Clone,
    Default,
    PartialEq,
    Eq,
    syntax_trees_derive::PlainSyntaxEquivalent,
    syntax_trees_derive::SyntaxRelocate,
    record_storage::Record,
)]
pub struct DomainAliasDefinition {
    pub constituents: Vec<HandleSpan<Identifier>>,
}

impl Default for DomainDefinition {
    fn default() -> Self {
        Self {
            name: Identifier::generated(""),
            qualified_member: None,
            type_parameters: HandleSpan::empty(),
            target_type: crate::types::TypeReferenceHandle::invalid(),
            index_arguments: HandleSpan::empty(),
            is_public: false,
            alias: None,
            cleanup_selection: None,
            access_policy: None,
            classification: None,
            predicate_presence: language_core::DomainPredicatePresence::Absent,
            facts: HandleSpan::empty(),
        }
    }
}
