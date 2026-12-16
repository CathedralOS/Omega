pub(crate) mod applications;
pub(crate) mod indexing;
pub(crate) mod named_calls;
pub(crate) mod operand_signatures;
pub(crate) mod primitive_float;
pub(crate) mod primitive_integer;
pub(crate) mod satisfied_operators;
pub(crate) mod spellings;
pub(crate) mod trait_operators;
pub(crate) mod type_matching;
pub use type_matching::closed_const_identity_from_type_reference as closed_const_identity_for_type_reference;

pub use applications::{ClosedOperatorApplicationArgument, operator_call_arguments};
pub use indexing::{
    builtin_index_read_is_spelled, resolve_indexed_spelling_for_operands,
    unconstrained_type_reference,
};
pub use named_calls::{
    named_call_family_members, named_call_family_path, named_expression_call_candidates,
    named_expression_call_family_path, named_statement_call_candidates,
    named_statement_call_family_path, named_transition_family_path, resolve_named_expression_call,
    selected_named_expression_call_has_no_runtime_receiver,
};
pub use operand_signatures::operator_operand_signature;
pub use primitive_float::{is_sealed_toolchain_float_operator, primitive_float_binary_semantics};
pub use primitive_integer::{builtin_integer_result_carrier, integer_peer_operand_carrier};
pub use satisfied_operators::boundary_operator_requirement_identity;
#[cfg(test)]
pub use spellings::resolve_spelling;
pub use spellings::{
    OperandType, OperatorOperandBindings, VisibleOperatorIndex, binary_operator_spelling,
    comparison_operator_spelling, core_integer_operand, core_integer_result,
    declared_domain_constraints, has_builtin_spelled_expression_meaning,
    has_scoped_operator_meaning, operator_operand_is_qualified, resolve_spelling_for_operand_types,
    resolve_spelling_for_operands, scalar_operand_read_type,
};
pub use trait_operators::{
    BoundTraitOperatorMeaning, SelectedTraitOperatorMeaning, bound_trait_operator_meanings,
    boundary_trait_operator_requirements, selected_trait_operator_meaning_exists,
    selected_trait_operator_meanings, trait_operator_matches_application,
    trait_operator_operand_bindings, trait_scope_operator_meaning_exists,
};

use application_identity::const_value::CanonicalConstIdentity;
use arena::HandleSpan;
use language_core::operator_spelling::OperatorSpelling;
use symbols::SymbolHandle;

use crate::source_state::TypedTrees;
use crate::source_state::domain::DomainDefinition;
use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OperatorConstBinding {
    pub symbol: SymbolHandle,
    pub value: CanonicalConstIdentity,
    /// A supplied argument can also occur inside an operand qualification.
    /// Fixed-array bounds supply their value without a type-reference row.
    argument: Option<TypeReferenceHandle>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct OperatorDefinition {
    pub is_public: bool,
    pub is_boundary: bool,
    pub symbol: SymbolHandle,
    pub name: HandleSpan<crate::source_state::name::Identifier>,
    pub lifetime_parameters: Vec<crate::source_state::name::Identifier>,
    pub type_parameters: HandleSpan<crate::source_state::data::TypeParameter>,
    pub parameters: HandleSpan<crate::source_state::signature::StateParameter>,
    pub return_type: crate::source_state::types::TypeReferenceHandle,
    pub contracts: HandleSpan<crate::source_state::signature::SignatureContract>,
    pub spelling: Option<OperatorSpelling>,
    pub token_count: usize,
    pub home_domain: SymbolHandle,
}

#[derive(Debug, Clone, Copy)]
pub struct SpelledOperator<'program> {
    pub operator: &'program OperatorDefinition,
    pub domain: Option<&'program DomainDefinition>,
}

pub fn declaration_by_symbol(
    program: &TypedTrees,
    symbol: SymbolHandle,
) -> Option<&OperatorDefinition> {
    if !symbol.is_valid() {
        return None;
    }
    if let Some(operator) = program.operator_definition_by_symbol(symbol) {
        return Some(operator);
    }
    let candidates = program.tables.operators.handles_for_symbol(symbol);
    if candidates.is_empty() {
        return None;
    }
    let domain_roster = program.roots.domain_definitions;
    let live_domains = program
        .tables
        .domain_definitions
        .span_or_empty(domain_roster)
        .len() as u32;
    if live_domains > 0 {
        let mut best: Option<(u32, u32, arena::Handle<OperatorDefinition>)> = None;
        for &operator in candidates {
            for &domain_handle in program
                .tables
                .domain_definitions
                .domains_owning_operator(operator)
            {
                let Some(domain_offset) = crate::source_state::spelled_declarations::roster_offset(
                    domain_roster,
                    live_domains,
                    domain_handle,
                ) else {
                    continue;
                };
                let domain = program.tables.domain_definitions.get(domain_handle);
                let live_ops = program
                    .tables
                    .operators
                    .span_or_empty(domain.operators)
                    .len() as u32;
                if let Some(op_offset) = crate::source_state::spelled_declarations::roster_offset(
                    domain.operators,
                    live_ops,
                    operator,
                ) && best.is_none_or(|(best_domain, best_op, _)| {
                    (domain_offset, op_offset) < (best_domain, best_op)
                }) {
                    best = Some((domain_offset, op_offset, operator));
                }
            }
        }
        if let Some((_, _, operator)) = best {
            return Some(program.tables.operators.get(operator));
        }
    }
    program.machine_token_binding_by_symbol(symbol)
}
