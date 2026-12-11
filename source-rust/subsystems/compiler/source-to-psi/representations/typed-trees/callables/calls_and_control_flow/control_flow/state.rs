use crate::source_state::name::Identifier;
use crate::source_state::signature::SignatureContract;
use crate::source_state::signature::StateParameter;
use crate::source_state::statement::StatementNode;
use arena::HandleSpan;
use symbols::SymbolHandle;

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct State {
    pub symbol: SymbolHandle,
    pub name: Identifier,
    pub parameters: HandleSpan<StateParameter>,
    pub return_type: crate::source_state::types::TypeReferenceHandle,
    pub contracts: HandleSpan<SignatureContract>,
    pub statement_nodes: HandleSpan<StatementNode>,
}

impl State {
    /// The sole value returned by an expression body, including the
    /// unconditional value transition that resolution can write for it.
    pub fn returned_expression(
        &self,
        program: &crate::source_state::TypedTrees,
    ) -> Option<crate::source_state::expression::ExpressionHandle> {
        use crate::source_state::statement::{
            TransitionExit, TransitionGuardNode, TransitionTargetNode,
        };
        let table = &program.statement_table;
        match table.statements(self.statement_nodes) {
            [StatementNode::Expression(value)] => Some(*value),
            [StatementNode::Transition(transition)]
                if transition.patterns.is_empty()
                    && transition.guard == TransitionGuardNode::Always
                    && transition.exit == TransitionExit::Ordinary
                    && !transition.continuation.is_valid()
                    && transition.proof_selectors.is_empty()
                    && transition.target.is_valid() =>
            {
                match table.transition_target(transition.target) {
                    TransitionTargetNode::Value(value) => Some(*value),
                    _ => None,
                }
            }
            _ => None,
        }
    }
}

pub fn state_by_symbol<'arena>(
    states: arena::RootRows<'arena, State>,
    symbol: SymbolHandle,
) -> Option<&'arena State> {
    states.iter().find(|state| state.symbol == symbol)
}

impl crate::source_state::TypedTrees {
    pub fn parameter_domain_membership_contract(
        &mut self,
        parameter_symbol: symbols::SymbolHandle,
        parameter_name: crate::source_state::name::Identifier,
        domain_symbol: symbols::SymbolHandle,
        domain_full_name: &str,
        domain_arguments: Vec<crate::source_state::types::TypeReferenceHandle>,
    ) -> crate::source_state::signature::SignatureContract {
        let domain_arguments = if domain_arguments.is_empty() {
            arena::HandleSpan::empty()
        } else {
            self.type_reference_table
                .insert_type_reference_handles(domain_arguments)
        };
        let mut members = arena::HandleSpan::empty();
        self.expression_table
            .push_name_path_member(&mut members, parameter_name);
        let mut member_symbols = arena::HandleSpan::empty();
        self.expression_table
            .push_name_path_member_symbol(&mut member_symbols, parameter_symbol);
        let value =
            self.expression_table
                .insert(crate::source_state::expression::ExpressionNode::Name(
                    crate::source_state::expression::TableNamePath::new(
                        members,
                        member_symbols,
                        parameter_symbol,
                        parameter_symbol,
                    ),
                ));

        let domain = self.domain_path_members.insert_many(
            domain_full_name
                .split("::")
                .map(crate::source_state::name::Identifier::generated),
        );

        let facts =
            self.proof_facts
                .insert_many([crate::source_state::domain::ProofFact::Membership(
                    crate::source_state::domain::ProofMembershipFact {
                        value,
                        domain,
                        domain_symbol,
                        domain_arguments,
                        // Stage 03 selects the application when the carrier and all
                        // index types have their final qualifications.
                        semantic_domain: Default::default(),
                        authored_domain_selection: None,
                    },
                )]);

        crate::source_state::signature::SignatureContract {
            kind: crate::source_state::signature::SignatureContractKind::Requires,
            keyword_source_span: None,
            binding: None,
            facts,
        }
    }
}
