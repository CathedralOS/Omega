use crate::source_resolved::name::DiagnosticName;
use crate::source_resolved::signature::{SignatureContract, StateParameter};
use crate::source_resolved::statement::{Statement, StatementNode};
use arena::HandleSpan;
use std::ops::{Deref, DerefMut};
use symbols::SymbolHandle;

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct State {
    pub symbol: SymbolHandle,
    pub name: DiagnosticName,
    pub storage: StateStorage,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct StateStorage {
    pub parameters: HandleSpan<StateParameter>,
    pub return_type: Option<crate::source_resolved::types::TypeReference>,
    pub contracts: HandleSpan<SignatureContract>,
    /// Resolver construction rows and retained lexical declarations.
    pub(in crate::source_resolved) construction_statements: HandleSpan<Statement>,
    /// Published instruction span. Read the executable body with `SymbolResolvedTrees::state_body`.
    pub statement_nodes: HandleSpan<StatementNode>,
}

deref_to_storage!(State => StateStorage);

impl State {
    pub fn header(
        name: DiagnosticName,
        parameters: HandleSpan<StateParameter>,
        return_type: Option<crate::source_resolved::types::TypeReference>,
    ) -> Self {
        Self {
            name,
            storage: StateStorage {
                parameters,
                return_type,
                ..Default::default()
            },
            ..Default::default()
        }
    }

    /// Resolver access before publication, when a statement can still acquire a bound symbol.
    pub fn construction_statement_span(&self) -> HandleSpan<Statement> {
        self.storage.construction_statements
    }

    pub fn set_construction_statements(&mut self, statements: HandleSpan<Statement>) {
        self.storage.construction_statements = statements;
    }

    /// Deferred completion may replace a body's instructions while retaining its exact header.
    pub fn has_same_header_as(&self, previous: &Self) -> bool {
        let State {
            symbol,
            name,
            storage:
                StateStorage {
                    parameters,
                    return_type,
                    contracts,
                    construction_statements: _,
                    statement_nodes: _,
                },
        } = self;
        *symbol == previous.symbol
            && *name == previous.name
            && *parameters == previous.storage.parameters
            && *return_type == previous.storage.return_type
            && *contracts == previous.storage.contracts
    }
}

#[cfg(test)]
pub(crate) fn test_state(statements: HandleSpan<Statement>) -> State {
    State {
        symbol: SymbolHandle::invalid(),
        name: DiagnosticName::generated("entry"),
        storage: StateStorage {
            parameters: HandleSpan::empty(),
            contracts: HandleSpan::empty(),
            return_type: Some(crate::source_resolved::types::TypeReference::Named {
                supplied_operand_owner: Default::default(),
                symbol: SymbolHandle::invalid(),
                name: DiagnosticName::generated("i32"),
            }),
            construction_statements: statements,
            statement_nodes: HandleSpan::empty(),
        },
    }
}
