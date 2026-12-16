/*
    Assembly instructions see their enclosing lexical prefix and their own
    preceding temporaries. A sibling label never supplies a lexical binding.
*/

use super::routing;
use crate::names::expressions::assign_statement_expression_symbols;
use crate::names::scopes::MachineScope;
use crate::source_resolved::{expression, name, signature, statement, types};
use crate::source_symbols::SymbolTable;
use arena::{HandleSpan, RetainedArena as Arena};
use symbols::SymbolHandle;

pub(in crate::names) struct AssemblyScopeRouting<'scope> {
    pub graphs: &'scope Arena<statement::AssemblyControlFlow>,
    pub blocks: &'scope Arena<statement::AssemblyBlock>,
    pub contracts: &'scope Arena<expression::ExpressionHandle>,
    pub statements: &'scope mut Arena<statement::Statement>,
    pub expressions: &'scope mut expression::ExpressionTable,
    pub child_types: &'scope mut crate::source_resolved::types::TypeReferenceArena,
    pub type_constraints: &'scope Arena<types::DomainConstraint>,
    pub path_members: &'scope mut Arena<name::DiagnosticName>,
    pub symbols: &'scope SymbolTable,
}

impl AssemblyScopeRouting<'_> {
    pub(in crate::names) fn assign(
        &mut self,
        machine: &MachineScope<'_>,
        parameters: &[signature::StateParameter],
        state: SymbolHandle,
        outer: HandleSpan<statement::Statement>,
    ) {
        let outer_slice = self.statements.span_or_empty(outer);
        if !outer_slice
            .iter()
            .any(|statement| matches!(statement, statement::Statement::Assembly(_)))
        {
            return;
        }
        let outer = outer_slice.to_vec();
        for (index, statement) in outer.iter().enumerate() {
            let statement::Statement::Assembly(handle) = statement else {
                continue;
            };
            let graph = self.graphs.get(*handle);
            let entry = MachineScope {
                prior_statements: &outer[..index],
                ..*machine
            };
            for expression in self.contracts.span_or_empty(graph.primitives) {
                assign_statement_expression_symbols(
                    self.symbols,
                    &entry,
                    parameters,
                    state,
                    self.expressions,
                    self.child_types,
                    *expression,
                );
            }
            for expression in graph
                .scratch
                .iter()
                .copied()
                .filter(|expression| expression.is_valid())
            {
                assign_statement_expression_symbols(
                    self.symbols,
                    &entry,
                    parameters,
                    state,
                    self.expressions,
                    self.child_types,
                    expression,
                );
            }
            for block in self.blocks.span_or_empty(graph.blocks) {
                let prefix = &outer[..index];
                let entry = MachineScope {
                    prior_statements: prefix,
                    ..*machine
                };
                for expression in self
                    .contracts
                    .span_or_empty(block.requires)
                    .iter()
                    .chain(self.contracts.span_or_empty(block.ranking))
                {
                    assign_statement_expression_symbols(
                        self.symbols,
                        &entry,
                        parameters,
                        state,
                        self.expressions,
                        self.child_types,
                        *expression,
                    );
                }
                let block_instructions = self.statements.span_or_empty(block.instructions);
                let mut sequence = Vec::with_capacity(prefix.len() + block_instructions.len());
                sequence.extend_from_slice(prefix);
                sequence.extend_from_slice(block_instructions);
                for index in prefix.len()..sequence.len() {
                    let (prior, next) = sequence.split_at_mut(index);
                    let scope = MachineScope {
                        prior_statements: prior,
                        ..*machine
                    };
                    routing::assign_statement_symbols(
                        &scope,
                        parameters,
                        state,
                        self.expressions,
                        self.child_types,
                        self.type_constraints,
                        self.path_members,
                        &mut next[0],
                        self.symbols,
                    );
                }
                let exit = MachineScope {
                    prior_statements: &sequence,
                    ..*machine
                };
                for expression in self.contracts.span_or_empty(block.ensures) {
                    assign_statement_expression_symbols(
                        self.symbols,
                        &exit,
                        parameters,
                        state,
                        self.expressions,
                        self.child_types,
                        *expression,
                    );
                }
                if !block.instructions.is_empty() {
                    self.statements
                        .span_mut_or_empty(block.instructions)
                        .clone_from_slice(&sequence[prefix.len()..]);
                }
            }
        }
    }
}
