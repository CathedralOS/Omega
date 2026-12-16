/*
    A block value's statements see the statements before the statement
    that holds the block, then the block's own earlier statements; its
    final value sees all of them. The block's locals are absent from every
    other sequence, so they leave scope at its end. The enclosing
    statement's own walk leaves the block to this routing.
*/

use super::routing;
use crate::names::expressions::assign_statement_expression_symbols;
use crate::names::scopes::MachineScope;
use crate::source_resolved::{expression, name, signature, statement, types};
use crate::source_symbols::SymbolTable;
use arena::{HandleSpan, RetainedArena as Arena};
use symbols::SymbolHandle;

pub(in crate::names) struct BlockScopeRouting<'scope> {
    pub statements: &'scope mut Arena<statement::Statement>,
    pub expressions: &'scope mut expression::ExpressionTable,
    pub child_types: &'scope mut crate::source_resolved::types::TypeReferenceArena,
    pub type_constraints: &'scope Arena<types::DomainConstraint>,
    pub path_members: &'scope mut Arena<name::DiagnosticName>,
    pub symbols: &'scope SymbolTable,
}

impl BlockScopeRouting<'_> {
    pub(in crate::names) fn assign(
        &mut self,
        machine: &MachineScope<'_>,
        parameters: &[signature::StateParameter],
        state: SymbolHandle,
        outer: HandleSpan<statement::Statement>,
    ) {
        let outer_slice = self.statements.span_or_empty(outer);
        let mut outer_blocks = Vec::new();
        let mut statement_blocks = Vec::new();
        for (statement_ordinal, statement) in outer_slice.iter().enumerate() {
            statement_blocks.clear();
            statement.visit_operands(self.expressions, |operand| {
                self.expressions
                    .direct_blocks(operand, &mut statement_blocks);
            });
            for &block in &statement_blocks {
                outer_blocks.push((statement_ordinal, block));
            }
        }
        if outer_blocks.is_empty() {
            return;
        }
        let outer = outer_slice.to_vec();
        for (statement_ordinal, block) in outer_blocks {
            self.block(
                machine,
                parameters,
                state,
                &outer[..statement_ordinal],
                block,
            );
        }
    }

    /// The blocks of `sequence[first..]`, each seeing the statements
    /// before the statement that holds it.
    fn sequence(
        &mut self,
        machine: &MachineScope<'_>,
        parameters: &[signature::StateParameter],
        state: SymbolHandle,
        sequence: &[statement::Statement],
        first: usize,
    ) {
        let mut blocks = Vec::new();
        for statement_ordinal in first..sequence.len() {
            blocks.clear();
            sequence[statement_ordinal].visit_operands(self.expressions, |operand| {
                self.expressions.direct_blocks(operand, &mut blocks);
            });
            for &block in &blocks {
                self.block(
                    machine,
                    parameters,
                    state,
                    &sequence[..statement_ordinal],
                    block,
                );
            }
        }
    }

    fn blocks_in(
        &mut self,
        machine: &MachineScope<'_>,
        parameters: &[signature::StateParameter],
        state: SymbolHandle,
        prefix: &[statement::Statement],
        expression: expression::ExpressionHandle,
    ) {
        let mut blocks = Vec::new();
        self.expressions.direct_blocks(expression, &mut blocks);
        for block in blocks {
            self.block(machine, parameters, state, prefix, block);
        }
    }

    fn block(
        &mut self,
        machine: &MachineScope<'_>,
        parameters: &[signature::StateParameter],
        state: SymbolHandle,
        prefix: &[statement::Statement],
        block: expression::ExpressionHandle,
    ) {
        let expression::ExpressionNode::Block(found) = *self.expressions.expression(block) else {
            return;
        };
        let block_statements = self.statements.span_or_empty(found.statements);
        let start = prefix.len();
        let mut sequence = Vec::with_capacity(start + block_statements.len());
        sequence.extend_from_slice(prefix);
        sequence.extend_from_slice(block_statements);
        for index in start..sequence.len() {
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
        let scope = MachineScope {
            prior_statements: &sequence,
            ..*machine
        };
        assign_statement_expression_symbols(
            self.symbols,
            &scope,
            parameters,
            state,
            self.expressions,
            self.child_types,
            found.tail,
        );
        if !found.statements.is_empty() {
            self.statements
                .span_mut_or_empty(found.statements)
                .clone_from_slice(&sequence[start..]);
        }
        self.sequence(machine, parameters, state, &sequence, start);
        self.blocks_in(machine, parameters, state, &sequence, found.tail);
    }
}
