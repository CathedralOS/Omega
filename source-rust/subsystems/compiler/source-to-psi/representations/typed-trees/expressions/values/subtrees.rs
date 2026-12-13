use crate::source_state::expression::{ExpressionHandle, ExpressionNode};

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SubtreeEdges {
    pub saved_sources: bool,
    pub atomic_results: bool,
    pub pattern_dependencies: bool,
}

impl SubtreeEdges {
    pub const VALUES: Self = Self {
        saved_sources: false,
        atomic_results: false,
        pattern_dependencies: false,
    };

    pub const STRUCTURAL: Self = Self {
        saved_sources: false,
        atomic_results: true,
        pattern_dependencies: false,
    };
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SubtreeVisit {
    Found,
    Descend,
    Prune,
    Instead(ExpressionHandle),
    InsteadEach(Vec<ExpressionHandle>),
}

impl crate::source_state::TypedTrees {
    /// The two source operands belong to the same checked exchange. The
    /// receiver is `atomic.value`; an exchange has no second result binding.
    pub fn atomic_exchange_operands(
        &self,
        atomic: &crate::source_state::expression::TableAtomicExpression,
    ) -> Option<[ExpressionHandle; 2]> {
        use language_core::atomic::AtomicOrderingPlan;
        let (success, failure) = match atomic.ordering {
            AtomicOrderingPlan::CompareExchange { success, failure }
            | AtomicOrderingPlan::CompareExchangeOnce { success, failure } => (success, failure),
            _ => return None,
        };
        if atomic.result.is_valid()
            || !atomic.result_custody.has_structural_result()
            || !atomic.result_custody.is_valid_for(atomic.ordering)
            || !failure.valid_compare_exchange_failure(success)
            || !atomic
                .inputs()
                .all(|input| self.expression_table.expression_is_valid(input))
        {
            return None;
        }
        atomic.exchange_operands
    }

    /// Direct source children in operand order. Atomic observation
    /// operands follow their retained custody declaration.
    pub fn expression_children(
        &self,
        node: &ExpressionNode,
        mut child: impl FnMut(ExpressionHandle),
    ) {
        self.subtree_children(node, SubtreeEdges::STRUCTURAL, |expression| {
            child(expression);
            false
        });
    }

    /*
        Visits `root`'s subtree in pre-order, children in edge order, and
        stops at the first `Found`. The walk keeps its pending nodes in a
        stack it owns rather than on the thread's call stack, so a long
        operator chain or deep nesting costs memory, not stack depth.
    */
    pub fn subtree_any(
        &self,
        root: ExpressionHandle,
        edges: SubtreeEdges,
        mut visit: impl FnMut(ExpressionHandle, &ExpressionNode) -> SubtreeVisit,
    ) -> bool {
        let mut pending = vec![root];
        let mut children = Vec::new();
        while let Some(expression) = pending.pop() {
            if !expression.is_valid() {
                continue;
            }
            let node = self.expression_table.expression(expression);
            match visit(expression, node) {
                SubtreeVisit::Found => return true,
                SubtreeVisit::Prune => continue,
                SubtreeVisit::Instead(child) => pending.push(child),
                SubtreeVisit::InsteadEach(replacements) => {
                    pending.extend(replacements.into_iter().rev());
                }
                SubtreeVisit::Descend => {
                    self.subtree_children(node, edges, |child| {
                        children.push(child);
                        false
                    });
                    pending.extend(children.drain(..).rev());
                }
            }
        }
        false
    }

    pub fn subtree_for_each(
        &self,
        root: ExpressionHandle,
        edges: SubtreeEdges,
        mut visit: impl FnMut(ExpressionHandle, &ExpressionNode),
    ) {
        self.subtree_any(root, edges, |expression, node| {
            visit(expression, node);
            SubtreeVisit::Descend
        });
    }

    pub fn subtree_children(
        &self,
        node: &ExpressionNode,
        edges: SubtreeEdges,
        mut child: impl FnMut(ExpressionHandle) -> bool,
    ) {
        if let ExpressionNode::SavedSubject(saved) = node {
            if edges.saved_sources
                && let Some(source) = self.saved_value_source(saved)
            {
                child(source);
            }
            return;
        }
        self.tables.operand_children(node, edges, child);
    }
}

impl crate::source_state::TypedTreeTables {
    /// The operands `subtree_children` visits, except a saved subject's
    /// source, which needs the whole program's captures.
    pub fn operand_children(
        &self,
        node: &ExpressionNode,
        edges: SubtreeEdges,
        mut child: impl FnMut(ExpressionHandle) -> bool,
    ) {
        let table = &self.expression_table;
        match node {
            // Evaluating a block evaluates its statements, then its value.
            ExpressionNode::Block(block) => {
                for statement in self.statement_table.statements(block.statements) {
                    if self
                        .try_visit_expression_roots(statement, |_, root| {
                            if child(root) {
                                std::ops::ControlFlow::Break(())
                            } else {
                                std::ops::ControlFlow::Continue(())
                            }
                        })
                        .is_break()
                    {
                        return;
                    }
                }
                child(block.tail);
            }
            ExpressionNode::SavedSubject(_) => {}
            ExpressionNode::Match(dispatch) => {
                if table.match_subject_values(*dispatch).any(&mut child) {
                    return;
                }
                for arm in table.match_arms(dispatch.arms) {
                    let stop = if edges.pattern_dependencies {
                        table.match_row_dependencies(arm).any(&mut child)
                    } else {
                        table.match_row_operands(arm).any(&mut child)
                    };
                    if stop || child(arm.value) {
                        return;
                    }
                }
            }
            ExpressionNode::Atomic(atomic) => {
                let _ = atomic.inputs().any(&mut child)
                    || (edges.atomic_results && atomic.result.is_valid() && child(atomic.result));
            }
            ExpressionNode::ArrayLiteral(values) => {
                let _ = table
                    .expression_handles(*values)
                    .iter()
                    .any(|value| child(*value));
            }
            ExpressionNode::Binary(binary) => {
                let _ = child(binary.left) || child(binary.right);
            }
            ExpressionNode::Call(call) => {
                let _ = call
                    .runtime_call
                    .as_ref()
                    .is_some_and(|runtime| child(runtime.callee))
                    || child(call.receiver)
                    || table
                        .expression_handles(call.arguments)
                        .iter()
                        .any(|argument| child(*argument));
            }
            ExpressionNode::Cast(cast) => {
                child(cast.value);
            }
            ExpressionNode::Indexed(indexed) => {
                let _ = child(indexed.collection) || child(indexed.index);
            }
            ExpressionNode::Range(range) => {
                let _ = child(range.start) || child(range.end);
            }
            ExpressionNode::Member(member) => {
                child(member.receiver);
            }
            ExpressionNode::Borrow(borrow) => {
                child(borrow.target);
            }
            ExpressionNode::Unary(unary) => {
                child(unary.operand);
            }
            ExpressionNode::StructLiteral(literal) => {
                let _ = table
                    .struct_fields(literal.fields)
                    .iter()
                    .any(|field| child(field.value));
            }
            ExpressionNode::MachineValue(_)
            | ExpressionNode::TypeExpression(_)
            | crate::source_state::literal_expression_pattern!() => {}
        }
    }

    /// Append the block values `expression` evaluates without entering
    /// another block: each found block is reported once and not entered.
    pub fn direct_blocks(&self, expression: ExpressionHandle, blocks: &mut Vec<ExpressionHandle>) {
        let edges = SubtreeEdges {
            saved_sources: false,
            atomic_results: true,
            pattern_dependencies: true,
        };
        let mut seen_slots: Option<Box<[Option<usize>]>> = None;
        let mut pending = vec![expression];
        while let Some(expression) = pending.pop() {
            if !expression.is_valid() {
                continue;
            }
            match self.expression_table.expression(expression) {
                ExpressionNode::Block(_) => {
                    push_unique_subtree_block(blocks, &mut seen_slots, expression);
                }
                node => self.operand_children(node, edges, |child| {
                    pending.push(child);
                    false
                }),
            }
        }
    }

    /// `statements` and the statements of every block value beneath them,
    /// at any depth, each span once: a body's whole local roster.
    pub fn body_statement_spans(
        &self,
        statements: arena::HandleSpan<crate::source_state::statement::StatementNode>,
    ) -> Vec<arena::HandleSpan<crate::source_state::statement::StatementNode>> {
        let mut spans = vec![statements];
        let mut position = 0;
        while let Some(&span) = spans.get(position) {
            for statement in self.statement_table.statements(span) {
                for block in self.statement_blocks(statement) {
                    if let ExpressionNode::Block(found) = self.expression_table.expression(block) {
                        spans.push(found.statements);
                    }
                }
            }
            position += 1;
        }
        spans
    }

    pub fn body_statement_handles(
        &self,
        statements: arena::HandleSpan<crate::source_state::statement::StatementNode>,
    ) -> impl Iterator<Item = crate::source_state::statement::StatementHandle> + use<> {
        self.body_statement_spans(statements)
            .into_iter()
            .flat_map(|span| span.handles())
    }

    /// The block values a statement evaluates directly, outermost first:
    /// blocks in its operands and in those blocks' final values. Statements
    /// inside a block belong to that block and are not entered.
    pub fn statement_blocks(
        &self,
        statement: &crate::source_state::statement::StatementNode,
    ) -> Vec<ExpressionHandle> {
        let mut blocks = Vec::new();
        self.visit_expression_roots(statement, |_, root| {
            self.direct_blocks(root, &mut blocks);
        });
        let mut position = 0;
        while let Some(&block) = blocks.get(position) {
            if let ExpressionNode::Block(found) = self.expression_table.expression(block) {
                let tail = found.tail;
                self.direct_blocks(tail, &mut blocks);
            }
            position += 1;
        }
        blocks
    }
}

const SUBTREE_BLOCK_INLINE_LIMIT: usize = 16;

fn subtree_block_hash(handle: ExpressionHandle) -> usize {
    use std::hash::BuildHasher;
    let key = ((handle.arena_index() as u64) << 32) | (handle.generation() as u64);
    arena::BuildIndexHasher.hash_one(key) as usize
}

fn build_subtree_block_slots(items: &[ExpressionHandle]) -> Box<[Option<usize>]> {
    let capacity = items
        .len()
        .saturating_mul(2)
        .max(SUBTREE_BLOCK_INLINE_LIMIT * 2)
        .next_power_of_two();
    let mut slots = vec![None; capacity].into_boxed_slice();
    let mask = capacity - 1;
    for (entry_index, &item) in items.iter().enumerate() {
        let mut slot_position = subtree_block_hash(item) & mask;
        while slots[slot_position].is_some() {
            slot_position = (slot_position + 1) & mask;
        }
        slots[slot_position] = Some(entry_index);
    }
    slots
}

fn push_unique_subtree_block(
    items: &mut Vec<ExpressionHandle>,
    slots: &mut Option<Box<[Option<usize>]>>,
    handle: ExpressionHandle,
) {
    if slots.is_none() && items.len() > SUBTREE_BLOCK_INLINE_LIMIT {
        *slots = Some(build_subtree_block_slots(items));
    }
    if let Some(table) = slots.as_mut() {
        let hash = subtree_block_hash(handle);
        let mask = table.len() - 1;
        let mut slot_position = hash & mask;
        while let Some(entry_index) = table[slot_position] {
            if items[entry_index] == handle {
                return;
            }
            slot_position = (slot_position + 1) & mask;
        }
        let entry_index = items.len();
        items.push(handle);
        if items.len() * 2 >= table.len() {
            *table = build_subtree_block_slots(items);
        } else {
            table[slot_position] = Some(entry_index);
        }
    } else if !items.contains(&handle) {
        items.push(handle);
        if items.len() > SUBTREE_BLOCK_INLINE_LIMIT {
            *slots = Some(build_subtree_block_slots(items));
        }
    }
}

#[cfg(test)]
mod subtree_dedup_tests {
    use super::push_unique_subtree_block;
    use crate::source_state::expression::ExpressionHandle;

    #[test]
    fn push_unique_subtree_block_preserves_order_past_inline_limit() {
        let mut blocks = Vec::new();
        let mut slots = None;
        for index in 0u32..28 {
            push_unique_subtree_block(
                &mut blocks,
                &mut slots,
                ExpressionHandle::from_parts(index, 1),
            );
        }
        assert!(slots.is_some());
        for index in 0u32..28 {
            push_unique_subtree_block(
                &mut blocks,
                &mut slots,
                ExpressionHandle::from_parts(index, 1),
            );
        }
        assert_eq!(blocks.len(), 28);
        for (position, handle) in blocks.iter().enumerate() {
            assert_eq!(handle.arena_index(), position as u32);
        }
    }
}
