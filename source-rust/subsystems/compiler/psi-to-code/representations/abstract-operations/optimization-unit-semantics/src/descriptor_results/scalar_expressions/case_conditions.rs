// Recovers structural case-membership predicates forwarded into `Conditional` branches across side-effect-free spans.

use super::*;
use terminal_psi::StructuralTypeDeclaration;
use terminal_semantics::descriptor_results::{DescriptorCasePredicate, DescriptorMachine};

#[cfg(test)]
mod tests;
type Position = (BlockId, usize);

#[derive(Clone, PartialEq, Eq)]
struct CapturedTest {
    observation: Position, // Node where `StructuralCaseMembership` was originally observed.
    predicate: DescriptorCasePredicate,
    truth: bool, // Polarity of the boolean value relative to `predicate` (flipped by `BooleanNot`).
}

impl ScalarExpressions<'_> {
    pub(in crate::descriptor_results) fn retain_case_conditions(
        &self,
        types: &[StructuralTypeDeclaration],
        graph: &mut DescriptorMachine,
        allow_compacted_inert: bool,
    ) {
        let mut conditions = Vec::new();
        let mut active = Vec::new();
        let block_iter = self.blocks.iter().filter(|block| {
            self.blocks_strictly_sorted
                || self
                    .block(block.id)
                    .is_some_and(|selected| std::ptr::eq(selected, *block))
        });
        for block in block_iter {
            for (index, node) in block.nodes.iter().enumerate() {
                let O::Conditional {
                    condition,
                    when_true,
                    when_false,
                } = &node.operation
                else {
                    continue;
                };
                active.clear();
                let Some(test) = self.case_test(
                    types,
                    graph,
                    *condition,
                    (block.id, index),
                    &mut active,
                    allow_compacted_inert,
                ) else {
                    continue;
                };
                let predicates = node
                    .successors
                    .iter()
                    .map(|edge| {
                        let truth = if edge.psi_edge == when_true.psi_edge
                            && edge.target == when_true.target
                        {
                            test.truth
                        } else if edge.psi_edge == when_false.psi_edge
                            && edge.target == when_false.target
                        {
                            !test.truth
                        } else {
                            return None;
                        };
                        Some((test.predicate.clone(), truth))
                    })
                    .collect::<Option<Vec<_>>>();
                if let Some(predicates) = predicates.filter(|predicates| predicates.len() == 2)
                    && let Ok(index) = u32::try_from(index)
                {
                    conditions.push(((block.id, index), predicates));
                }
            }
        }
        graph.case_successors.extend(conditions);
    }

    fn case_test(
        &self,
        types: &[StructuralTypeDeclaration],
        graph: &DescriptorMachine,
        value: ValueId,
        position: Position,
        active: &mut Vec<(ValueId, Position)>,
        allow_compacted_inert: bool,
    ) -> Option<CapturedTest> {
        // Break block-parameter cycles so a loop-carried boolean cannot recurse
        // forever; all predecessors must agree on the same observation to succeed.
        let key = (value, position);
        if active.contains(&key) {
            return None;
        }
        active.push(key);
        let result = (|| {
            if let Some(definition) = self.definition(value) {
                let node = definition.node;
                let (block, index) = definition.position;
                if block != position.0
                    || index >= position.1
                    || !self.unchanged(
                        graph,
                        position.0,
                        index + 1,
                        position.1,
                        allow_compacted_inert,
                    )
                {
                    return None;
                }
                return if let O::StructuralCaseMembership {
                    source, path, case, ..
                } = &node.operation
                {
                    let subject = terminal_semantics::descriptor_lifetimes::descriptor_location(
                        types,
                        *source,
                        *graph.place_types.get(source)?,
                        path,
                        None,
                    )?;
                    Some(CapturedTest {
                        observation: (block, index),
                        predicate: DescriptorCasePredicate {
                            subject: subject.into(),
                            case: *case,
                        },
                        truth: true,
                    })
                } else if let O::BooleanNot { operand, .. } = &node.operation {
                    let mut test = self.case_test(
                        types,
                        graph,
                        *operand,
                        (block, index),
                        active,
                        allow_compacted_inert,
                    )?;
                    test.truth = !test.truth;
                    Some(test)
                } else {
                    None
                };
            }
            if self.owner(value) != Some(position.0)
                || !self.unchanged(graph, position.0, 0, position.1, allow_compacted_inert)
            {
                return None;
            }
            let incoming = self.incoming_edges(position.0);
            if incoming.is_empty() {
                return None;
            }
            let mut selected = None;
            for (_, incoming) in incoming {
                if !incoming.edge.structural_bindings.is_empty() {
                    return None;
                }
                let actual = incoming.edge.binding(value)?.argument;
                let test = self.case_test(
                    types,
                    graph,
                    actual,
                    incoming.source,
                    active,
                    allow_compacted_inert,
                )?;
                if selected.as_ref().is_some_and(|selected| selected != &test) {
                    return None;
                }
                selected = Some(test);
            }
            selected
        })();
        active.pop();
        result
    }

    // Require every intervening node between the membership test and the branch
    // to be completely inert so the observed sum tag cannot have been overwritten.
    fn unchanged(
        &self,
        graph: &DescriptorMachine,
        block: BlockId,
        start: usize,
        end: usize,
        allow_compacted_inert: bool,
    ) -> bool {
        let Some(nodes) = self
            .block(block)
            .and_then(|block| block.nodes.get(start..end))
        else {
            return false;
        };
        nodes.iter().enumerate().all(|(offset, node)| {
            let Ok(index) = u32::try_from(start + offset) else {
                return false;
            };
            let position = (block, index);
            match graph.flow.get(&position) {
                Some(step) => {
                    step.definitions.is_empty()
                        && step.derivations.is_empty()
                        && !step.may_escape
                        && !graph.calls.contains_key(&position)
                        && !graph.contents_transfers.contains_key(&position)
                        && !graph.payload_invalidations.contains_key(&position)
                        && node.ownership.is_empty()
                }
                None => allow_compacted_inert && node.ownership.is_empty(),
            }
        })
    }
}
