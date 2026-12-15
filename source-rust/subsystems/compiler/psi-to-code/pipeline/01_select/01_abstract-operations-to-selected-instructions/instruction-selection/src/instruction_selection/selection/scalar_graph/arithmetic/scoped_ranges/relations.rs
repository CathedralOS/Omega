//! Order facts between two immutable SSA values. Compare the same subjects
//! after substituting successor arguments. An unknown arrival, a loop header,
//! or a spent work budget cannot contribute a path-local proof.
use super::{ConditionDef, GuardComparisons, OutgoingEdge, ScopedValueRanges};
use legalized_operations::{
    LegalizedScalarComparison, LegalizedScalarInstruction, LegalizedScalarInstructionKind,
};
use operation_evidence::value_ranges::{ProvedValueRanges, SealedIndexOrder, ValueOrder};
use optimization_core::AcceptedObligationFactIdentity;
use semantic_vocabulary::{MachineId, ValueId};

/// Exactly one most recent checked access can justify a subsequent comparison.
/// A new block starts empty. An effect, an unknown operation, or a distinct
/// access ends the window even when its operands have the same types.
#[derive(Default)]
pub(super) struct CheckedAccess {
    active: Option<(ValueId, ValueId, u64, AcceptedObligationFactIdentity)>,
    maximum: Option<ValueId>,
}

/// A fresh SSA length can stand for the sealed length only in an
/// uninterrupted length / shared read / identical length sequence. Equality
/// of the length instructions covers the full descriptor path and offset.
fn repeated_length(
    preceding: &[LegalizedScalarInstruction],
    current: &LegalizedScalarInstruction,
    length: ValueId,
) -> Option<ValueId> {
    use LegalizedScalarInstructionKind as Kind;
    use semantic_vocabulary::{ClosedScalarType, IntegerSign};
    let [.., first, read] = preceding else {
        return None;
    };
    let Kind::ByteSequenceLength {
        source, indices, ..
    } = &current.kind
    else {
        return None;
    };
    let Kind::ByteSequenceRead {
        source: read_source,
        indices: read_indices,
        ..
    } = &read.kind
    else {
        return None;
    };
    let result = current.result?;
    let ClosedScalarType::Integer(word) = result.scalar_type else {
        return None;
    };
    (first.result?.value == length
        && first.result?.scalar_type == result.scalar_type
        && word.sign() == IntegerSign::Unsigned
        && word.bits() == 64
        && first.kind == current.kind
        && source.access == terminal_psi::StructuralAccess::SharedBorrow
        && source == read_source
        && indices == read_indices
        && first.effect.output == read.effect.input
        && read.effect.output == current.effect.input
        && first.ownership.is_empty()
        && read.ownership.is_empty()
        && current.ownership.is_empty())
    .then_some(result.value)
}

impl CheckedAccess {
    pub(super) fn observe(
        &mut self,
        machine: MachineId,
        orders: &[SealedIndexOrder],
        preceding: &[LegalizedScalarInstruction],
        instruction: &LegalizedScalarInstruction,
    ) -> Option<(ValueId, bool, AcceptedObligationFactIdentity)> {
        use LegalizedScalarInstructionKind as Kind;
        let (index, length, obligation, accepted_fact) = match instruction.kind {
            Kind::ByteSequenceRead {
                index,
                length,
                obligation,
                accepted_fact,
                ..
            }
            | Kind::ByteSequenceWrite {
                index,
                length,
                obligation,
                accepted_fact,
                ..
            }
            | Kind::StructuralByteSequenceFieldRead {
                index,
                length,
                obligation,
                accepted_fact,
                ..
            }
            | Kind::ElementViewRead {
                index,
                length,
                obligation,
                accepted_fact,
                ..
            } => (index, length, obligation, accepted_fact),
            Kind::ByteSequenceLength { .. } => {
                let (index, length, _, identity) = self.active.take()?;
                let fresh = repeated_length(preceding, instruction, length)?;
                self.active = Some((index, fresh, instruction.effect.output, identity));
                return None;
            }
            Kind::Compare { .. }
            | Kind::Constant(_)
            | Kind::BooleanNot { .. }
            | Kind::IntegerWiden { .. } => {
                let (index, length, effect, identity) = self.active?;
                // Pure scalar instructions can settle work and advance the
                // effect token. Only the uninterrupted chain carries the fact.
                if instruction.effect.input != effect || !instruction.ownership.is_empty() {
                    self.active = None;
                    return None;
                }
                self.active = Some((index, length, instruction.effect.output, identity));
                if let Kind::Constant(semantic_vocabulary::IntegerValue::Unsigned(literal)) =
                    instruction.kind
                    && literal == u128::from(u64::MAX)
                {
                    self.maximum = Some(instruction.result?.value);
                    return None;
                }
                let Kind::Compare {
                    left,
                    right,
                    predicate,
                    operand_type,
                    right_operand_type,
                } = instruction.kind
                else {
                    return None;
                };
                let word = super::fixed_integer_word(operand_type)?;
                if operand_type != right_operand_type
                    || word.sign() != semantic_vocabulary::IntegerSign::Unsigned
                    || word.bits() != 64
                    || instruction.result?.scalar_type
                        != semantic_vocabulary::ClosedScalarType::Boolean
                {
                    return None;
                }
                // A strict bound by a u64 also proves the index is below
                // that type's maximum. Match only the active SSA length.
                let above_index = |value| value == length || Some(value) == self.maximum;
                let possible = if left == index && above_index(right) {
                    ValueOrder::LESS
                } else if right == index && above_index(left) {
                    ValueOrder::LESS.reversed()
                } else {
                    return None;
                };
                return Some((
                    instruction.result?.value,
                    possible.decides(ordering(predicate))?,
                    identity,
                ));
            }
            _ => {
                self.active = None;
                return None;
            }
        };
        self.maximum = None;
        self.active = (!orders.is_empty()
            && orders
                .binary_search(&SealedIndexOrder {
                    machine,
                    operation: instruction.operation,
                    obligation,
                    accepted_fact: accepted_fact.bytes(),
                    index,
                    length,
                })
                .is_ok())
        .then_some((index, length, instruction.effect.output, accepted_fact));
        None
    }
}

impl ScopedValueRanges {
    /// This decision records the exact evidence used, independently of any
    /// implication the interval or branch analyses could also discover.
    pub(crate) fn sealed_index_decision(
        &self,
        result: ValueId,
    ) -> Option<(bool, AcceptedObligationFactIdentity)> {
        if self.sealed_comparisons.is_empty() {
            return None;
        }
        let position = self
            .sealed_comparisons
            .binary_search_by_key(&result, |entry| entry.0)
            .ok()?;
        let (_, answer, identity) = self.sealed_comparisons[position];
        Some((answer, identity))
    }
}

pub(super) struct ComparisonFacts<'a> {
    pub machine: MachineId,
    pub contracts: Option<&'a ProvedValueRanges>,
    pub guards: &'a GuardComparisons,
    pub incoming_offsets: &'a [usize],
    pub incoming_edges: &'a [(usize, usize)],
    pub outgoing_edges: &'a [OutgoingEdge],
    pub edge_bindings: &'a [(ValueId, ValueId)],
    pub loop_headers: &'a [bool],
    pub entry: usize,
}

fn ordering(predicate: LegalizedScalarComparison) -> ValueOrder {
    match predicate {
        LegalizedScalarComparison::Equal => ValueOrder::EQUAL,
        LegalizedScalarComparison::LessThan => ValueOrder::LESS,
        LegalizedScalarComparison::LessOrEqual => ValueOrder::LESS_OR_EQUAL,
    }
}

impl ComparisonFacts<'_> {
    /// Resolve order facts once, independently of the interval fixed point.
    /// Each comparison pays for at most 32 incoming edges and bindings total,
    /// including every arm of a diamond. No quadratic table of pairs is built.
    pub(super) fn decisions(
        &self,
        ranges: &ScopedValueRanges,
        conditions: Vec<(ValueId, ConditionDef)>,
    ) -> Vec<(ValueId, bool)> {
        // Consume the sorted definitions here. Path queries and interval
        // propagation both use the immutable edge comparisons.
        conditions
            .into_iter()
            .filter_map(|(result, definition)| {
                let ConditionDef::Compare {
                    block,
                    predicate,
                    left,
                    right,
                } = definition
                else {
                    return None;
                };
                if let Some((answer, _)) = ranges.sealed_index_decision(result) {
                    return Some((result, answer));
                }
                let mut remaining = 32;
                self.possible_order(block, left, right, &mut remaining)
                    .decides(ordering(predicate))
                    .map(|answer| (result, answer))
            })
            .collect()
    }

    fn possible_order(
        &self,
        block: usize,
        left: ValueId,
        right: ValueId,
        remaining: &mut usize,
    ) -> ValueOrder {
        if left == right {
            return ValueOrder::EQUAL;
        }
        let entry_order = self
            .contracts
            .and_then(|contracts| contracts.comparison_order(self.machine, left, right))
            .unwrap_or(ValueOrder::ANY);
        if block == self.entry || self.loop_headers[block] {
            return entry_order;
        }
        if block + 1 >= self.incoming_offsets.len() {
            return entry_order;
        }
        let predecessors =
            &self.incoming_edges[self.incoming_offsets[block]..self.incoming_offsets[block + 1]];
        if predecessors.is_empty() {
            return entry_order;
        }
        let mut arrivals: Option<ValueOrder> = None;
        for &(predecessor, flat_edge) in predecessors {
            let edge = &self.outgoing_edges[flat_edge];
            let bindings = &self.edge_bindings[edge.binding_start..edge.binding_end];
            let guard = &edge.guard;
            let Some(budget) = remaining.checked_sub(1 + bindings.len()) else {
                return entry_order;
            };
            *remaining = budget;
            // Bindings are simultaneous. Never follow a second binding from
            // the argument of the first one on the same edge.
            let (source_left, source_right) = if bindings.is_empty() {
                (left, right)
            } else {
                let argument = |parameter| {
                    bindings
                        .iter()
                        .find(|(bound, _)| *bound == parameter)
                        .map_or(parameter, |(_, argument)| *argument)
                };
                (argument(left), argument(right))
            };
            let mut path = self.possible_order(predecessor, source_left, source_right, remaining);
            for comparison in self.guards.get(guard) {
                let order = ordering(comparison.predicate);
                let order = if comparison.expected {
                    order
                } else {
                    order.negated()
                };
                let subjects = (comparison.left, comparison.right);
                if subjects == (source_left, source_right) {
                    path = path.intersect(order);
                } else if subjects == (source_right, source_left) {
                    path = path.intersect(order.reversed());
                }
            }
            let combined = arrivals.map_or(path, |other| other.union(path));
            if combined == ValueOrder::ANY {
                return entry_order;
            }
            arrivals = Some(combined);
        }
        let arrived = arrivals.unwrap_or(ValueOrder::ANY);
        if entry_order == ValueOrder::ANY {
            arrived
        } else {
            entry_order.intersect(arrived)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_back_edge_or_incomplete_search_cannot_prove_a_join_from_one_arm() {
        let left = ValueId::new(1).unwrap();
        let right = ValueId::new(2).unwrap();
        let condition = ValueId::new(3).unwrap();
        let conditions = [(
            condition,
            ConditionDef::Compare {
                block: 0,
                predicate: LegalizedScalarComparison::LessThan,
                left,
                right,
            },
        )];
        let incoming_offsets = [0usize, 0, 2];
        let incoming_edges = [(0usize, 0usize), (0, 1)];
        let mut guards = GuardComparisons::default();
        let outgoing_edges = [
            OutgoingEdge {
                target: 1,
                binding_start: 0,
                binding_end: 0,
                guard: guards.record(condition, true, &conditions),
            },
            OutgoingEdge {
                target: 1,
                binding_start: 0,
                binding_end: 0,
                guard: guards.record(condition, false, &conditions),
            },
        ];
        let mut facts = ComparisonFacts {
            machine: MachineId::new(1).unwrap(),
            contracts: None,
            guards: &guards,
            incoming_offsets: &incoming_offsets,
            incoming_edges: &incoming_edges,
            outgoing_edges: &outgoing_edges,
            edge_bindings: &[],
            loop_headers: &[false, false],
            entry: 0,
        };
        let mut remaining = 1;
        assert_eq!(
            facts.possible_order(1, left, right, &mut remaining),
            ValueOrder::ANY
        );

        // A header's initial entry condition need not hold after a back edge.
        let initial_offsets = [0usize, 0, 1];
        let initial_edges = [(0usize, 0usize)];
        facts.incoming_offsets = &initial_offsets;
        facts.incoming_edges = &initial_edges;
        let mut remaining = 32;
        assert_eq!(
            facts.possible_order(1, left, right, &mut remaining),
            ValueOrder::LESS
        );
        facts.loop_headers = &[false, true];
        assert_eq!(
            facts.possible_order(1, left, right, &mut remaining),
            ValueOrder::ANY
        );
    }
}
