//! Order facts between two immutable SSA values. Compare the same subjects
//! after substituting successor arguments. An unknown arrival, a loop header,
//! or a spent work budget cannot contribute a path-local proof.
use super::{ConditionDef, EdgeGuard, OutgoingEdge, ScopedValueRanges, visit_guard_comparisons};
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

impl CheckedAccess {
    pub(super) fn observe(
        &mut self,
        machine: MachineId,
        orders: &[SealedIndexOrder],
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
                // that type's maximum. No other length observation is an alias.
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
    pub conditions: &'a [(ValueId, ConditionDef)],
    pub incoming: &'a [Vec<(usize, usize)>],
    pub outgoing: &'a [Vec<OutgoingEdge>],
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
    pub(super) fn decisions(&self, ranges: &ScopedValueRanges) -> Vec<(ValueId, bool)> {
        if self.conditions.is_empty() {
            return Vec::new();
        }
        // Condition definitions already exclude non-integers and are sorted
        // by result ID, so filtering preserves binary-search order.
        self.conditions
            .iter()
            .filter_map(|&(result, definition)| {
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
            .and_then(|contracts| contracts.parameter_order(self.machine, left, right))
            .unwrap_or(ValueOrder::ANY);
        if block == self.entry || self.loop_headers[block] {
            return entry_order;
        }
        let predecessors = &self.incoming[block];
        if predecessors.is_empty() {
            return entry_order;
        }
        let mut arrivals: Option<ValueOrder> = None;
        for &(predecessor, edge) in predecessors {
            let (_, bindings, guard) = &self.outgoing[predecessor][edge];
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
            if let EdgeGuard::Bool(condition, expected) = *guard {
                visit_guard_comparisons(
                    condition,
                    expected,
                    self.conditions,
                    0,
                    &mut |predicate, first, second, taken| {
                        let order = ordering(predicate);
                        let order = if taken { order } else { order.negated() };
                        if (first, second) == (source_left, source_right) {
                            path = path.intersect(order);
                        } else if (second, first) == (source_left, source_right) {
                            path = path.intersect(order.reversed());
                        }
                    },
                );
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
        let incoming = [vec![], vec![(0, 0), (0, 1)]];
        let outgoing = [
            vec![
                (1, vec![], EdgeGuard::Bool(condition, true)),
                (1, vec![], EdgeGuard::Bool(condition, false)),
            ],
            vec![],
        ];
        let mut facts = ComparisonFacts {
            machine: MachineId::new(1).unwrap(),
            contracts: None,
            conditions: &conditions,
            incoming: &incoming,
            outgoing: &outgoing,
            loop_headers: &[false, false],
            entry: 0,
        };
        let mut remaining = 1;
        assert_eq!(
            facts.possible_order(1, left, right, &mut remaining),
            ValueOrder::ANY
        );

        // A header's initial entry condition need not hold after a back edge.
        let initial = [vec![], vec![(0, 0)]];
        facts.incoming = &initial;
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
