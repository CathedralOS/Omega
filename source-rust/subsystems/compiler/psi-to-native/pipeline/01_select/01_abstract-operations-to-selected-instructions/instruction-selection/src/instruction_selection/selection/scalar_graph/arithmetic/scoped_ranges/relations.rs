//! Order facts between two immutable SSA values. Compare the same subjects
//! after substituting successor arguments. An unknown arrival, a loop header,
//! or a spent work budget cannot contribute a path-local proof.
use super::{ConditionDef, EdgeGuard, OutgoingEdge, visit_guard_comparisons};
use legalized_operations::LegalizedScalarComparison;
use operation_evidence::value_ranges::{ProvedValueRanges, ValueOrder};
use semantic_vocabulary::{MachineId, ValueId};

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
    pub(super) fn decisions(&self) -> Vec<(ValueId, bool)> {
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
        let mut arrivals: Option<ValueOrder> = None;
        for &(predecessor, edge) in &self.incoming[block] {
            let (_, bindings, guard) = &self.outgoing[predecessor][edge];
            let Some(budget) = remaining.checked_sub(1 + bindings.len()) else {
                return entry_order;
            };
            *remaining = budget;
            // Bindings are simultaneous. Never follow a second binding from
            // the argument of the first one on the same edge.
            let argument = |parameter| {
                bindings
                    .iter()
                    .find(|(bound, _)| *bound == parameter)
                    .map_or(parameter, |(_, argument)| *argument)
            };
            let source_left = argument(left);
            let source_right = argument(right);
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
        entry_order.intersect(arrivals.unwrap_or(ValueOrder::ANY))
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
