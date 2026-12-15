//! Normalize each reachable branch edge once. Both the relational search
//! and the interval fixed point read this same list of conditions. Values
//! are in predecessor space until the edge bindings are applied.

use super::{ConditionDef, LegalizedScalarComparison, ValueId};

#[derive(Clone, Default)]
pub(super) struct EdgeGuard {
    comparisons: std::ops::Range<usize>,
    outcomes: std::ops::Range<usize>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct GuardComparison {
    pub predicate: LegalizedScalarComparison,
    pub left: ValueId,
    pub right: ValueId,
    pub expected: bool,
    /// A normalized Boolean equality already supplies its operand's truth.
    /// Keep the relation for pair queries across simultaneous bindings.
    pub refine_operands: bool,
}

#[derive(Default)]
pub(super) struct GuardComparisons {
    rows: Vec<GuardComparison>,
    outcomes: Vec<(ValueId, bool)>,
}

impl GuardComparisons {
    pub(super) fn record(
        &mut self,
        condition: ValueId,
        expected: bool,
        definitions: &[(ValueId, ConditionDef)],
    ) -> EdgeGuard {
        let comparisons = self.rows.len();
        let outcomes = self.outcomes.len();
        self.append(condition, expected, definitions, 0);
        // Repeated terms can assert opposing values on an impossible edge.
        // A contradiction must never supply a usable consequence.
        let decisions = &mut self.outcomes[outcomes..];
        if decisions.len() > 1 {
            decisions.sort_unstable_by_key(|&(value, _)| value);
            if decisions
                .windows(2)
                .any(|pair| pair[0].0 == pair[1].0 && pair[0].1 != pair[1].1)
            {
                self.rows.truncate(comparisons);
                self.outcomes.truncate(outcomes);
                return EdgeGuard::default();
            }
        }
        EdgeGuard {
            comparisons: comparisons..self.rows.len(),
            outcomes: outcomes..self.outcomes.len(),
        }
    }

    pub(super) fn get(&self, guard: &EdgeGuard) -> &[GuardComparison] {
        &self.rows[guard.comparisons.clone()]
    }

    pub(super) fn outcomes(&self, guard: &EdgeGuard) -> &[(ValueId, bool)] {
        &self.outcomes[guard.outcomes.clone()]
    }

    // A true conjunction licenses both terms. A disjunction licenses them
    // only on its false edge. At the depth limit, retain no deeper facts.
    fn append(
        &mut self,
        condition: ValueId,
        expected: bool,
        definitions: &[(ValueId, ConditionDef)],
        depth: u8,
    ) {
        // The caller has already proved the Boolean outcome. The depth cap
        // limits further expansion, including for opaque Boolean inputs.
        self.outcomes.push((condition, expected));
        if depth >= 8 {
            return;
        }
        let Ok(index) = definitions.binary_search_by_key(&condition, |(value, _)| *value) else {
            return;
        };
        match definitions[index].1 {
            ConditionDef::BooleanEquality(guard) => {
                self.rows.push(GuardComparison {
                    predicate: LegalizedScalarComparison::Equal,
                    left: guard.operand,
                    right: guard.constant,
                    expected,
                    refine_operands: false,
                });
                self.append(
                    guard.operand,
                    expected ^ guard.invert,
                    definitions,
                    depth + 1,
                );
            }
            ConditionDef::Not(inner) => {
                self.append(inner, !expected, definitions, depth + 1);
            }
            ConditionDef::And(left, right) if expected => {
                self.append(left, true, definitions, depth + 1);
                self.append(right, true, definitions, depth + 1);
            }
            ConditionDef::Or(left, right) if !expected => {
                self.append(left, false, definitions, depth + 1);
                self.append(right, false, definitions, depth + 1);
            }
            ConditionDef::Compare {
                predicate,
                left,
                right,
                ..
            } => {
                self.rows.push(GuardComparison {
                    predicate,
                    left,
                    right,
                    expected,
                    refine_operands: true,
                });
            }
            ConditionDef::And(..) | ConditionDef::Or(..) => {}
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_the_proving_arm_receives_each_guard_consequence() {
        let [left, right, first, second, inverted, both, either, missing] =
            [1, 2, 3, 4, 5, 6, 7, 8].map(|index| ValueId::new(index).unwrap());
        let compare = |predicate| ConditionDef::Compare {
            block: 0,
            predicate,
            left,
            right,
        };
        let definitions = [
            (first, compare(LegalizedScalarComparison::LessThan)),
            (second, compare(LegalizedScalarComparison::Equal)),
            (inverted, ConditionDef::Not(second)),
            (both, ConditionDef::And(first, inverted)),
            (either, ConditionDef::Or(first, inverted)),
        ];
        let mut comparisons = GuardComparisons::default();
        let both_true = comparisons.record(both, true, &definitions);
        let both_false = comparisons.record(both, false, &definitions);
        let either_true = comparisons.record(either, true, &definitions);
        let either_false = comparisons.record(either, false, &definitions);
        let unknown = comparisons.record(missing, true, &definitions);
        assert_eq!(comparisons.outcomes(&unknown), &[(missing, true)]);
        assert_eq!(comparisons.outcomes(&both_false), &[(both, false)]);
        assert_eq!(comparisons.outcomes(&either_true), &[(either, true)]);
        for guard in [both_false, either_true, unknown, EdgeGuard::default()] {
            assert!(comparisons.get(&guard).is_empty());
        }
        for (guard, expected) in [(both_true, true), (either_false, false)] {
            let outcomes = comparisons.outcomes(&guard);
            assert!(outcomes.contains(&(first, expected)));
            assert!(outcomes.contains(&(second, !expected)));
            assert!(outcomes.contains(&(inverted, expected)));
            assert_eq!(
                comparisons.get(&guard),
                &[
                    GuardComparison {
                        predicate: LegalizedScalarComparison::LessThan,
                        left,
                        right,
                        expected,
                        refine_operands: true,
                    },
                    GuardComparison {
                        predicate: LegalizedScalarComparison::Equal,
                        left,
                        right,
                        expected: !expected,
                        refine_operands: true,
                    },
                ]
            );
        }
    }

    #[test]
    fn opposing_outcomes_do_not_publish_an_arbitrary_polarity() {
        let [flag, inverted, both] = [1, 2, 3].map(|number| ValueId::new(number).unwrap());
        let definitions = [
            (inverted, ConditionDef::Not(flag)),
            (both, ConditionDef::And(flag, inverted)),
        ];
        let mut facts = GuardComparisons::default();
        let known = facts.record(inverted, true, &definitions);
        let contradictory = facts.record(both, true, &definitions);
        assert!(facts.outcomes(&contradictory).is_empty());
        assert!(facts.outcomes(&known).contains(&(flag, false)));
    }

    #[test]
    fn a_guard_beyond_the_search_limit_does_not_supply_an_order() {
        let condition = ValueId::new(1).unwrap();
        let mut definitions = vec![(
            condition,
            ConditionDef::Compare {
                block: 0,
                predicate: LegalizedScalarComparison::LessThan,
                left: ValueId::new(10).unwrap(),
                right: ValueId::new(11).unwrap(),
            },
        )];
        for index in 2..=9 {
            definitions.push((
                ValueId::new(index).unwrap(),
                ConditionDef::Not(ValueId::new(index - 1).unwrap()),
            ));
        }
        let mut comparisons = GuardComparisons::default();
        let known = comparisons.record(ValueId::new(8).unwrap(), true, &definitions);
        let unknown = comparisons.record(ValueId::new(9).unwrap(), true, &definitions);
        assert_eq!(comparisons.get(&known).len(), 1);
        assert!(!comparisons.get(&known)[0].expected);
        assert!(comparisons.get(&unknown).is_empty());
    }
}
