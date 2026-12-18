// Represents typed scalar comparison predicates (`ScalarTest`) parameterized as
// `Selector` (formal operands) or `Assumption` (actual `ScalarFact`s) for branch narrowing.

use super::ScalarFact;
use super::comparison::Evidence;
use crate::synchronization::Scalar;
use crate::synchronization::spin::{CellUpdate, Comparison, Operand, SpinCondition};
use semantic_vocabulary::{Proposition, ScalarType, ValueId};
use std::cmp::Ordering;
use terminal_psi::OperationKind;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::storage::synchronization) struct ScalarTest<T> {
    left: T,
    right: T,
    order: Ordering, // Target relation (`Less`, `Equal`, or `Greater`) between `left` and `right`.
    positive: bool,  // When false, negates the relation (e.g., `Greater` + `false` means `<=`).
}

pub(in crate::storage::synchronization) type Selector = ScalarTest<Operand>;
pub(in crate::storage::synchronization) type Assumption = ScalarTest<ScalarFact>;

impl<T: Copy> ScalarTest<T> {
    pub(in crate::storage::synchronization) fn map<U>(
        self,
        mut bind: impl FnMut(T) -> Option<U>,
    ) -> Option<ScalarTest<U>> {
        Some(ScalarTest {
            left: bind(self.left)?,
            right: bind(self.right)?,
            order: self.order,
            positive: self.positive,
        })
    }

    pub(in crate::storage::synchronization) fn selected(mut self, answer: bool) -> Self {
        self.positive = self.positive == answer;
        self
    }

    pub(in crate::storage::synchronization) fn equals(left: T, right: T) -> Self {
        Self {
            left,
            right,
            order: Ordering::Equal,
            positive: true,
        }
    }
}

impl Selector {
    pub(in crate::storage::synchronization) fn canonical(mut self) -> (Self, bool) {
        let inverted = !self.positive;
        self.positive = true;
        let reverse = match (self.left, self.right) {
            (Operand::Literal(_), Operand::Parameter { .. }) => true,
            (
                Operand::Parameter { position: left, .. },
                Operand::Parameter {
                    position: right, ..
                },
            ) => left > right,
            _ => false,
        };
        if reverse {
            std::mem::swap(&mut self.left, &mut self.right);
            self.order = self.order.reverse();
        }
        (self, inverted)
    }

    pub(in crate::storage::synchronization) fn map_operands(
        &mut self,
        apply: &mut impl FnMut(Operand) -> Option<Operand>,
    ) -> Option<()> {
        *self = self.map(apply)?;
        Some(())
    }

    pub(in crate::storage::synchronization) fn actual_inputs(
        self,
        scalar: &impl Fn(usize) -> Option<ScalarFact>,
    ) -> Option<Assumption> {
        self.map(|operand| operand.binding(scalar))
    }

    pub(in crate::storage::synchronization) fn answer(
        self,
        scalar: &impl Fn(usize) -> Option<ScalarFact>,
        requirements: &Evidence<'_>,
    ) -> Option<bool> {
        if self.left == self.right {
            return Some((self.order == Ordering::Equal) == self.positive);
        }
        self.actual_inputs(scalar)?.answer(requirements)
    }
}

impl Assumption {
    pub(in crate::storage::synchronization) fn boolean(value: ScalarFact) -> Option<Self> {
        (value.ty() == ScalarType::Boolean).then_some(Self::equals(
            value,
            ScalarFact::Literal(Scalar::Boolean(true)),
        ))
    }

    pub(in crate::storage::synchronization) fn of_operation(
        kind: &OperationKind,
        value: impl Fn(&ValueId) -> Option<ScalarFact>,
        predicate: impl Fn(&ValueId) -> Option<Self>,
    ) -> Option<Self> {
        let boolean_test = |id| predicate(id).or_else(|| Self::boolean(value(id)?));
        match kind {
            OperationKind::BooleanNot { operand } => {
                return boolean_test(operand).map(|test| test.selected(false));
            }
            OperationKind::BooleanEqual { left, right } => {
                // A boolean match compares its subject with the arm literal.
                // The result still tests the predicate that produced the subject.
                for (subject, literal) in [(left, right), (right, left)] {
                    if let Some(ScalarFact::Literal(Scalar::Boolean(expected))) = value(literal)
                        && let Some(test) = boolean_test(subject)
                    {
                        return Some(test.selected(expected));
                    }
                }
            }
            _ => {}
        }
        let (left, right, order, positive) = Comparison::operands(kind)?;
        Some(Self {
            left: value(&left)?,
            right: value(&right)?,
            order,
            positive,
        })
    }

    pub(in crate::storage::synchronization) fn known_answer(&self) -> Option<bool> {
        super::comparison::from_values(self.left, self.right, self.order, self.positive)
    }

    pub(super) fn permits(&self, left: ScalarFact, right: ScalarFact, candidate: Ordering) -> bool {
        let actual = if self.left == left && self.right == right {
            candidate
        } else if self.left == right && self.right == left {
            candidate.reverse()
        } else {
            return true;
        };
        (actual == self.order) == self.positive
    }

    pub(in crate::storage::synchronization) fn mentions(self, fact: ScalarFact) -> bool {
        self.left == fact || self.right == fact
    }

    pub(in crate::storage::synchronization) fn awaits_provider(self) -> bool {
        self.left.awaits_provider() || self.right.awaits_provider()
    }

    pub(in crate::storage::synchronization) fn proposition(self) -> Option<Proposition> {
        let (left, right) = (self.left.term()?, self.right.term()?);
        Some(match (self.order, self.positive) {
            (Ordering::Equal, true) => Proposition::Equal(left, right),
            (Ordering::Equal, false) => Proposition::Implication {
                premise: Box::new(Proposition::Equal(left, right)),
                conclusion: Box::new(Proposition::Falsehood),
            },
            (Ordering::Less, true) => Proposition::LessThan(left, right),
            (Ordering::Less, false) => Proposition::LessOrEqual(right, left),
            (Ordering::Greater, true) => Proposition::LessThan(right, left),
            (Ordering::Greater, false) => Proposition::LessOrEqual(left, right),
        })
    }

    fn answer(self, requirements: &Evidence<'_>) -> Option<bool> {
        if self.left == self.right {
            return Some((self.order == Ordering::Equal) == self.positive);
        }
        let (left, pivot, order) = if matches!(self.left, ScalarFact::Literal(_)) {
            (self.right, self.left, self.order.reverse())
        } else {
            (self.left, self.right, self.order)
        };
        let ScalarFact::Literal(pivot) = pivot else {
            return super::comparison::decided(left, pivot, order, self.positive, requirements);
        };
        let mut test = SpinCondition {
            comparison: Comparison {
                pivot: Operand::Literal(pivot),
                order,
                mask: None,
            },
            positive: self.positive,
        };
        let impossible = |test: SpinCondition| {
            test.failure(Some(left), None, Some(CellUpdate::Observe), requirements)
                .is_none()
        };
        if impossible(test) {
            return Some(false);
        }
        test.positive = !test.positive;
        impossible(test).then_some(true)
    }
}
