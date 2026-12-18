// Evaluates repeated comparisons against the same private, unshared word by
// partitioning its integer domain at comparison thresholds rather than taking a cross product.

use super::{Observation, SpinCondition};
use crate::synchronization::Scalar;
use crate::synchronization::{progress::ScalarFact, spin::Operand};
use semantic_vocabulary::{IntegerValue, ScalarType};

type Test = (usize, SpinCondition, IntegerValue);

pub(super) struct StableWords<K> {
    keys: Vec<(K, ScalarType, Option<IntegerValue>)>, // Parallel to `tests`; groups comparisons by `(location, type, mask)`.
    // Keep evaluation in the order the observations occur in the body.
    tests: Vec<(ScalarType, Vec<Test>)>,
}

impl<K> Default for StableWords<K> {
    fn default() -> Self {
        Self {
            keys: Vec::new(),
            tests: Vec::new(),
        }
    }
}

impl<K: Eq> StableWords<K> {
    pub(super) fn is_empty(&self) -> bool {
        self.tests.is_empty()
    }

    pub(super) fn record(&mut self, home: K, node: usize, condition: SpinCondition) {
        let Some((ty, pivot)) = condition
            .comparison
            .pivot
            .literal()
            .and_then(|p| ScalarFact::Literal(p).known_integer())
        else {
            return;
        };
        // The same raw word can give different answers under different masks.
        // Partition the resulting integer for each distinct projection.
        let mask = match condition.comparison.mask {
            Some(Operand::Literal(Scalar::Integer { value, .. })) => Some(value),
            Some(_) => return,
            None => None,
        };
        let index = if let Some(existing) =
            self.keys
                .iter()
                .position(|(k, existing_ty, existing_mask)| {
                    *k == home && *existing_ty == ty && *existing_mask == mask
                }) {
            existing
        } else {
            self.keys.push((home, ty, mask));
            self.tests.push((ty, Vec::new()));
            self.tests.len() - 1
        };
        self.tests[index].1.push((node, condition, pivot));
    }

    /// Vary one storage location at a time, keeping all other unknowns
    /// unknown. The total number of partitions across all words is linear
    /// in the number of tests. Independent cells never form a cross product.
    pub(super) fn decide(
        self,
        answers: &mut [Observation],
        mut reduce: impl FnMut(&mut [Observation]) -> Observation,
    ) -> Option<Observation> {
        for (ty, tests) in self.tests {
            if tests.len() < 2 {
                continue;
            }
            let Some((minimum, maximum)) = bounds(ty) else {
                continue;
            };
            let mut points = Vec::with_capacity(1 + tests.len() * 2);
            points.push(minimum);
            for &(_, _, pivot) in &tests {
                points.push(pivot);
                if pivot < maximum
                    && let Some(next) = successor(pivot)
                {
                    points.push(next);
                }
            }
            if points.len() > 1 && points.windows(2).any(|pair| pair[0] >= pair[1]) {
                points.sort_unstable();
                points.dedup();
            }
            let mut uniform = None;
            for value in points {
                for &(node, test, pivot) in &tests {
                    answers[node] = Observation::Known(test.accepts(value.cmp(&pivot)));
                }
                let result = reduce(answers);
                if !matches!(result, Observation::Known(_))
                    || uniform.is_some_and(|prior| prior != result)
                {
                    uniform = None;
                    break;
                }
                uniform = Some(result);
            }
            if uniform.is_some() {
                return uniform;
            }
            for (node, _, _) in tests {
                answers[node] = Observation::Unproved;
            }
        }
        None
    }
}

fn bounds(ty: ScalarType) -> Option<(IntegerValue, IntegerValue)> {
    match ty {
        ScalarType::Boolean => Some((IntegerValue::Unsigned(0), IntegerValue::Unsigned(1))),
        ScalarType::Integer(integer) => Some((integer.minimum_value()?, integer.maximum_value()?)),
        _ => None,
    }
}

fn successor(value: IntegerValue) -> Option<IntegerValue> {
    match value {
        IntegerValue::Unsigned(n) => n.checked_add(1).map(IntegerValue::Unsigned),
        IntegerValue::Signed(n) => n.checked_add(1).map(IntegerValue::Signed),
    }
}
