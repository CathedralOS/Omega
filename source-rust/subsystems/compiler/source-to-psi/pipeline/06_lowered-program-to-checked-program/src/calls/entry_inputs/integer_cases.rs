//! Recognize exhaustive integer comparisons before inferring caller obligations.

use semantic_vocabulary::{IntegerSign, Proposition, ScalarTerm, ScalarType};

const LESS: u8 = 1;
const EQUAL: u8 = 2;
const GREATER: u8 = 4;
const ALL: u8 = LESS | EQUAL | GREATER;

type Operands<'a> = (&'a ScalarTerm, &'a ScalarTerm);

/// Remove exhaustive range partitions from an inferred clause, returning true
/// if the whole clause holds for every input. Partitions can be nested within
/// individual caller alternatives.
pub(super) fn omit_exhaustive(predicate: &mut Proposition) -> bool {
    let parts = match predicate {
        Proposition::Truth => return true,
        Proposition::Conjunction(parts) => {
            parts.retain_mut(|part| !omit_exhaustive(part));
            if parts.is_empty() {
                return true;
            }
            parts
        }
        Proposition::Disjunction(parts) => {
            if parts.iter_mut().any(omit_exhaustive) || exhaustive(parts) {
                return true;
            }
            parts
        }
        _ => return false,
    };
    if parts.len() == 1 {
        *predicate = parts.pop().expect("one remaining alternative or conjunct");
    }
    false
}

/// Every arm must be false for the disjunction to fail. Rule out the orders
/// that would make an arm true. If a conjunction has only one unknown part,
/// that part must be false too. Each new fact removes a possible order, so
/// there is no search over combinations of arms.
fn exhaustive(arms: &[Proposition]) -> bool {
    let mut orders = Orders::default();
    loop {
        orders.changed = false;
        if arms.iter().any(|arm| orders.require_false(arm)) {
            return true;
        }
        if !orders.changed {
            return false;
        }
    }
}

#[derive(Default)]
struct Orders<'a> {
    remaining: Vec<(Operands<'a>, u8)>,
    changed: bool,
}

impl<'a> Orders<'a> {
    /// True means the remaining orders cannot make this proposition false.
    fn require_false(&mut self, proposition: &'a Proposition) -> bool {
        match proposition {
            Proposition::Truth => true,
            Proposition::Disjunction(parts) => parts.iter().any(|part| self.require_false(part)),
            Proposition::Conjunction(parts) => {
                let mut unknown = None;
                for part in parts {
                    match self.truth(part) {
                        Some(false) => return false,
                        Some(true) => {}
                        None if unknown.is_some() => return false,
                        None => unknown = Some(part),
                    }
                }
                unknown.is_none_or(|part| self.require_false(part))
            }
            other => {
                let Some((operands, orders)) = self.comparison(other) else {
                    return false;
                };
                let position = self
                    .remaining
                    .binary_search_by_key(&operands, |item| item.0);
                let (index, previous) = match position {
                    Ok(index) => (index, self.remaining[index].1),
                    Err(index) => {
                        self.remaining.insert(index, (operands, ALL));
                        (index, ALL)
                    }
                };
                let remaining = previous & !orders;
                self.changed |= remaining != previous;
                self.remaining[index].1 = remaining;
                remaining == 0
            }
        }
    }

    fn truth(&self, proposition: &Proposition) -> Option<bool> {
        match proposition {
            Proposition::Truth => Some(true),
            Proposition::Falsehood => Some(false),
            Proposition::Disjunction(parts) | Proposition::Conjunction(parts) => {
                let decisive = matches!(proposition, Proposition::Disjunction(_));
                let mut complete = true;
                for part in parts {
                    match self.truth(part) {
                        Some(value) if value == decisive => return Some(value),
                        Some(_) => {}
                        None => complete = false,
                    }
                }
                complete.then_some(!decisive)
            }
            other => {
                let (operands, orders) = self.comparison(other)?;
                let position = self
                    .remaining
                    .binary_search_by_key(&operands, |item| item.0);
                let possible = position.map_or(ALL, |position| self.remaining[position].1);
                if possible & orders == 0 {
                    Some(false)
                } else if possible & !orders == 0 {
                    Some(true)
                } else {
                    None
                }
            }
        }
    }

    fn total(&self, term: &ScalarTerm) -> bool {
        match term {
            ScalarTerm::Value { .. }
            | semantic_vocabulary::scalar_integer_literal!()
            | ScalarTerm::IntegerField { .. }
            | ScalarTerm::Application { .. } => true,
            ScalarTerm::IntegerWiden {
                source_type,
                target_type,
                operand,
            } => {
                operand.scalar_type() == ScalarType::Integer(*source_type)
                    && source_type.can_widen_to(*target_type)
                    && self.total(operand)
            }
            ScalarTerm::ExactIntegerSubtract {
                scalar_type,
                left,
                right,
            } if !scalar_type.is_address()
                && scalar_type.sign() == IntegerSign::Unsigned
                && left.scalar_type() == ScalarType::Integer(*scalar_type)
                && right.scalar_type() == ScalarType::Integer(*scalar_type)
                && self.total(left)
                && self.total(right) =>
            {
                // If all earlier arms have failed, their comparisons can
                // already guarantee that this unsigned subtraction fits.
                let (pair, underflow) = if left <= right {
                    ((left.as_ref(), right.as_ref()), LESS)
                } else {
                    ((right.as_ref(), left.as_ref()), GREATER)
                };
                self.remaining
                    .binary_search_by_key(&pair, |entry| entry.0)
                    .is_ok_and(|position| self.remaining[position].1 & underflow == 0)
            }
            _ => false,
        }
    }

    fn comparison<'p>(&self, proposition: &'p Proposition) -> Option<(Operands<'p>, u8)> {
        let (left, right, forward, reversed) = match proposition {
            Proposition::Equal(left, right) => (left, right, EQUAL, EQUAL),
            Proposition::LessThan(left, right) => (left, right, LESS, GREATER),
            Proposition::LessOrEqual(left, right) => (left, right, LESS | EQUAL, GREATER | EQUAL),
            _ => return None,
        };
        let ScalarType::Integer(integer) = left.scalar_type() else {
            return None;
        };
        if integer.is_address() || right.scalar_type() != ScalarType::Integer(integer) {
            return None;
        }
        if !self.total(left) || !self.total(right) {
            return None;
        }
        Some(if left <= right {
            ((left, right), forward)
        } else {
            ((right, left), reversed)
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, ValueId};

    #[test]
    fn all_comparisons_in_a_short_circuit_partition_are_necessary() {
        let integer = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
        let scalar = ScalarType::Integer(integer);
        let first = ScalarTerm::value(ValueId::new(1).unwrap(), scalar);
        let second = ScalarTerm::value(ValueId::new(2).unwrap(), scalar);
        let zero = ScalarTerm::integer(integer, IntegerValue::Unsigned(0)).unwrap();
        let passed_first = Proposition::Equal(first.clone(), zero.clone());
        let mut arms = vec![
            Proposition::Conjunction(vec![
                passed_first.clone(),
                Proposition::Disjunction(vec![
                    Proposition::LessThan(second.clone(), zero.clone()),
                    Proposition::LessThan(zero.clone(), second.clone()),
                ]),
            ]),
            Proposition::LessThan(first.clone(), zero.clone()),
            Proposition::LessThan(zero.clone(), first),
        ];
        assert!(!exhaustive(&arms), "both bytes may be equal to zero");
        arms.push(Proposition::Conjunction(vec![
            passed_first,
            Proposition::Equal(zero, second),
        ]));
        assert!(exhaustive(&arms));
        arms.reverse();
        assert!(exhaustive(&arms), "arm order does not change coverage");
    }

    #[test]
    fn an_unsigned_difference_only_partitions_inputs_after_its_guard() {
        let byte = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
        let word = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let start = ScalarTerm::integer_widen(
            byte,
            word,
            ScalarTerm::value(ValueId::new(1).unwrap(), ScalarType::Integer(byte)),
        )
        .unwrap();
        let size = ScalarTerm::value(ValueId::new(2).unwrap(), ScalarType::Integer(word));
        let limit = ScalarTerm::integer(word, IntegerValue::Unsigned(16)).unwrap();
        let remaining =
            ScalarTerm::exact_integer_subtract(word, limit.clone(), start.clone()).unwrap();
        let fits = Proposition::LessOrEqual(size.clone(), remaining.clone());
        let too_large = Proposition::LessThan(remaining, size);
        assert!(
            !exhaustive(&[fits.clone(), too_large.clone()]),
            "16 - start may underflow"
        );
        let in_range = Proposition::LessOrEqual(start.clone(), limit.clone());
        let mut arms = vec![
            Proposition::LessThan(limit, start),
            Proposition::Conjunction(vec![in_range.clone(), fits]),
        ];
        assert!(
            !exhaustive(&arms),
            "an in-range start can still have an oversized span"
        );
        arms.push(Proposition::Conjunction(vec![in_range, too_large]));
        assert!(exhaustive(&arms));
    }
}
