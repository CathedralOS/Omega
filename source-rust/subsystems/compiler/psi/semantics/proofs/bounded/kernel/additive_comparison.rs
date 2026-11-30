//! Carry and borrow each retain one bit between adjacent positions in a fixed
//! word. Explore the reachable states from low bit to high bit. Input bits at
//! one position may vary independently of all earlier ones.
use semantic_vocabulary::{IntegerSign, IntegerType, Proposition, ScalarTerm, ValueId};

pub const MAX_GUARDED_WORD_INPUTS: usize = 6;
const MAX_STATE_BITS: usize = 10;
// The conclusion and at least one carry or borrow each need a state bit.
pub const MAX_GUARDED_WORD_GUARDS: usize = MAX_STATE_BITS - 2;
const MAX_TERMS: usize = 128;
const MAX_DEPTH: usize = 32;
const MAX_WORK: usize = 262_144;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Word {
    Atom(usize),
    Literal(usize),
    Add(usize, usize),
    Subtract(usize, usize),
}

#[derive(Clone, Copy)]
enum OrderingTest {
    Equal,
    Strict,
    NonStrict,
}

struct Comparison {
    left: usize,
    right: usize,
    bit: usize,
    test: OrderingTest,
}

struct Decision {
    carrier: IntegerType,
    terms: Vec<(Word, usize)>,
    atoms: Vec<ValueId>,
    literals: Vec<Vec<u8>>,
    visits: usize,
    state_bits: usize,
    comparisons: Vec<Comparison>,
}

impl Decision {
    fn state_bit(&mut self) -> Option<usize> {
        if self.state_bits >= MAX_STATE_BITS {
            return None;
        }
        let bit = 1 << self.state_bits;
        self.state_bits += 1;
        Some(bit)
    }

    fn term(&mut self, term: &ScalarTerm, depth: usize) -> Option<usize> {
        self.visits = self.visits.checked_sub(1)?;
        if depth > MAX_DEPTH || term.scalar_type().as_integer() != Some(self.carrier) {
            return None;
        }
        let expression = match term {
            ScalarTerm::Integer { .. } | ScalarTerm::WideInteger { .. } => {
                let (_, big) = term.integer_big()?;
                let bytes = self.carrier.to_twos_complement_le_bytes(&big)?;
                let slot = if let Some(index) = self.literals.iter().position(|b| *b == bytes) {
                    index
                } else {
                    let index = self.literals.len();
                    self.literals.push(bytes);
                    index
                };
                Word::Literal(slot)
            }
            ScalarTerm::Value { id, .. } => {
                let slot = if let Some(index) = self.atoms.iter().position(|value| value == id) {
                    index
                } else {
                    if self.atoms.len() >= MAX_GUARDED_WORD_INPUTS {
                        return None;
                    }
                    self.atoms.push(*id);
                    self.atoms.len() - 1
                };
                Word::Atom(1 << slot)
            }
            ScalarTerm::WrappingIntegerAdd { left, right, .. } => {
                Word::Add(self.term(left, depth + 1)?, self.term(right, depth + 1)?)
            }
            ScalarTerm::WrappingIntegerSubtract { left, right, .. } => {
                Word::Subtract(self.term(left, depth + 1)?, self.term(right, depth + 1)?)
            }
            _ => return None,
        };
        if let Some(index) = self.terms.iter().position(|(op, _)| *op == expression) {
            return Some(index);
        }
        let carry = match expression {
            Word::Add(..) | Word::Subtract(..) => self.state_bit()?,
            _ => 0,
        };
        let index = self.terms.len();
        self.terms.push((expression, carry));
        Some(index)
    }

    fn compare(&mut self, proposition: &Proposition) -> Option<usize> {
        let (test, left, right) = match proposition {
            Proposition::Equal(l, r) => (OrderingTest::Equal, l, r),
            Proposition::LessThan(l, r) => (OrderingTest::Strict, l, r),
            Proposition::LessOrEqual(l, r) => (OrderingTest::NonStrict, l, r),
            _ => return None,
        };
        let (left, right) = (self.term(left, 0)?, self.term(right, 0)?);
        let bit = self.state_bit()?;
        self.comparisons.push(Comparison {
            left,
            right,
            bit,
            test,
        });
        Some(bit)
    }

    fn step(
        &self,
        pos: u16,
        sign_bit: bool,
        row: usize,
        before: usize,
        values: &mut Vec<bool>,
    ) -> usize {
        values.clear();
        let mut after = 0;
        for &(op, carry) in &self.terms {
            let value = match op {
                Word::Literal(slot) => {
                    let bytes = &self.literals[slot];
                    let byte = bytes.get(usize::from(pos / 8)).copied().unwrap_or(0);
                    (byte >> (pos % 8)) & 1 != 0
                }
                Word::Atom(bit) => row & bit != 0,
                Word::Add(left, right) | Word::Subtract(left, right) => {
                    let (a, b, c) = (values[left], values[right], before & carry != 0);
                    let carry_input = if matches!(op, Word::Add(..)) { a } else { !a };
                    if (carry_input && b) || ((carry_input ^ b) && c) {
                        after |= carry;
                    }
                    a ^ b ^ c
                }
            };
            values.push(value);
        }
        for cmp in &self.comparisons {
            let (a, b) = (values[cmp.left] ^ sign_bit, values[cmp.right] ^ sign_bit);
            let previous = before & cmp.bit != 0;
            let yes = match cmp.test {
                OrderingTest::Equal => previous && a == b,
                OrderingTest::Strict | OrderingTest::NonStrict => {
                    if a == b {
                        previous
                    } else {
                        b
                    }
                }
            };
            if yes {
                after |= cmp.bit;
            }
        }
        after
    }
}

// A premise is explicit evidence in the enclosing proof. Accept the
// implication only when every final state satisfying all premises also
// satisfies its conclusion.
pub(super) fn establishes(proposition: &Proposition) -> Option<bool> {
    let Proposition::Implication {
        premise,
        conclusion,
    } = proposition
    else {
        return None;
    };
    let (Proposition::LessOrEqual(left, _) | Proposition::LessThan(left, _)) = conclusion.as_ref()
    else {
        return None;
    };
    let carrier = left.scalar_type().as_integer()?;
    let width = carrier.bits()?;
    if carrier.is_address() {
        return None;
    }
    let mut decision = Decision {
        carrier,
        terms: vec![],
        atoms: vec![],
        literals: vec![],
        visits: MAX_TERMS,
        state_bits: 0,
        comparisons: vec![],
    };
    let goal = decision.compare(conclusion)?;
    if !decision
        .terms
        .iter()
        .any(|(op, _)| matches!(op, Word::Add(..) | Word::Subtract(..)))
    {
        return None;
    }
    let mut required = 0;
    match premise.as_ref() {
        Proposition::Conjunction(ps) => {
            if ps.is_empty() || ps.len() > MAX_GUARDED_WORD_GUARDS {
                return None;
            }
            for p in ps {
                required |= decision.compare(p)?;
            }
        }
        p => required = decision.compare(p)?,
    }
    let initial = decision
        .comparisons
        .iter()
        .filter(|c| !matches!(c.test, OrderingTest::Strict))
        .fold(0, |state, c| state | c.bit);
    let states = 1usize << decision.state_bits;
    let rows = 1usize << decision.atoms.len();
    let step_cost = rows * (decision.terms.len() + decision.comparisons.len());
    let mut budget = MAX_WORK;
    let mut current = vec![initial];
    let mut next = Vec::new();
    let mut seen = vec![false; states];
    let mut values = Vec::with_capacity(decision.terms.len());
    for pos in 0..width {
        let sign_bit = pos + 1 == width && carrier.sign() == IntegerSign::Signed;
        next.clear();
        for &before in &current {
            budget = budget.checked_sub(step_cost)?;
            for row in 0..rows {
                let after = decision.step(pos, sign_bit, row, before, &mut values);
                if !seen[after] {
                    seen[after] = true;
                    next.push(after);
                }
            }
        }
        for &state in &next {
            seen[state] = false;
        }
        std::mem::swap(&mut current, &mut next);
    }
    Some(
        current
            .iter()
            .all(|&s| s & required != required || s & goal != 0),
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{PrimitiveJudgment, decide_primitive};
    use semantic_vocabulary::{PropositionContext, ScalarType};

    fn variable(ty: IntegerType, n: u64) -> ScalarTerm {
        ScalarTerm::value(ValueId::new(n).unwrap(), ScalarType::Integer(ty))
    }

    #[test]
    fn decision_matches_exhaustive_signed_and_unsigned_words() {
        // Evaluate full integers directly as a separate reference. Every pair of
        // eight-bit inputs occurs, including signed endpoints and wraparound.
        for sign in [IntegerSign::Signed, IntegerSign::Unsigned] {
            let ty = IntegerType::new(sign, 8).unwrap();
            let x = variable(ty, 1);
            let y = variable(ty, 2);
            let zero = ScalarTerm::integer(ty, ty.zero()).unwrap();
            let sub = ScalarTerm::wrapping_integer_subtract(ty, x.clone(), y.clone()).unwrap();
            let sum = ScalarTerm::wrapping_integer_add(ty, sub.clone(), y.clone()).unwrap();
            let terms = [zero, x, y, sub, sum];
            let guards = [(0, 2, false), (0, 2, true), (2, 1, false), (2, 1, true)];
            let goals = [
                (3, 1, false),
                (3, 1, true),
                (0, 3, false),
                (4, 1, false),
                (1, 4, true),
            ];
            let relation = |(a, b, strict): (usize, usize, bool)| {
                if strict {
                    Proposition::LessThan(terms[a].clone(), terms[b].clone())
                } else {
                    Proposition::LessOrEqual(terms[a].clone(), terms[b].clone())
                }
            };
            let numeric = |word: u8| {
                if sign == IntegerSign::Signed {
                    i16::from(word as i8)
                } else {
                    i16::from(word)
                }
            };
            let mut expected = [[true; 5]; 16];
            for x in u8::MIN..=u8::MAX {
                for y in u8::MIN..=u8::MAX {
                    let sub = x.wrapping_sub(y);
                    let values = [0, x, y, sub, sub.wrapping_add(y)].map(numeric);
                    let holds = |(a, b, strict): (usize, usize, bool)| {
                        if strict {
                            values[a] < values[b]
                        } else {
                            values[a] <= values[b]
                        }
                    };
                    let valid = guards
                        .iter()
                        .enumerate()
                        .fold(0, |mask, (i, g)| mask | (usize::from(holds(*g)) << i));
                    for (mask, outcomes) in expected.iter_mut().enumerate().skip(1) {
                        if mask & valid == mask {
                            for (outcome, goal) in outcomes.iter_mut().zip(goals) {
                                *outcome &= holds(goal);
                            }
                        }
                    }
                }
            }
            let context = PropositionContext::from_value_types(
                (1..=2).map(|n| (ValueId::new(n).unwrap(), ScalarType::Integer(ty))),
            )
            .unwrap();
            for (mask, outcomes) in expected.iter().enumerate().skip(1) {
                let premises: Vec<_> = guards
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| mask & (1 << i) != 0)
                    .map(|(_, g)| relation(*g))
                    .collect();
                let premise = match premises.as_slice() {
                    [one] => one.clone(),
                    _ => Proposition::Conjunction(premises),
                };
                for (expected, goal) in outcomes.iter().zip(goals) {
                    let proposition = Proposition::Implication {
                        premise: Box::new(premise.clone()),
                        conclusion: Box::new(relation(goal)),
                    };
                    context.validate(&proposition).unwrap();
                    assert_eq!(
                        decide_primitive(
                            &context,
                            &proposition,
                            PrimitiveJudgment::ClosedIntegerRelation
                        )
                        .is_ok(),
                        *expected,
                        "{sign:?} {mask} {goal:?}"
                    );
                }
            }
        }
    }

    #[test]
    fn unsupported_carriers_and_resource_limits_establish_nothing() {
        let ty = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
        let x = variable(ty, 1);
        let mut expression = x.clone();
        for n in 2..=8 {
            expression = ScalarTerm::wrapping_integer_add(ty, expression, variable(ty, n)).unwrap();
        }
        let reflexive = Proposition::LessOrEqual(expression.clone(), expression);
        let implication = |premise, conclusion| Proposition::Implication {
            premise: Box::new(premise),
            conclusion: Box::new(conclusion),
        };
        assert_eq!(
            establishes(&implication(
                Proposition::Equal(x.clone(), x.clone()),
                reflexive
            )),
            None
        );
        // Six inputs fit the structural limits. A 128-bit connected chain has
        // enough distinct live order states to exhaust the transition budget.
        let wide = IntegerType::new(IntegerSign::Unsigned, 128).unwrap();
        let chain = (1..6)
            .map(|n| Proposition::LessOrEqual(variable(wide, n), variable(wide, n + 1)))
            .collect();
        let total =
            ScalarTerm::wrapping_integer_add(wide, variable(wide, 1), variable(wide, 6)).unwrap();
        let goal = Proposition::LessOrEqual(total.clone(), total);
        assert_eq!(
            establishes(&implication(Proposition::Conjunction(chain), goal)),
            None
        );
        let wrong = variable(IntegerType::new(IntegerSign::Signed, 8).unwrap(), 1);
        let sum = ScalarTerm::wrapping_integer_add(ty, x.clone(), x.clone()).unwrap();
        assert_eq!(
            establishes(&implication(
                Proposition::Equal(x.clone(), wrong),
                Proposition::LessOrEqual(sum.clone(), sum)
            )),
            None
        );
    }
}
