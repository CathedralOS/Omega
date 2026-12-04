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
mod tests;
