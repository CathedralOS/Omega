// Bit-serial reachability decider for guarded wrapping-addition and
// wrapping-subtraction order implications on a single fixed-width non-address
// integer carrier.
//
// Each wrapping `+` or `-` retains one carry/borrow bit between adjacent bit
// positions, and each comparison (`==`, `<`, `<=`) retains one running order
// bit. We compile the premise guards and conclusion into a deduplicated DAG of
// `Word` terms, allocate at most `MAX_STATE_BITS` (10) bits in a `u16` state,
// and sweep from bit `0` to `width - 1` exploring every reachable state across
// all `2^atoms` input-bit combinations at each position. On the most
// significant bit of a signed carrier, XORing both comparison operands by
// `sign_bit` turns signed two's-complement order into unsigned order. After
// bit `width - 1`, the implication holds iff every reachable state satisfying
// all `required` premise bits also sets the `goal` bit.

// Scope boundary: decides only implications whose conclusion is `<` or `<=`
// involving at least one wrapping add/subtract on a fixed-width non-address
// carrier, bounded to `MAX_GUARDED_WORD_INPUTS` (6) variables,
// `MAX_STATE_BITS` (10) total carry/comparison bits, `MAX_TERMS` (128),
// `MAX_DEPTH` (32), and `MAX_WORK` (262,144) transitions. Returns `None`
// whenever a term falls outside this fragment or exhausts the budget.

// Provenance: unit tests live in `tests.rs`, including an exhaustive 8-bit
// signed/unsigned reference check and wide-carrier (up to 4096-bit) tests.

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
    left: usize,        // Index into `Decision::terms` for the left operand.
    right: usize,       // Index into `Decision::terms` for the right operand.
    bit: usize,         // Single-bit mask in the `u16` automaton state tracking this relation.
    test: OrderingTest, // Equality, strict `<`, or non-strict `<=`.
}

struct Decision {
    carrier: IntegerType, // Shared fixed-width non-address integer carrier for every term.
    literal_stride: usize, // Bytes per literal row (`ceil(width / 8)`), little-endian two's complement.
    terms: Vec<(Word, usize)>, // Deduplicated topological term list paired with its carry-bit mask (0 for non-adders).
    atoms: Vec<ValueId>,       // Distinct input variables (at most `MAX_GUARDED_WORD_INPUTS`).
    literals: Vec<u8>, // Flat table of `literal_count * literal_stride` two's-complement bytes.
    literal_count: usize, // Number of deduplicated literal rows in `literals`.
    visits: usize,     // Remaining term-visit budget (starts at `MAX_TERMS`).
    state_bits: usize, // Next free bit index in the `u16` state (`<= MAX_STATE_BITS`).
    comparisons: Vec<Comparison>, // Goal comparison followed by all premise guard comparisons.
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
                let stride = self.literal_stride;
                let existing = (0..self.literal_count).find(|&slot| {
                    let row = &self.literals[slot * stride..(slot + 1) * stride];
                    let copy_len = bytes.len().min(stride);
                    row[..copy_len] == bytes[..copy_len] && row[copy_len..].iter().all(|&b| b == 0)
                });
                let slot = if let Some(index) = existing {
                    index
                } else {
                    let index = self.literal_count;
                    let base = self.literals.len();
                    self.literals.resize(base + stride, 0);
                    let copy_len = bytes.len().min(stride);
                    self.literals[base..base + copy_len].copy_from_slice(&bytes[..copy_len]);
                    self.literal_count += 1;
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
            ScalarTerm::DeclarationApplication { .. }
            | ScalarTerm::Application { .. }
            | ScalarTerm::StructuralRead { .. }
            | ScalarTerm::IeeeFloatLiteral(_)
            | ScalarTerm::BooleanField { .. }
            | ScalarTerm::IntegerField { .. }
            | ScalarTerm::IeeeFloatField { .. }
            | ScalarTerm::ViewExtent { .. }
            | ScalarTerm::Boolean(_)
            | ScalarTerm::BooleanNot { .. }
            | ScalarTerm::BooleanEqual { .. }
            | ScalarTerm::IntegerEqual { .. }
            | ScalarTerm::IntegerLessThan { .. }
            | ScalarTerm::IntegerLessOrEqual { .. }
            | ScalarTerm::IntegerBitwiseAnd { .. }
            | ScalarTerm::IntegerBitwiseNot { .. }
            | ScalarTerm::IntegerWiden { .. }
            | ScalarTerm::IntegerExactCast { .. }
            | ScalarTerm::IntegerBitwiseOr { .. }
            | ScalarTerm::IntegerBitwiseXor { .. }
            | ScalarTerm::WrappingIntegerShiftLeft { .. }
            | ScalarTerm::WrappingIntegerShiftRight { .. }
            | ScalarTerm::ExactIntegerShiftLeft { .. }
            | ScalarTerm::ExactIntegerShiftRight { .. }
            | ScalarTerm::ExactIntegerAdd { .. }
            | ScalarTerm::ExactIntegerSubtract { .. }
            | ScalarTerm::ExactIntegerMultiply { .. }
            | ScalarTerm::ExactIntegerDivide { .. }
            | ScalarTerm::ExactIntegerRemainder { .. }
            | ScalarTerm::WrappingIntegerDivide { .. }
            | ScalarTerm::WrappingIntegerRemainder { .. }
            | ScalarTerm::SaturatingIntegerDivide { .. }
            | ScalarTerm::SaturatingIntegerRemainder { .. }
            | ScalarTerm::SaturatingIntegerAdd { .. }
            | ScalarTerm::SaturatingIntegerSubtract { .. }
            | ScalarTerm::WrappingIntegerMultiply { .. }
            | ScalarTerm::SaturatingIntegerMultiply { .. }
            | ScalarTerm::ByteSequencePredicate { .. }
            | ScalarTerm::IeeeFloatBits { .. } => return None,
        };
        if let Some(index) = self.terms.iter().position(|(op, _)| *op == expression) {
            return Some(index);
        }
        let carry = match expression {
            Word::Add(..) | Word::Subtract(..) => self.state_bit()?,
            Word::Atom(_) | Word::Literal(_) => 0,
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
            Proposition::Truth
            | Proposition::Falsehood
            | Proposition::Atom(_)
            | Proposition::CpuSupports(_)
            | Proposition::IntegerMathEqual(..)
            | Proposition::IntegerMathLessThan(..)
            | Proposition::IntegerMathLessOrEqual(..)
            | Proposition::IeeeFloatComparison { .. }
            | Proposition::ScalarIeeeFloatComparison { .. }
            | Proposition::StructuralCaseMembership { .. }
            | Proposition::Conjunction(_)
            | Proposition::Disjunction(_)
            | Proposition::Implication { .. }
            | Proposition::ContentConservation(_)
            | Proposition::FloatIntegerConversion(_)
            | Proposition::IeeeFloatIntegerExact { .. }
            | Proposition::IntegerIeeeFloatExact { .. }
            | Proposition::DeclarationIdentity(_)
            | Proposition::IsMere(_)
            | Proposition::Squash(_)
            | Proposition::Boxed(_)
            | Proposition::Universal { .. }
            | Proposition::PortWritten { .. }
            | Proposition::ModelSpecificWritten { .. } => return None,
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

    fn literal_bits_at(&self, byte_index: usize, bit_offset: u8) -> u128 {
        let mut mask = 0u128;
        if byte_index < self.literal_stride {
            for slot in 0..self.literal_count {
                let byte = self.literals[slot * self.literal_stride + byte_index];
                if (byte >> bit_offset) & 1 != 0 {
                    mask |= 1u128 << slot;
                }
            }
        }
        mask
    }

    fn step(
        &self,
        literal_bits: u128,
        sign_bit: bool,
        row: usize,
        before: u16,
        values: &mut [bool; MAX_TERMS],
    ) -> u16 {
        let mut after = 0u16;
        for (index, &(op, carry)) in self.terms.iter().enumerate() {
            let value = match op {
                Word::Literal(slot) => (literal_bits >> slot) & 1 != 0,
                Word::Atom(bit) => row & bit != 0,
                Word::Add(left, right) | Word::Subtract(left, right) => {
                    let (a, b, c) = (values[left], values[right], before & (carry as u16) != 0);
                    let carry_input = if matches!(op, Word::Add(..)) { a } else { !a };
                    if (carry_input && b) || ((carry_input ^ b) && c) {
                        after |= carry as u16;
                    }
                    a ^ b ^ c
                }
            };
            values[index] = value;
        }
        for cmp in &self.comparisons {
            let (a, b) = (values[cmp.left] ^ sign_bit, values[cmp.right] ^ sign_bit);
            let cmp_bit = cmp.bit as u16;
            let previous = before & cmp_bit != 0;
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
                after |= cmp_bit;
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
        literal_stride: usize::from(width).div_ceil(8),
        terms: vec![],
        atoms: vec![],
        literals: vec![],
        literal_count: 0,
        visits: MAX_TERMS,
        state_bits: 0,
        comparisons: vec![],
    };
    let goal = decision.compare(conclusion)? as u16;
    if !decision
        .terms
        .iter()
        .any(|(op, _)| matches!(op, Word::Add(..) | Word::Subtract(..)))
    {
        return None;
    }
    let mut required = 0u16;
    match premise.as_ref() {
        Proposition::Conjunction(ps) => {
            if ps.is_empty() || ps.len() > MAX_GUARDED_WORD_GUARDS {
                return None;
            }
            for p in ps {
                required |= decision.compare(p)? as u16;
            }
        }
        p @ Proposition::Truth
        | p @ Proposition::Falsehood
        | p @ Proposition::Atom(_)
        | p @ Proposition::CpuSupports(_)
        | p @ Proposition::Equal(..)
        | p @ Proposition::LessThan(..)
        | p @ Proposition::LessOrEqual(..)
        | p @ Proposition::IntegerMathEqual(..)
        | p @ Proposition::IntegerMathLessThan(..)
        | p @ Proposition::IntegerMathLessOrEqual(..)
        | p @ Proposition::IeeeFloatComparison { .. }
        | p @ Proposition::ScalarIeeeFloatComparison { .. }
        | p @ Proposition::StructuralCaseMembership { .. }
        | p @ Proposition::Disjunction(_)
        | p @ Proposition::Implication { .. }
        | p @ Proposition::ContentConservation(_)
        | p @ Proposition::FloatIntegerConversion(_)
        | p @ Proposition::IeeeFloatIntegerExact { .. }
        | p @ Proposition::IntegerIeeeFloatExact { .. }
        | p @ Proposition::DeclarationIdentity(_)
        | p @ Proposition::IsMere(_)
        | p @ Proposition::Squash(_)
        | p @ Proposition::Boxed(_)
        | p @ Proposition::Universal { .. }
        | p @ Proposition::PortWritten { .. }
        | p @ Proposition::ModelSpecificWritten { .. } => required = decision.compare(p)? as u16,
    }
    // Before bit 0, two empty bit-prefixes are equal (`==` and `<=` hold, `<`
    // does not) and all carry/borrow inputs are 0.
    let initial = decision
        .comparisons
        .iter()
        .filter(|c| !matches!(c.test, OrderingTest::Strict))
        .fold(0u16, |state, c| state | (c.bit as u16));
    let rows = 1usize << decision.atoms.len();
    let step_cost = rows * (decision.terms.len() + decision.comparisons.len());
    let mut budget = MAX_WORK;
    let mut current: Vec<u16> = vec![initial];
    let mut next: Vec<u16> = Vec::new();
    let mut seen = [0u64; (1usize << MAX_STATE_BITS) / 64];
    let mut values = [false; MAX_TERMS];
    for pos in 0..width {
        let sign_bit = pos + 1 == width && carrier.sign() == IntegerSign::Signed;
        let byte_index = usize::from(pos / 8);
        let bit_offset = (pos % 8) as u8;
        let literal_bits = decision.literal_bits_at(byte_index, bit_offset);
        next.clear();
        for &before in &current {
            budget = budget.checked_sub(step_cost)?;
            for row in 0..rows {
                let after = decision.step(literal_bits, sign_bit, row, before, &mut values);
                let word = usize::from(after) >> 6;
                let mask = 1u64 << (after & 63);
                if seen[word] & mask == 0 {
                    seen[word] |= mask;
                    next.push(after);
                }
            }
        }
        for &state in &next {
            seen[usize::from(state) >> 6] = 0;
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
