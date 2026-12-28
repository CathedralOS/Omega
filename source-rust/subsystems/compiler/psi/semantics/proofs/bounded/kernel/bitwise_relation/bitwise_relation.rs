// Pointwise bit-parallel decider for equalities and order relations (`==`, `<`,
// `<=`) involving bitwise NOT, AND, OR, and XOR on a single fixed-width
// non-address integer carrier.
//
// Because each bit of a pointwise bitwise expression depends only on the input
// bits at that same position, we compile both sides into a flat `tape` of
// `Word` ops over deduplicated opaque `atoms` and 64-bit little-endian literal
// limbs, then evaluate all 64 bit positions of a limb simultaneously across
// every `2^atoms` Boolean truth-table row. We sweep from the most significant
// 64-bit limb down so ordered comparisons settle at the highest differing bit
// (XORing the top limb's sign bit on signed carriers), tracking bitmasks
// `may_be_greater` (any row has `lhs > rhs` at that bit) and `must_be_less`
// (every row has `lhs < rhs` at that bit).

// Scope boundary: decides only unconditional `==`, `<`, `<=` where at least one
// side has a top-level pointwise bitwise operator on a fixed-width non-address
// carrier, under `MAXIMUM_DEPTH` (128), `MAXIMUM_NODES` (8,192), and
// `MAXIMUM_EVALUATIONS` (262,144). Non-bitwise subterms are treated as opaque
// atoms (equal only when structurally identical); shifts and arithmetic
// carry-dependent relations are outside this module.

// Provenance: unit tests live in `tests.rs`.

use crate::integer_rules::closed_integer::ClosedIntegerEvaluationError;
use semantic_vocabulary::{IntegerSign, IntegerType, Proposition, ScalarTerm, ScalarType};

use ClosedIntegerEvaluationError::ResourceLimitExceeded;

#[derive(Clone, Copy)]
enum Word {
    Atom(usize),
    Constant(usize),
    Not(usize),
    And(usize, usize),
    Or(usize, usize),
    Xor(usize, usize),
}

const MAXIMUM_DEPTH: usize = 128;
const MAXIMUM_NODES: usize = 8192;
const MAXIMUM_EVALUATIONS: usize = 262_144;

pub(super) fn establishes(goal: &Proposition) -> Result<bool, ClosedIntegerEvaluationError> {
    let semantic_vocabulary::ordered_comparison_operands!(left, right) = goal else {
        return Ok(false);
    };
    let Some(carrier) = left.scalar_type().as_integer() else {
        return Ok(false);
    };
    let Some(bits) = carrier.bits() else {
        return Ok(false);
    };
    if carrier.is_address()
        || right.scalar_type() != left.scalar_type()
        || !(pointwise(left) || pointwise(right))
    {
        return Ok(false);
    }
    // This also bounds structural comparisons and constant evaluation inside
    // opaque atoms. Those terms need no algebraic interpretation here.
    let mut remaining = MAXIMUM_NODES;
    let mut children = Vec::new();
    limit(left, 0, &mut remaining, &mut children)?;
    limit(right, 0, &mut remaining, &mut children)?;

    let limbs = usize::from(bits).div_ceil(64);
    let mut atoms = Vec::new();
    let mut constants: Vec<u64> = Vec::new();
    let mut tape = Vec::new();
    let Some(left) = compile(left, carrier, limbs, &mut atoms, &mut constants, &mut tape)? else {
        return Ok(false);
    };
    let Some(right) = compile(right, carrier, limbs, &mut atoms, &mut constants, &mut tape)? else {
        return Ok(false);
    };
    let rows = 1usize
        .checked_shl(atoms.len().try_into().map_err(|_| ResourceLimitExceeded)?)
        .ok_or(ResourceLimitExceeded)?;
    if rows.saturating_mul(limbs) > MAXIMUM_EVALUATIONS / tape.len() {
        return Err(ResourceLimitExceeded);
    }
    let equality = matches!(goal, Proposition::Equal(..));
    let strict = matches!(goal, Proposition::LessThan(..));
    let mut values: Vec<u64> = vec![0u64; tape.len()];
    // Evaluate from the most significant 64-bit limb down so ordered
    // comparisons settle at the highest differing bit across arbitrary widths.
    let mut ordered_outcome = std::cmp::Ordering::Equal;
    for limb in (0..limbs).rev() {
        let top_limb = limb + 1 == limbs;
        let limb_bits = if top_limb && bits % 64 != 0 {
            bits % 64
        } else {
            64
        };
        let mask = if limb_bits == 64 {
            u64::MAX
        } else {
            (1u64 << limb_bits) - 1
        };
        // Flipping the sign bit makes unsigned comparison agree with signed order.
        let bias = if top_limb && carrier.sign() == IntegerSign::Signed {
            1u64 << (limb_bits - 1)
        } else {
            0
        };
        // Constant limb values do not vary across input truth-table rows.
        for (slot, &op) in tape.iter().enumerate() {
            if let Word::Constant(base) = op {
                values[slot] = constants[base + limb] & mask;
            }
        }
        let mut may_be_greater = 0u64;
        let mut must_be_less = mask;
        for row in 0..rows {
            for (slot, &op) in tape.iter().enumerate() {
                match op {
                    Word::Constant(_) => {}
                    Word::Atom(bit) => {
                        values[slot] = if row & (1 << bit) == 0 { 0 } else { mask };
                    }
                    Word::Not(first_slot) => values[slot] = !values[first_slot] & mask,
                    Word::And(first_slot, second_slot) => {
                        values[slot] = values[first_slot] & values[second_slot]
                    }
                    Word::Or(first_slot, second_slot) => {
                        values[slot] = values[first_slot] | values[second_slot]
                    }
                    Word::Xor(first_slot, second_slot) => {
                        values[slot] = values[first_slot] ^ values[second_slot]
                    }
                }
            }
            let (left_operand, right_operand) = (values[left] ^ bias, values[right] ^ bias);
            if equality {
                if left_operand != right_operand {
                    return Ok(false);
                }
                continue;
            }
            may_be_greater |= left_operand & !right_operand;
            must_be_less &= !left_operand & right_operand;
            // `may_be_greater` only grows and `must_be_less` only shrinks, so
            // once `may_be_greater > must_be_less` the final outcome for this
            // limb is guaranteed `Ordering::Greater` (both `<` and `<=` fail).
            if may_be_greater > must_be_less || (limbs == 1 && strict && must_be_less == 0) {
                return Ok(false);
            }
        }
        if !equality && may_be_greater != must_be_less {
            ordered_outcome = may_be_greater.cmp(&must_be_less);
            break;
        }
    }
    // The highest differing bit decides word order. At each position the
    // largest possible comparison is greater if any row permits it, less if
    // every row requires it, and equal otherwise. The two masks are disjoint.
    Ok(if equality {
        true
    } else if strict {
        ordered_outcome == std::cmp::Ordering::Less
    } else {
        ordered_outcome != std::cmp::Ordering::Greater
    })
}

fn pointwise(term: &ScalarTerm) -> bool {
    matches!(
        term,
        ScalarTerm::IntegerBitwiseNot { .. }
            | ScalarTerm::IntegerBitwiseAnd { .. }
            | ScalarTerm::IntegerBitwiseOr { .. }
            | ScalarTerm::IntegerBitwiseXor { .. }
    )
}

fn limit<'a>(
    term: &'a ScalarTerm,
    depth: usize,
    remaining: &mut usize,
    children: &mut Vec<&'a ScalarTerm>,
) -> Result<(), ClosedIntegerEvaluationError> {
    if depth >= MAXIMUM_DEPTH || *remaining == 0 {
        return Err(ResourceLimitExceeded);
    }
    *remaining -= 1;
    let start = children.len();
    term.append_operands(children);
    while children.len() > start {
        let child = children.pop().unwrap();
        limit(child, depth + 1, remaining, children)?;
    }
    Ok(())
}

fn word_in_carrier_range(term: &ScalarTerm, carrier: IntegerType) -> bool {
    if let ScalarTerm::Value { scalar_type, .. } | ScalarTerm::StructuralRead { scalar_type, .. } =
        term
    {
        *scalar_type == ScalarType::Integer(carrier)
    } else if let ScalarTerm::WrappingIntegerAdd { scalar_type, .. }
    | ScalarTerm::WrappingIntegerSubtract { scalar_type, .. }
    | ScalarTerm::WrappingIntegerMultiply { scalar_type, .. }
    | ScalarTerm::SaturatingIntegerAdd { scalar_type, .. }
    | ScalarTerm::SaturatingIntegerMultiply { scalar_type, .. } = term
    {
        *scalar_type == carrier
    } else if let ScalarTerm::SaturatingIntegerSubtract { scalar_type, .. } = term {
        *scalar_type == carrier && carrier.sign() == IntegerSign::Signed
    } else if let ScalarTerm::WrappingIntegerShiftLeft { value_type, .. } = term {
        *value_type == carrier
    } else if let ScalarTerm::IntegerWiden {
        source_type,
        target_type,
        operand,
    } = term
    {
        *target_type == carrier
            && source_type.can_widen_to(*target_type)
            && word_in_carrier_range(operand, *source_type)
    } else if let ScalarTerm::IntegerBitwiseNot {
        scalar_type,
        operand,
    } = term
    {
        *scalar_type == carrier && word_in_carrier_range(operand, carrier)
    } else if let ScalarTerm::IntegerBitwiseAnd {
        scalar_type,
        left,
        right,
    }
    | ScalarTerm::IntegerBitwiseOr {
        scalar_type,
        left,
        right,
    }
    | ScalarTerm::IntegerBitwiseXor {
        scalar_type,
        left,
        right,
    } = term
    {
        *scalar_type == carrier
            && word_in_carrier_range(left, carrier)
            && word_in_carrier_range(right, carrier)
    } else if matches!(
        term,
        ScalarTerm::Integer { .. } | ScalarTerm::WideInteger { .. }
    ) {
        term.integer_big().is_some_and(|(literal_carrier, big)| {
            literal_carrier == carrier && carrier.to_twos_complement_le_bytes(&big).is_some()
        })
    } else {
        false
    }
}

fn compile<'a>(
    term: &'a ScalarTerm,
    carrier: IntegerType,
    limbs: usize,
    atoms: &mut Vec<&'a ScalarTerm>,
    constants: &mut Vec<u64>,
    tape: &mut Vec<Word>,
) -> Result<Option<usize>, ClosedIntegerEvaluationError> {
    let word = if let ScalarTerm::IntegerBitwiseNot {
        scalar_type,
        operand,
    } = term
    {
        if *scalar_type != carrier {
            return Ok(None);
        }
        let Some(operand) = compile(operand, carrier, limbs, atoms, constants, tape)? else {
            return Ok(None);
        };
        Word::Not(operand)
    } else if let ScalarTerm::IntegerBitwiseAnd {
        scalar_type,
        left,
        right,
    }
    | ScalarTerm::IntegerBitwiseOr {
        scalar_type,
        left,
        right,
    }
    | ScalarTerm::IntegerBitwiseXor {
        scalar_type,
        left,
        right,
    } = term
    {
        if *scalar_type != carrier {
            return Ok(None);
        }
        let Some(left) = compile(left, carrier, limbs, atoms, constants, tape)? else {
            return Ok(None);
        };
        let Some(right) = compile(right, carrier, limbs, atoms, constants, tape)? else {
            return Ok(None);
        };
        if matches!(term, ScalarTerm::IntegerBitwiseAnd { .. }) {
            Word::And(left, right)
        } else if matches!(term, ScalarTerm::IntegerBitwiseOr { .. }) {
            Word::Or(left, right)
        } else {
            Word::Xor(left, right)
        }
    } else if let Some((literal_carrier, big)) = term.integer_big() {
        if literal_carrier != carrier {
            return Ok(None);
        }
        let Some(bytes) = carrier.to_twos_complement_le_bytes(&big) else {
            return Ok(None);
        };
        let base = constants.len();
        constants.resize(base + limbs, 0);
        for (index, chunk) in bytes.chunks(8).enumerate() {
            let mut limb_bytes = [0u8; 8];
            limb_bytes[..chunk.len()].copy_from_slice(chunk);
            constants[base + index] = u64::from_le_bytes(limb_bytes);
        }
        Word::Constant(base)
    } else {
        if !word_in_carrier_range(term, carrier) {
            return Ok(None);
        }
        let index = match atoms.iter().position(|&prior| prior == term) {
            Some(index) => index,
            None if atoms.len() < MAXIMUM_EVALUATIONS.ilog2() as usize => {
                let index = atoms.len();
                atoms.push(term);
                index
            }
            None => return Err(ResourceLimitExceeded),
        };
        Word::Atom(index)
    };
    let index = tape.len();
    tape.push(word);
    Ok(Some(index))
}

#[cfg(test)]
mod tests;
