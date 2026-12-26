// Exact integer shift-chain witness checker: validates an
// `IntegerShiftChainWitness` over strictly ascending `ExactIntegerShiftLeft`
// and `ExactIntegerShiftRight` equality axioms into a `CheckedIntegerShiftChain`.
//
// Every step must keep the root's fixed native value carrier, link `current` to
// a fresh acyclic `ScalarTerm::Value`, use a fixed native count carrier whose
// shift count is either an inline literal or landed by a strictly prior
// equality axiom (`count_axiom < definition_axiom`), and satisfy
// `0 <= count < width`. To detect value cycles without hashing overhead on
// typical chains, `SeenValueIds` uses a stack array up to 16 steps, then a
// 4096-bit dense bitset for low IDs plus a power-of-two open-addressed `u64`
// table (0 as empty sentinel, since `ValueId` is non-zero) for sparse IDs.

// Scope boundary: restricted to exact shifts over fixed native (8/16/32/64-bit)
// non-address value and count carriers with statically landed counts. Wrapping
// or runtime-count shifts and endpoint bound mapping are handled elsewhere.

// Provenance: unit tests live in `tests.rs` and the inline `seen_value_ids_tests`
// module at the bottom of this file.

use crate::integer_rules::fixed_integer::fixed_native;
use semantic_vocabulary::{
    IntegerSign, IntegerType, IntegerValue, Proposition, PropositionContext, ScalarTerm,
    ScalarType, ValueId,
};

const SMALL_CHAIN_CYCLE_LIMIT: usize = 16;
const DENSE_VALUE_ID_BITSET_LIMIT: usize = 4096;

enum SeenValueIds {
    Small {
        ids: [u64; SMALL_CHAIN_CYCLE_LIMIT + 1], // Inline buffer for root + up to `SMALL_CHAIN_CYCLE_LIMIT` step targets.
        len: usize,                              // Number of occupied entries in `ids`.
    },
    Dense {
        words: Vec<u64>, // Bitset covering raw `ValueId` values `< DENSE_VALUE_ID_BITSET_LIMIT`.
        overflow_slots: Option<std::sync::Arc<[u64]>>, // Open-addressed power-of-two table for IDs `>= DENSE_VALUE_ID_BITSET_LIMIT`; 0 marks empty (`ValueId` is non-zero).
        overflow_count: usize, // Occupied entries in `overflow_slots`; grown at 75% load.
    },
}

impl SeenValueIds {
    fn with_root(steps_len: usize, root: ValueId) -> Self {
        let mut seen = if steps_len <= SMALL_CHAIN_CYCLE_LIMIT {
            Self::Small {
                ids: [0; SMALL_CHAIN_CYCLE_LIMIT + 1],
                len: 0,
            }
        } else {
            Self::Dense {
                words: Vec::new(),
                overflow_slots: None,
                overflow_count: 0,
            }
        };
        let inserted = seen.insert(root);
        debug_assert!(inserted);
        seen
    }

    fn insert(&mut self, id: ValueId) -> bool {
        match self {
            Self::Small { ids, len } => {
                let raw = id.get();
                if ids[..*len].contains(&raw) {
                    false
                } else {
                    ids[*len] = raw;
                    *len += 1;
                    true
                }
            }
            Self::Dense {
                words,
                overflow_slots,
                overflow_count,
            } => {
                let raw = id.get();
                if let Ok(slot) = usize::try_from(raw)
                    && slot < DENSE_VALUE_ID_BITSET_LIMIT
                {
                    let word_index = slot / 64;
                    let mask = 1_u64 << (slot % 64);
                    if word_index >= words.len() {
                        words.resize(word_index + 1, 0);
                    }
                    if words[word_index] & mask != 0 {
                        return false;
                    }
                    words[word_index] |= mask;
                    true
                } else {
                    insert_open_u64(overflow_slots, overflow_count, raw)
                }
            }
        }
    }
}

fn insert_open_u64(
    overflow_slots: &mut Option<std::sync::Arc<[u64]>>,
    overflow_count: &mut usize,
    raw: u64,
) -> bool {
    debug_assert!(raw >= DENSE_VALUE_ID_BITSET_LIMIT as u64);
    let capacity = overflow_slots.as_ref().map_or(0, |slots| slots.len());
    if capacity == 0 {
        grow_open_u64(overflow_slots, 32);
    } else if (*overflow_count + 1) * 4 >= capacity * 3 {
        grow_open_u64(overflow_slots, capacity * 2);
    }
    let slots = std::sync::Arc::get_mut(
        overflow_slots
            .as_mut()
            .expect("overflow value id table initialized"),
    )
    .expect("overflow value id table is uniquely owned");
    let slot_mask = slots.len() - 1;
    let mut slot_position = (mix_value_id_raw(raw) as usize) & slot_mask;
    loop {
        let existing = slots[slot_position];
        if existing == 0 {
            slots[slot_position] = raw;
            *overflow_count += 1;
            return true;
        }
        if existing == raw {
            return false;
        }
        slot_position = (slot_position + 1) & slot_mask;
    }
}

fn grow_open_u64(overflow_slots: &mut Option<std::sync::Arc<[u64]>>, next_capacity: usize) {
    let mut next_slots = vec![0u64; next_capacity];
    let slot_mask = next_capacity - 1;
    if let Some(previous_slots) = overflow_slots.take() {
        for existing in previous_slots.iter().copied().filter(|&raw| raw != 0) {
            let mut slot_position = (mix_value_id_raw(existing) as usize) & slot_mask;
            while next_slots[slot_position] != 0 {
                slot_position = (slot_position + 1) & slot_mask;
            }
            next_slots[slot_position] = existing;
        }
    }
    *overflow_slots = Some(std::sync::Arc::from(next_slots));
}

#[inline]
fn mix_value_id_raw(mut value: u64) -> u64 {
    value ^= value >> 30;
    value = value.wrapping_mul(0xbf58476d1ce4e5b9);
    value ^= value >> 27;
    value = value.wrapping_mul(0x94d049bb133111eb);
    value ^ (value >> 31)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IntegerShiftDirection {
    Left,
    Right,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IntegerShiftStepWitness {
    pub definition_axiom: usize, // Index in `semantic_axioms` of the exact shift equality defining the next value.
    pub count_axiom: Option<usize>, // Prior equality axiom landing a non-literal count; must be `None` when count is inline.
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IntegerShiftChainWitness {
    pub root: ScalarTerm, // Starting `ScalarTerm::Value` on a fixed native integer carrier.
    pub target: ScalarTerm, // Expected final `ScalarTerm::Value` after replaying all `steps`.
    pub steps: Vec<IntegerShiftStepWitness>, // Non-empty, strictly ascending by `definition_axiom`.
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckedIntegerShiftStep {
    direction: IntegerShiftDirection, // Left or right exact shift.
    count_type: IntegerType,          // Fixed native carrier of the shift count operand.
    count: u128, // Verified non-negative shift count strictly less than the value carrier's bit width.
    definition_axiom: usize, // Index of the shift equality in `semantic_axioms`.
    count_axiom: Option<usize>, // Index of the prior count-landing axiom, if the count was not an inline literal.
}

impl CheckedIntegerShiftStep {
    pub const fn direction(&self) -> IntegerShiftDirection {
        self.direction
    }

    pub const fn count_type(&self) -> IntegerType {
        self.count_type
    }

    pub const fn count(&self) -> u128 {
        self.count
    }

    pub const fn definition_axiom(&self) -> usize {
        self.definition_axiom
    }

    pub const fn count_axiom(&self) -> Option<usize> {
        self.count_axiom
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckedIntegerShiftChain {
    root: ScalarTerm,                    // Starting value of the verified shift chain.
    target: ScalarTerm,                  // Final value reached by `steps`.
    value_type: IntegerType, // Fixed native integer carrier shared across every step in the chain.
    steps: Vec<CheckedIntegerShiftStep>, // Non-empty ordered shift steps from `root` to `target`.
}

impl CheckedIntegerShiftChain {
    pub const fn root(&self) -> &ScalarTerm {
        &self.root
    }

    pub const fn target(&self) -> &ScalarTerm {
        &self.target
    }

    pub const fn value_type(&self) -> IntegerType {
        self.value_type
    }

    pub fn steps(&self) -> &[CheckedIntegerShiftStep] {
        &self.steps
    }
}

pub fn check_integer_shift_chain_witness(
    context: &PropositionContext,
    semantic_axioms: &[Proposition],
    witness: &IntegerShiftChainWitness,
) -> Result<CheckedIntegerShiftChain, IntegerShiftChainWitnessError> {
    let ScalarTerm::Value {
        id: root_id,
        scalar_type: root_scalar_type,
    } = witness.root
    else {
        return Err(IntegerShiftChainWitnessError::RootNotValue);
    };
    let Some(value_type) = root_scalar_type.as_integer() else {
        return Err(IntegerShiftChainWitnessError::RootNotInteger);
    };
    if !fixed_native(value_type) {
        return Err(IntegerShiftChainWitnessError::UnsupportedValueCarrier(
            value_type,
        ));
    }
    let Some(width) = value_type.bits() else {
        return Err(IntegerShiftChainWitnessError::UnsupportedValueCarrier(
            value_type,
        ));
    };
    if witness.steps.is_empty() {
        return Err(IntegerShiftChainWitnessError::EmptyShiftChain);
    }
    if witness
        .steps
        .windows(2)
        .any(|steps| steps[0].definition_axiom >= steps[1].definition_axiom)
    {
        return Err(IntegerShiftChainWitnessError::NonCanonicalDefinitionOrder);
    }

    let expected_scalar_type = ScalarType::Integer(value_type);
    let mut current: &ScalarTerm = &witness.root;
    let mut seen_ids = SeenValueIds::with_root(witness.steps.len(), root_id);
    let mut checked_steps = Vec::with_capacity(witness.steps.len());
    for step in &witness.steps {
        let index = step.definition_axiom;
        let proposition = checked_axiom(context, semantic_axioms, index)?;
        let Proposition::Equal(next, definition) = proposition else {
            return Err(IntegerShiftChainWitnessError::DefinitionNotEquality(index));
        };
        let ScalarTerm::Value {
            id: next_id,
            scalar_type: next_scalar_type,
        } = *next
        else {
            return Err(IntegerShiftChainWitnessError::DefinitionTargetNotValue(
                index,
            ));
        };
        let (direction, nested_value_type, count_type, operand, count_term) = match definition {
            ScalarTerm::ExactIntegerShiftLeft {
                value_type,
                count_type,
                value,
                count,
            } => (
                IntegerShiftDirection::Left,
                *value_type,
                *count_type,
                value,
                count,
            ),
            ScalarTerm::ExactIntegerShiftRight {
                value_type,
                count_type,
                value,
                count,
            } => (
                IntegerShiftDirection::Right,
                *value_type,
                *count_type,
                value,
                count,
            ),
            ScalarTerm::DeclarationApplication { .. }
            | ScalarTerm::Application { .. }
            | ScalarTerm::StructuralRead { .. }
            | ScalarTerm::IeeeFloatLiteral(_)
            | ScalarTerm::Value { .. }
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
            | ScalarTerm::ExactIntegerAdd { .. }
            | ScalarTerm::ExactIntegerSubtract { .. }
            | ScalarTerm::ExactIntegerMultiply { .. }
            | ScalarTerm::ExactIntegerDivide { .. }
            | ScalarTerm::ExactIntegerRemainder { .. }
            | ScalarTerm::WrappingIntegerDivide { .. }
            | ScalarTerm::WrappingIntegerRemainder { .. }
            | ScalarTerm::SaturatingIntegerDivide { .. }
            | ScalarTerm::SaturatingIntegerRemainder { .. }
            | ScalarTerm::Integer { .. }
            | ScalarTerm::WrappingIntegerAdd { .. }
            | ScalarTerm::SaturatingIntegerAdd { .. }
            | ScalarTerm::WrappingIntegerSubtract { .. }
            | ScalarTerm::SaturatingIntegerSubtract { .. }
            | ScalarTerm::WrappingIntegerMultiply { .. }
            | ScalarTerm::SaturatingIntegerMultiply { .. }
            | ScalarTerm::ByteSequencePredicate { .. }
            | ScalarTerm::WideInteger { .. }
            | ScalarTerm::IeeeFloatBits { .. } => {
                return Err(IntegerShiftChainWitnessError::DefinitionNotExactShift(
                    index,
                ));
            }
        };
        if nested_value_type != value_type
            || operand.as_ref() != current
            || next_scalar_type != expected_scalar_type
        {
            return Err(IntegerShiftChainWitnessError::ShiftChainMismatch(index));
        }
        if !fixed_native(count_type) {
            return Err(IntegerShiftChainWitnessError::UnsupportedCountCarrier {
                index,
                count_type,
            });
        }
        let count = checked_count(
            context,
            semantic_axioms,
            index,
            step.count_axiom,
            count_type,
            count_term,
        )?;
        if count >= u128::from(width) {
            return Err(IntegerShiftChainWitnessError::CountOutsideValueWidth {
                index,
                count,
                width,
            });
        }
        if !seen_ids.insert(next_id) {
            return Err(IntegerShiftChainWitnessError::CyclicValue(index));
        }
        current = next;
        checked_steps.push(CheckedIntegerShiftStep {
            direction,
            count_type,
            count,
            definition_axiom: index,
            count_axiom: step.count_axiom,
        });
    }
    if current != &witness.target {
        return Err(IntegerShiftChainWitnessError::TargetMismatch);
    }

    Ok(CheckedIntegerShiftChain {
        root: witness.root.clone(),
        target: witness.target.clone(),
        value_type,
        steps: checked_steps,
    })
}

fn checked_count(
    context: &PropositionContext,
    semantic_axioms: &[Proposition],
    definition_axiom: usize,
    count_axiom: Option<usize>,
    count_type: IntegerType,
    count_term: &ScalarTerm,
) -> Result<u128, IntegerShiftChainWitnessError> {
    let value = if let Some((actual_type, value)) = count_term.integer_value() {
        if count_axiom.is_some() {
            return Err(IntegerShiftChainWitnessError::UnexpectedCountAxiom(
                definition_axiom,
            ));
        }
        if actual_type != count_type {
            return Err(IntegerShiftChainWitnessError::CountTypeMismatch(
                definition_axiom,
            ));
        }
        value
    } else {
        let count_axiom = count_axiom.ok_or(IntegerShiftChainWitnessError::MissingCountAxiom(
            definition_axiom,
        ))?;
        if count_axiom >= definition_axiom {
            return Err(IntegerShiftChainWitnessError::CountAxiomNotPrior {
                definition_axiom,
                count_axiom,
            });
        }
        let proposition = checked_axiom(context, semantic_axioms, count_axiom)?;
        let Proposition::Equal(left, right) = proposition else {
            return Err(IntegerShiftChainWitnessError::CountAxiomNotEquality(
                count_axiom,
            ));
        };
        if left != count_term {
            return Err(IntegerShiftChainWitnessError::CountAxiomMismatch(
                count_axiom,
            ));
        }
        let Some((actual_type, value)) = right.integer_value() else {
            return Err(IntegerShiftChainWitnessError::CountAxiomMismatch(
                count_axiom,
            ));
        };
        if actual_type != count_type {
            return Err(IntegerShiftChainWitnessError::CountTypeMismatch(
                definition_axiom,
            ));
        }
        value
    };
    match (count_type.sign(), value) {
        (IntegerSign::Signed, IntegerValue::Signed(value)) => u128::try_from(value)
            .map_err(|_| IntegerShiftChainWitnessError::NegativeCount(definition_axiom)),
        (IntegerSign::Unsigned, IntegerValue::Unsigned(value)) => Ok(value),
        _ => Err(IntegerShiftChainWitnessError::CountTypeMismatch(
            definition_axiom,
        )),
    }
}

crate::checked_axiom!(IntegerShiftChainWitnessError);

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum IntegerShiftChainWitnessError {
    RootNotValue,
    RootNotInteger,
    UnsupportedValueCarrier(IntegerType),
    EmptyShiftChain,
    NonCanonicalDefinitionOrder,
    UnknownSemanticAxiom(usize),
    MalformedProposition(semantic_vocabulary::PropositionError),
    DefinitionNotEquality(usize),
    DefinitionTargetNotValue(usize),
    DefinitionNotExactShift(usize),
    ShiftChainMismatch(usize),
    UnsupportedCountCarrier {
        index: usize,
        count_type: IntegerType,
    },
    MissingCountAxiom(usize),
    UnexpectedCountAxiom(usize),
    CountAxiomNotPrior {
        definition_axiom: usize,
        count_axiom: usize,
    },
    CountAxiomNotEquality(usize),
    CountAxiomMismatch(usize),
    CountTypeMismatch(usize),
    NegativeCount(usize),
    CountOutsideValueWidth {
        index: usize,
        count: u128,
        width: u16,
    },
    CyclicValue(usize),
    TargetMismatch,
}

crate::debug_display!(IntegerShiftChainWitnessError);

impl std::error::Error for IntegerShiftChainWitnessError {}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod seen_value_ids_tests {
    use super::SeenValueIds;
    use semantic_vocabulary::ValueId;

    #[test]
    fn seen_value_ids_handles_dense_and_sparse_overflow() {
        let mut seen = SeenValueIds::with_root(32, ValueId::new(1).unwrap());
        assert!(!seen.insert(ValueId::new(1).unwrap()));
        for raw in [2u64, 64, 4095] {
            assert!(seen.insert(ValueId::new(raw).unwrap()));
        }
        assert!(!seen.insert(ValueId::new(4095).unwrap()));
        for step in (0..40u64).rev() {
            assert!(seen.insert(ValueId::new(50_000 + step * 7).unwrap()));
        }
        assert!(!seen.insert(ValueId::new(50_000 + 18 * 7).unwrap()));
    }
}
