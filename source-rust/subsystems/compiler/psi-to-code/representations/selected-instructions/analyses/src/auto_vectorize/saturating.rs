//! Prove signed saturation from the actual comparisons and selected constants.
//! The compare may use a neighbor of the endpoint, and the two copies of an
//! endpoint may occupy different registers. The store width alone proves neither.
//! One optional invariant branch may choose the word or a biased, shifted copy.
//! Both arms must read the same element and have no other observable effects.

use super::*;
use selected_instructions::{SelectI64Condition, SelectedInstructionKind as Kind};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Range {
    SignedHalfword,
    UnsignedByte,
}

impl Range {
    pub(super) fn bytes(self) -> u8 {
        match self {
            Self::SignedHalfword => 2,
            Self::UnsignedByte => 1,
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub(super) struct Scale {
    pub(super) bias: u32,
    pub(super) shift: u8,
    pub(super) when: Option<(VirtualRegisterId, bool)>,
}

impl Scale {
    // Selection represents addition of a small constant by AddressOffset.
    // The sign extension between addition and ASR is essential: the addition
    // wraps at word width even for inputs close to i32::MAX.
    pub(super) fn parse(
        input: VirtualRegisterId,
        add: &SelectedInstruction,
        extend: &SelectedInstruction,
        shift: &SelectedInstruction,
    ) -> Option<(Self, VirtualRegisterId)> {
        let Kind::AddressOffset { byte_offset: bias } = add.kind else {
            return None;
        };
        let Kind::ShiftRightI64Immediate {
            shift: count @ 1..=31,
        } = shift.kind
        else {
            return None;
        };
        if extend.kind != Kind::SignExtendI32 {
            return None;
        }
        let mut value = input;
        for operation in [add, extend, shift] {
            let [source, result] = operation.operands.as_slice() else {
                return None;
            };
            if source.virtual_register != value {
                return None;
            }
            value = result.virtual_register;
        }
        Some((
            Self {
                bias,
                shift: count,
                when: None,
            },
            value,
        ))
    }

    pub(super) fn supported(self, constraints: &SelectedSelectionConstraints) -> bool {
        let keys = &constraints.keys;
        keys.packed_broadcast_gpr.is_some()
            && keys.packed_add_u32x4_reg.is_some()
            && keys.packed_shift_right_i32x4_reg.is_some()
            && (self.when.is_none()
                || (keys.select_i64.is_some() && keys.packed_bit_select_i16x8_reg.is_some()))
    }
}

pub(super) struct Diamond {
    pub(super) raw: SelectedBlockId,
    pub(super) adjusted: SelectedBlockId,
    pub(super) join: SelectedBlockId,
    pub(super) result: VirtualRegisterId,
    pub(super) scale: Scale,
}

fn plain(edge: &SelectedSuccessor) -> bool {
    edge.bindings.is_empty()
        && edge.structural_bindings.is_empty()
        && edge.structural_case.is_none()
        && edge.work.is_empty()
}

impl Diamond {
    pub(super) fn recognize(
        function: &SelectedFunction,
        cfg: &LoopCfgIndex,
        branch: &SelectedBlock,
        index: VirtualRegisterId,
    ) -> Option<Self> {
        let (instruction, when_nonzero, when_zero) = match &branch.terminator {
            SelectedTerminator::ConditionalBranch {
                instruction,
                when_nonzero,
                when_zero,
            } if instruction.kind == Kind::BranchIfNonZeroI64 => {
                (instruction, when_nonzero, when_zero)
            }
            SelectedTerminator::ConditionalBranchZero {
                instruction,
                when_nonzero,
                when_zero,
            } if instruction.kind == Kind::BranchIfZeroI64 => {
                (instruction, when_nonzero, when_zero)
            }
            _ => return None,
        };
        let [mode] = instruction.operands.as_slice() else {
            return None;
        };
        if !branch.instructions.is_empty() || !plain(when_nonzero) || !plain(when_zero) {
            return None;
        }
        let arm = |id: SelectedBlockId| {
            if cfg.predecessors.get(id.0 as usize) != Some(&BlockPredecessor::Single(branch.id)) {
                return None;
            }
            let block = cfg.block(function, id)?;
            let SelectedTerminator::Jump { successor, .. } = &block.terminator else {
                return None;
            };
            if !plain(successor) {
                return None;
            }
            let (load, rest) = block.instructions.split_first()?;
            if !matches!(
                load.kind,
                Kind::LoadIndexed {
                    byte_offset: 0,
                    byte_size: 4,
                    scale: 4,
                    signed: true
                }
            ) {
                return None;
            }
            let [base, subscript, word] = load.operands.as_slice() else {
                return None;
            };
            if subscript.virtual_register != index {
                return None;
            }
            let (copy, operations) = rest.split_last()?;
            let (scale, value) = match operations {
                [] => (None, word.virtual_register),
                [add, extend, shift] => {
                    let (scale, value) = Scale::parse(word.virtual_register, add, extend, shift)?;
                    (Some(scale), value)
                }
                _ => return None,
            };
            let [source, result] = copy.operands.as_slice() else {
                return None;
            };
            if copy.kind != Kind::CopyI64 || source.virtual_register != value {
                return None;
            }
            Some((
                successor.block,
                base.virtual_register,
                result.virtual_register,
                scale,
            ))
        };
        let (join, base, result, positive) = arm(when_nonzero.block)?;
        let (other_join, other_base, other_result, negative) = arm(when_zero.block)?;
        if (join, base, result) != (other_join, other_base, other_result) || result == index {
            return None;
        }
        let (raw, adjusted, mut scale) = match (positive, negative) {
            (None, Some(scale)) => (when_nonzero.block, when_zero.block, scale),
            (Some(scale), None) => (when_zero.block, when_nonzero.block, scale),
            _ => return None,
        };
        scale.when = Some((mode.virtual_register, adjusted == when_nonzero.block));
        Some(Self {
            raw,
            adjusted,
            join,
            result,
            scale,
        })
    }
}

fn bits(value: IntegerValue) -> Option<i64> {
    match value {
        IntegerValue::Signed(value) => i64::try_from(value).ok(),
        IntegerValue::Unsigned(value) => Some(u64::try_from(value).ok()? as i64),
    }
}

// Walk backward through the unique entry, taking the reaching definition
// at each copy. An older assignment to a copied register cannot replace it.
pub(super) fn constant(entry: &SelectedBlock, mut register: VirtualRegisterId) -> Option<i64> {
    for instruction in entry.instructions.iter().rev() {
        if !instruction.vreg_defs().any(|defined| defined == register) {
            continue;
        }
        match instruction.kind {
            Kind::MaterializeI64 { value } => return bits(value),
            Kind::CopyI64 => register = instruction.operands.first()?.virtual_register,
            _ => return None,
        }
    }
    None
}

// Normalize to “replace below/above this cut”. Equality with the selected
// endpoint can go either way. No other value can cross the boundary.
fn bound(
    compare: &SelectedInstruction,
    select: &SelectedInstruction,
    word: VirtualRegisterId,
    fallback: VirtualRegisterId,
    literal: &impl Fn(VirtualRegisterId) -> Option<i64>,
) -> Option<(bool, i64, VirtualRegisterId)> {
    use SelectI64Condition::*;
    let Kind::SelectI64 { condition } = select.kind else {
        return None;
    };
    let [yes, no, result] = select.operands.as_slice() else {
        return None;
    };
    let (endpoint, inverted) = if no.virtual_register == fallback {
        (literal(yes.virtual_register)?, false)
    } else if yes.virtual_register == fallback {
        (literal(no.virtual_register)?, true)
    } else {
        return None;
    };
    let is_value = |operand: &SelectedOperand| {
        operand.virtual_register == word || operand.virtual_register == fallback
    };
    let (threshold, reversed) = match (compare.kind, compare.operands.as_slice()) {
        (Kind::CompareI64, [left, right]) if is_value(left) => {
            (literal(right.virtual_register)?, false)
        }
        (Kind::CompareI64, [left, right]) if is_value(right) => {
            (literal(left.virtual_register)?, true)
        }
        (Kind::CompareI64Immediate { immediate }, [input]) if is_value(input) => {
            (bits(immediate)?, false)
        }
        (Kind::CompareI64Zero, [input]) if is_value(input) => (0, false),
        _ => return None,
    };
    let (below, inclusive) = match condition {
        I64LessThan => (true, false),
        I64LessOrEqual => (true, true),
        I64GreaterThan => (false, false),
        I64GreaterOrEqual => (false, true),
        _ => return None,
    };
    let lower = below ^ reversed ^ inverted;
    let includes_equal = inclusive ^ inverted;
    let adjusted = if lower == includes_equal {
        threshold.checked_add(1)?
    } else {
        threshold
    };
    if adjusted != endpoint && adjusted != endpoint.checked_add(1)? {
        return None;
    }
    Some((lower, endpoint, result.virtual_register))
}

pub(super) fn clamp(
    word: VirtualRegisterId,
    first: &SelectedInstruction,
    rest: &mut std::slice::Iter<'_, SelectedInstruction>,
    literal: impl Fn(VirtualRegisterId) -> Option<i64>,
) -> Option<(VirtualRegisterId, Range)> {
    let (lower, endpoint, partial) = bound(first, rest.next()?, word, word, &literal)?;
    let (second_lower, second_endpoint, result) =
        bound(rest.next()?, rest.next()?, word, partial, &literal)?;
    if lower == second_lower {
        return None;
    }
    let endpoints = if lower {
        (endpoint, second_endpoint)
    } else {
        (second_endpoint, endpoint)
    };
    let range = match endpoints {
        (-32768, 32767) => Range::SignedHalfword,
        (0, 255) => Range::UnsignedByte,
        _ => return None,
    };
    Some((result, range))
}
