//! Prove signed saturation from the actual comparisons and selected constants.
//! The compare may use a neighbor of the endpoint, and the two copies of an
//! endpoint may occupy different registers. The store width alone proves neither.
//! One optional invariant branch may choose the word or a biased, shifted copy.
//! Both arms must read the same element and have no other observable effects.

// Recognizes signed-to-narrow clamping sequences (`i32 -> i16`/`u8`), optional
// biased right-shifts (`Scale`), and invariant mode diamonds (`Diamond`).

use super::*;
use selected_instructions::{SelectI64Condition, SelectedInstructionKind as Kind};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::auto_vectorize) enum Range {
    SignedHalfword,
    UnsignedByte,
}

impl Range {
    pub(in crate::auto_vectorize) fn bytes(self) -> u8 {
        match self {
            Self::SignedHalfword => 2,
            Self::UnsignedByte => 1,
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub(in crate::auto_vectorize) struct Scale {
    pub(in crate::auto_vectorize) bias: u32, // Constant offset added before sign-extending and arithmetic right-shifting.
    pub(in crate::auto_vectorize) shift: u8, // Arithmetic right-shift count in `1..=31`.
    pub(in crate::auto_vectorize) when: Option<(VirtualRegisterId, bool)>, // Optional `(mode_vreg, apply_when_nonzero)` guard from a recognized `Diamond`.
}

impl Scale {
    // Selection represents addition of a small constant by AddressOffset.
    // The sign extension between addition and ASR is essential: the addition
    // wraps at word width even for inputs close to i32::MAX.
    pub(in crate::auto_vectorize) fn parse(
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

    pub(in crate::auto_vectorize) fn supported(self, constraints: &SelectedConstraintKeys) -> bool {
        let keys = constraints;
        keys.packed_broadcast_gpr.is_some()
            && keys.packed_add_u32x4_reg.is_some()
            && keys.packed_shift_right_i32x4_reg.is_some()
            && (self.when.is_none()
                || (keys.select_i64.is_some() && keys.packed_bit_select_i16x8_reg.is_some()))
    }
}

pub(in crate::auto_vectorize) struct Diamond {
    pub(in crate::auto_vectorize) raw: SelectedBlockId, // Arm that copies the loaded signed word unchanged.
    pub(in crate::auto_vectorize) adjusted: SelectedBlockId, // Arm that applies `scale` before copying into `result`.
    pub(in crate::auto_vectorize) join: SelectedBlockId, // Common successor block where both arms converge.
    pub(in crate::auto_vectorize) result: VirtualRegisterId, // Joined register defined by the final `CopyI64` of both arms.
    pub(in crate::auto_vectorize) scale: Scale, // Parsed scaling parameters with `when` populated from the branch condition.
}

fn plain(edge: &SelectedSuccessor) -> bool {
    edge.bindings.is_empty()
        && edge.structural_bindings.is_empty()
        && edge.structural_case.is_none()
        && edge.work.is_empty()
}

impl Diamond {
    pub(in crate::auto_vectorize) fn recognize(
        function: &SelectedFunction,
        control_flow_graph: &LoopCfgIndex,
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
            SelectedTerminator::EliminateEmpty { .. }
            | SelectedTerminator::InvokeNoNormal { .. }
            | SelectedTerminator::OperationInvokeNoNormal { .. }
            | SelectedTerminator::OperationTrap { .. }
            | SelectedTerminator::Crash { .. }
            | SelectedTerminator::PrivilegeExit { .. }
            | SelectedTerminator::HostedExitProcess { .. }
            | SelectedTerminator::Jump { .. }
            | SelectedTerminator::ConditionalBranch { .. }
            | SelectedTerminator::ConditionalBranchZero { .. }
            | SelectedTerminator::ConditionalBranchU64LessThan { .. }
            | SelectedTerminator::ConditionalBranchI64LessThan { .. }
            | SelectedTerminator::ConditionalBranchU64GreaterOrEqual { .. }
            | SelectedTerminator::ConditionalBranchI64GreaterOrEqual { .. }
            | SelectedTerminator::ConditionalBranchU64LessOrEqual { .. }
            | SelectedTerminator::ConditionalBranchU64GreaterThan { .. }
            | SelectedTerminator::Return { .. }
            | SelectedTerminator::TailCall { .. } => return None,
        };
        let [mode] = instruction.operands.as_slice() else {
            return None;
        };
        if !branch.instructions.is_empty() || !plain(when_nonzero) || !plain(when_zero) {
            return None;
        }
        let arm = |id: SelectedBlockId| {
            if control_flow_graph.predecessors.get(id.0 as usize)
                != Some(&BlockPredecessor::Single(branch.id))
            {
                return None;
            }
            let block = control_flow_graph.block(function, id)?;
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
pub(in crate::auto_vectorize) fn constant(
    entry: &SelectedBlock,
    mut register: VirtualRegisterId,
) -> Option<i64> {
    if terminator_instruction(&entry.terminator)
        .vreg_defs()
        .any(|defined| defined == register)
    {
        return None;
    }
    for instruction in entry.instructions.iter().rev() {
        if !instruction.vreg_defs().any(|defined| defined == register) {
            continue;
        }
        // Subset dispatch over the 600+ variant ISA `SelectedInstructionKind` catalog for constant propagation.
        #[allow(clippy::wildcard_enum_match_arm)]
        match instruction.kind {
            Kind::MaterializeI64 { value } => return bits(value.into_integer_value()),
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
    let (below, inclusive) = match condition {
        I64LessThan => (true, false),
        I64LessOrEqual => (true, true),
        I64GreaterThan => (false, false),
        I64GreaterOrEqual => (false, true),
        Equal | NotEqual | U64LessThan | U64GreaterOrEqual | U64LessOrEqual | U64GreaterThan => {
            return None;
        }
    };
    let [yes, no, result] = select.operands.as_slice() else {
        return None;
    };
    let (endpoint_vreg, inverted) = if no.virtual_register == fallback {
        (yes.virtual_register, false)
    } else if yes.virtual_register == fallback {
        (no.virtual_register, true)
    } else {
        return None;
    };
    let is_value = |operand: &SelectedOperand| {
        operand.virtual_register == word || operand.virtual_register == fallback
    };
    let (threshold_vreg, immediate_threshold, reversed) =
        match (compare.kind, compare.operands.as_slice()) {
            (Kind::CompareI64, [left, right]) if is_value(left) => {
                (Some(right.virtual_register), 0, false)
            }
            (Kind::CompareI64, [left, right]) if is_value(right) => {
                (Some(left.virtual_register), 0, true)
            }
            (Kind::CompareI64Immediate { immediate }, [input]) if is_value(input) => {
                (None, bits(immediate.into_integer_value())?, false)
            }
            (Kind::CompareI64Zero, [input]) if is_value(input) => (None, 0, false),
            _ => return None,
        };
    let endpoint = literal(endpoint_vreg)?;
    let threshold = match threshold_vreg {
        Some(register) => literal(register)?,
        None => immediate_threshold,
    };
    // Collapse operand order (`reversed`), select-arm polarity (`inverted`),
    // and strict vs. inclusive comparisons onto one canonical cut: a lower-bound
    // clamp replaces `x < adjusted`, and an upper-bound clamp replaces `x >= adjusted`,
    // so `adjusted` must equal either `endpoint` or `endpoint + 1`.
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

pub(in crate::auto_vectorize) fn clamp(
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

#[cfg(test)]
mod tests {
    use super::*;
    use register_model::{RegisterClassId, RegisterConstraintKey, RegisterOperandAccess};
    use selected_instructions::{SelectedInstruction, SelectedInstructionProvenance};
    use std::cell::Cell;

    fn operand(
        virtual_register: u32,
        access: RegisterOperandAccess,
        ordinal: u16,
    ) -> SelectedOperand {
        SelectedOperand {
            operand: ordinal,
            virtual_register: VirtualRegisterId(virtual_register),
            access,
            class: RegisterClassId(0),
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        }
    }

    fn inst(id: u32, kind: Kind, operands: Vec<SelectedOperand>) -> SelectedInstruction {
        SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: RegisterConstraintKey::instruction(0),
            operands: operands.into(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        }
    }

    #[test]
    fn bound_skips_literal_lookup_on_non_matching_select_or_compare_and_clamps_ranges() {
        let word = VirtualRegisterId(1);
        let partial = VirtualRegisterId(2);
        let result = VirtualRegisterId(3);
        let v_zero = VirtualRegisterId(10);
        let v_255 = VirtualRegisterId(11);
        let v_min_i16 = VirtualRegisterId(12);
        let v_max_i16 = VirtualRegisterId(13);

        // 1. Non-ordering SelectI64 condition short-circuits before calling `literal`.
        let calls = Cell::new(0usize);
        let bad_select = inst(
            1,
            Kind::SelectI64 {
                condition: SelectI64Condition::Equal,
            },
            vec![
                operand(10, RegisterOperandAccess::Use, 0),
                operand(1, RegisterOperandAccess::Use, 1),
                operand(2, RegisterOperandAccess::Def, 2),
            ],
        );
        let cmp_zero = inst(
            0,
            Kind::CompareI64Zero,
            vec![operand(1, RegisterOperandAccess::Use, 0)],
        );
        assert_eq!(
            bound(&cmp_zero, &bad_select, word, word, &|_| {
                calls.set(calls.get() + 1);
                Some(0)
            }),
            None
        );
        assert_eq!(calls.get(), 0);

        // 2. UnsignedByte clamp [0, 255] via CompareI64Zero + CompareI64Immediate.
        let sel_low_u8 = inst(
            1,
            Kind::SelectI64 {
                condition: SelectI64Condition::I64LessThan,
            },
            vec![
                operand(v_zero.0, RegisterOperandAccess::Use, 0),
                operand(word.0, RegisterOperandAccess::Use, 1),
                operand(partial.0, RegisterOperandAccess::Def, 2),
            ],
        );
        let cmp_hi_u8 = inst(
            2,
            Kind::CompareI64Immediate {
                immediate: selected_instructions::SelectedInt64Immediate::signed(255),
            },
            vec![operand(partial.0, RegisterOperandAccess::Use, 0)],
        );
        let sel_hi_u8 = inst(
            3,
            Kind::SelectI64 {
                condition: SelectI64Condition::I64GreaterThan,
            },
            vec![
                operand(v_255.0, RegisterOperandAccess::Use, 0),
                operand(partial.0, RegisterOperandAccess::Use, 1),
                operand(result.0, RegisterOperandAccess::Def, 2),
            ],
        );
        let seq_u8 = [sel_low_u8, cmp_hi_u8, sel_hi_u8];
        let mut iter_u8 = seq_u8.iter();
        let lookup = |v: VirtualRegisterId| match v {
            v if v == v_zero => Some(0),
            v if v == v_255 => Some(255),
            v if v == v_min_i16 => Some(-32768),
            v if v == v_max_i16 => Some(32767),
            _ => None,
        };
        assert_eq!(
            clamp(word, &cmp_zero, &mut iter_u8, lookup),
            Some((result, Range::UnsignedByte))
        );

        // 3. SignedHalfword clamp [-32768, 32767] with reversed compare & inverted select.
        let cmp_hi_i16 = inst(
            4,
            Kind::CompareI64,
            vec![
                operand(v_max_i16.0, RegisterOperandAccess::Use, 0),
                operand(word.0, RegisterOperandAccess::Use, 1),
            ],
        );
        let sel_hi_i16 = inst(
            5,
            Kind::SelectI64 {
                condition: SelectI64Condition::I64GreaterOrEqual,
            },
            vec![
                operand(word.0, RegisterOperandAccess::Use, 0),
                operand(v_max_i16.0, RegisterOperandAccess::Use, 1),
                operand(partial.0, RegisterOperandAccess::Def, 2),
            ],
        );
        let cmp_lo_i16 = inst(
            6,
            Kind::CompareI64,
            vec![
                operand(partial.0, RegisterOperandAccess::Use, 0),
                operand(v_min_i16.0, RegisterOperandAccess::Use, 1),
            ],
        );
        let sel_lo_i16 = inst(
            7,
            Kind::SelectI64 {
                condition: SelectI64Condition::I64LessOrEqual,
            },
            vec![
                operand(v_min_i16.0, RegisterOperandAccess::Use, 0),
                operand(partial.0, RegisterOperandAccess::Use, 1),
                operand(result.0, RegisterOperandAccess::Def, 2),
            ],
        );
        let seq_i16 = [sel_hi_i16, cmp_lo_i16, sel_lo_i16];
        let mut iter_i16 = seq_i16.iter();
        assert_eq!(
            clamp(word, &cmp_hi_i16, &mut iter_i16, lookup),
            Some((result, Range::SignedHalfword))
        );
    }

    #[test]
    fn constant_rejects_register_redefined_by_entry_terminator() {
        let register = VirtualRegisterId(4);
        let materialize = inst(
            1,
            Kind::MaterializeI64 {
                value: selected_instructions::SelectedInt64Immediate::unsigned(255),
            },
            vec![operand(register.0, RegisterOperandAccess::Def, 0)],
        );
        let mut entry = SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(1).unwrap()),
            instructions: vec![materialize],
            terminator: SelectedTerminator::Return {
                instruction: inst(2, Kind::ReturnUnit, Vec::new()),
                psi_return_edge: semantic_vocabulary::EdgeId::new(1).unwrap(),
            },
        };
        assert_eq!(constant(&entry, register), Some(255));

        if let SelectedTerminator::Return { instruction, .. } = &mut entry.terminator {
            instruction
                .operands
                .push(operand(register.0, RegisterOperandAccess::Def, 0));
        }
        assert_eq!(constant(&entry, register), None);
    }
}
