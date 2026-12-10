use super::super::{
    Builder, IntegerSign, IntegerValue, LegalizedScalarInstructionKind, MachineSemanticKind,
    RegisterConstraintKey, SaturatingCarrier, SelectedConstraintKeys, SelectedInstructionId,
    SelectedInstructionKind, SelectedInstructionProvenance, TrappingForm, TrappingOperation,
    VirtualRegisterId,
};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::construction::scalar_graph::structural::operation_provenance;
use target_vocabulary::arithmetic::fixed_integer_word;

/// Return the bit width `w` when `mask == (1 << w) - 1` and the target encodes
/// `BitwiseAndI64Mask { width: w }` directly (`1..=63` on AArch64, `1..=31` on
/// x86-64 where `and r64, imm32` sign-extends bit 31).
pub(crate) fn bitwise_and_mask_width(mask: u64, architecture: target::Architecture) -> Option<u8> {
    if mask == 0 || mask == u64::MAX || (mask & (mask + 1)) != 0 {
        return None;
    }
    let width = (mask + 1).trailing_zeros() as u8;
    let max_width = match architecture {
        target::Architecture::Aarch64 => 63,
        target::Architecture::X86_64 => 31,
        target::Architecture::Wasm32 | target::Architecture::Wasm64 => return None,
    };
    (1..=max_width).contains(&width).then_some(width)
}

/// Return true when `mask` can be encoded directly as an immediate operand of
/// `Bitwise{And,Or,Xor}I64Immediate` on `architecture`.
pub(crate) fn bitwise_logical_immediate_supported(
    mask: u64,
    architecture: target::Architecture,
) -> bool {
    match architecture {
        target::Architecture::Aarch64 => {
            selected_instructions::instructions::aarch64_logical_immediate_encoding(mask).is_some()
        }
        target::Architecture::X86_64 => i32::try_from(mask as i64).is_ok(),
        target::Architecture::Wasm32 | target::Architecture::Wasm64 => false,
    }
}

struct ConstantEntry<'a> {
    value: semantic_vocabulary::ValueId,
    constant: IntegerValue,
    scalar_type: semantic_vocabulary::ClosedScalarType,
    block: semantic_vocabulary::BlockId,
    index: usize,
    row: &'a legalized_operations::LegalizedScalarInstruction,
    folded_into: Option<semantic_vocabulary::OperationId>,
}

#[derive(Clone, Copy)]
pub(crate) struct ImmediateCapabilities {
    pub architecture: target::Architecture,
    pub add_i64_immediate: bool,
    pub subtract_i64_immediate: bool,
    pub compare_i64_immediate: bool,
}

/// Function-wide table of fixed-width (`<= 64`-bit) integer and Boolean
/// constants used to select immediate arithmetic, shifts, bitmasks, and
/// comparisons in Stage 05 and elide single-use same-block constant
/// materializations when folded into their consumer.
#[derive(Default)]
pub(crate) struct ImmediateConstants<'a> {
    entries: Vec<ConstantEntry<'a>>,
    folded_constant_ops: Vec<semantic_vocabulary::OperationId>,
    add_i64_immediate: bool,
    scoped_ranges: super::scoped_ranges::ScopedValueRanges,
}

pub(crate) struct FoldedByteSubsliceIndex<'a> {
    pub immediate: u16,
    pub scalar_type: semantic_vocabulary::ClosedScalarType,
    pub folded_constant: Option<&'a legalized_operations::LegalizedScalarInstruction>,
}

struct FoldedBitwiseAndMask<'a> {
    other: semantic_vocabulary::ValueId,
    constant: semantic_vocabulary::ValueId,
    width: u8,
    folded_constant: Option<&'a legalized_operations::LegalizedScalarInstruction>,
}

struct FoldedBitwiseLogicalImmediate<'a> {
    other: semantic_vocabulary::ValueId,
    constant: semantic_vocabulary::ValueId,
    kind: SelectedInstructionKind,
    folded_constant: Option<&'a legalized_operations::LegalizedScalarInstruction>,
}

struct FoldedShiftImmediate<'a> {
    shift: u8,
    count_type: semantic_vocabulary::ClosedScalarType,
    folded_constant: Option<&'a legalized_operations::LegalizedScalarInstruction>,
}

struct FoldedExactAddSubImmediate<'a> {
    other: semantic_vocabulary::ValueId,
    constant: semantic_vocabulary::ValueId,
    constant_type: semantic_vocabulary::ClosedScalarType,
    constant_is_left: bool,
    is_add: bool,
    immediate: u16,
    folded_constant: Option<&'a legalized_operations::LegalizedScalarInstruction>,
}

struct FoldedPowerOfTwoShift<'a> {
    other: semantic_vocabulary::ValueId,
    constant: semantic_vocabulary::ValueId,
    constant_type: semantic_vocabulary::ClosedScalarType,
    shift: u8,
    is_divide: bool,
    folded_constant: Option<&'a legalized_operations::LegalizedScalarInstruction>,
}

struct FoldedPowerOfTwoRemainder<'a> {
    dividend: semantic_vocabulary::ValueId,
    constant: semantic_vocabulary::ValueId,
    constant_type: semantic_vocabulary::ClosedScalarType,
    shift: u8,
    folded_constant: Option<&'a legalized_operations::LegalizedScalarInstruction>,
}

pub(crate) struct FoldedStaticCompare<'a> {
    pub result: bool,
    pub folded_constant_value: Option<semantic_vocabulary::ValueId>,
    pub folded_constant: Option<&'a legalized_operations::LegalizedScalarInstruction>,
}

pub(crate) struct FoldedCompareImmediate<'a> {
    pub operand: semantic_vocabulary::ValueId,
    pub constant: semantic_vocabulary::ValueId,
    pub immediate: u16,
    pub invert_branch: bool,
    pub folded_constant: Option<&'a legalized_operations::LegalizedScalarInstruction>,
}

impl<'a> ImmediateConstants<'a> {
    #[cfg(test)]
    pub(crate) fn analyze(
        source: &'a legalized_operations::LegalizedScalarFunction,
        capabilities: ImmediateCapabilities,
        branch_suffix_starts: &[usize],
        pinned_values: &[semantic_vocabulary::ValueId],
        required_values: &crate::instruction_selection::selection::value_transport::RequiredValues,
        publication: Option<&target_vocabulary::NativeFunctionPublication>,
    ) -> Self {
        Self::analyze_with_aliases(
            source,
            capabilities,
            branch_suffix_starts,
            pinned_values,
            required_values,
            publication,
            None,
            &[],
            None,
        )
    }

    #[cfg(test)]
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn analyze_with_aliases(
        source: &'a legalized_operations::LegalizedScalarFunction,
        capabilities: ImmediateCapabilities,
        branch_suffix_starts: &[usize],
        pinned_values: &[semantic_vocabulary::ValueId],
        required_values: &crate::instruction_selection::selection::value_transport::RequiredValues,
        publication: Option<&target_vocabulary::NativeFunctionPublication>,
        byte_slice_aliases: Option<
            &crate::instruction_selection::selection::construction::scalar_graph::structural::aggregates::scalar_array::ByteSliceArrayAliasPlan,
        >,
        absorbed_branch_constants: &[semantic_vocabulary::OperationId],
        proved_ranges: Option<&'a operation_evidence::value_ranges::MachineValueRanges>,
    ) -> Self {
        Self::analyze_with_proved_ranges(
            source,
            capabilities,
            branch_suffix_starts,
            pinned_values,
            required_values,
            publication,
            byte_slice_aliases,
            absorbed_branch_constants,
            proved_ranges,
            None,
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn analyze_with_proved_ranges(
        source: &'a legalized_operations::LegalizedScalarFunction,
        capabilities: ImmediateCapabilities,
        branch_suffix_starts: &[usize],
        pinned_values: &[semantic_vocabulary::ValueId],
        required_values: &crate::instruction_selection::selection::value_transport::RequiredValues,
        publication: Option<&target_vocabulary::NativeFunctionPublication>,
        byte_slice_aliases: Option<
            &crate::instruction_selection::selection::construction::scalar_graph::structural::aggregates::scalar_array::ByteSliceArrayAliasPlan,
        >,
        absorbed_branch_constants: &[semantic_vocabulary::OperationId],
        proved_ranges: Option<&'a operation_evidence::value_ranges::MachineValueRanges>,
        all_proved_ranges: Option<&'a operation_evidence::value_ranges::ProvedValueRanges>,
    ) -> Self {
        let scoped_ranges = super::scoped_ranges::ScopedValueRanges::analyze(
            source,
            proved_ranges,
            all_proved_ranges,
        );
        let mut entries = Vec::new();
        let mut subslice_byte_places = Vec::new();
        for block in &source.blocks {
            for (index, row) in block.instructions.iter().enumerate() {
                if let LegalizedScalarInstructionKind::ByteSequenceSubslice { result, .. } =
                    &row.kind
                {
                    subslice_byte_places.push(result.place);
                }
                if crate::instruction_selection::selection::value_transport::is_dead_elidable_scalar(
                    row,
                    required_values,
                ) {
                    continue;
                }
                let LegalizedScalarInstructionKind::Constant(constant) = row.kind else {
                    continue;
                };
                let Some(result) = row.result else {
                    continue;
                };
                if fixed_integer_word(result.scalar_type).is_none()
                    && result.scalar_type != semantic_vocabulary::ClosedScalarType::Boolean
                {
                    continue;
                }
                entries.push(ConstantEntry {
                    value: result.value,
                    constant,
                    scalar_type: result.scalar_type,
                    block: block.id,
                    index,
                    row,
                    folded_into: None,
                });
            }
        }
        if entries.is_empty() {
            return Self {
                scoped_ranges,
                ..Self::default()
            };
        }
        entries.sort_unstable_by_key(|entry| entry.value);
        subslice_byte_places.sort_unstable();
        subslice_byte_places.dedup();

        let mut use_counts = vec![0u32; entries.len()];
        let mut single_consumer: Vec<
            Option<(
                semantic_vocabulary::BlockId,
                usize,
                semantic_vocabulary::OperationId,
            )>,
        > = vec![None; entries.len()];

        for value in pinned_values {
            if let Ok(slot) = entries.binary_search_by_key(value, |entry| entry.value) {
                use_counts[slot] = use_counts[slot].saturating_add(2);
            }
        }
        for (block_index, block) in source.blocks.iter().enumerate() {
            let branch_suffix = branch_suffix_starts[block_index];
            for (index, instruction) in block.instructions.iter().enumerate() {
                if crate::instruction_selection::selection::value_transport::is_dead_elidable_scalar(
                    instruction,
                    required_values,
                ) || crate::instruction_selection::selection::value_transport::is_pooled_scalar_array(
                    instruction,
                    publication,
                ) || absorbed_branch_constants
                    .binary_search(&instruction.operation)
                    .is_ok()
                    || (index >= branch_suffix
                        && super::super::control::boolean_constant_equality(source, instruction)
                            .is_some())
                    || byte_slice_aliases.is_some_and(|plan| {
                        plan.is_aliased_array(instruction.operation)
                            || (plan.is_elidable_read(instruction.operation)
                                && instruction
                                    .result
                                    .is_some_and(|res| !required_values.contains(&res.value)))
                    })
                {
                    continue;
                }
                instruction.visit_scalar_operands(|value| {
                    if let Ok(slot) = entries.binary_search_by_key(&value, |entry| entry.value) {
                        use_counts[slot] = use_counts[slot].saturating_add(1);
                        if use_counts[slot] == 1 {
                            single_consumer[slot] = Some((block.id, index, instruction.operation));
                        }
                    }
                });
            }
            visit_terminator_values(&block.terminator, |value| {
                if let Ok(slot) = entries.binary_search_by_key(&value, |entry| entry.value) {
                    use_counts[slot] = use_counts[slot].saturating_add(2);
                }
            });
        }

        let mut folded_constant_ops = Vec::new();
        for (block_index, block) in source.blocks.iter().enumerate() {
            let branch_suffix = branch_suffix_starts[block_index];
            for (index, instruction) in block.instructions.iter().enumerate() {
                if crate::instruction_selection::selection::value_transport::is_dead_elidable_scalar(
                    instruction,
                    required_values,
                ) || crate::instruction_selection::selection::value_transport::is_pooled_scalar_array(
                    instruction,
                    publication,
                ) || absorbed_branch_constants
                    .binary_search(&instruction.operation)
                    .is_ok()
                    || (index >= branch_suffix
                        && super::super::control::boolean_constant_equality(source, instruction)
                            .is_some())
                    || byte_slice_aliases.is_some_and(|plan| {
                        plan.is_aliased_array(instruction.operation)
                            || (plan.is_elidable_read(instruction.operation)
                                && instruction
                                    .result
                                    .is_some_and(|res| !required_values.contains(&res.value)))
                    })
                {
                    continue;
                }
                let is_branch_compare = index == branch_suffix
                    && super::super::control::boolean_constant_equality(source, instruction)
                        .is_none();
                let allow_static_compare =
                    !is_branch_compare || block.terminator.cleanup_calls().next().is_none();
                let Some(constant_value) = selected_constant_for(
                    instruction,
                    &entries,
                    capabilities,
                    is_branch_compare,
                    allow_static_compare,
                    &subslice_byte_places,
                    &scoped_ranges,
                ) else {
                    continue;
                };
                let Ok(slot) = entries.binary_search_by_key(&constant_value, |entry| entry.value)
                else {
                    continue;
                };
                if use_counts[slot] == 1
                    && single_consumer[slot] == Some((block.id, index, instruction.operation))
                    && entries[slot].block == block.id
                    && entries[slot].index < index
                    && entries[slot].row.ownership.is_empty()
                {
                    entries[slot].folded_into = Some(instruction.operation);
                    folded_constant_ops.push(entries[slot].row.operation);
                }
            }
        }
        folded_constant_ops.sort_unstable();
        Self {
            entries,
            folded_constant_ops,
            add_i64_immediate: capabilities.add_i64_immediate,
            scoped_ranges,
        }
    }

    pub(crate) fn byte_subslice_index(
        &self,
        operation: &legalized_operations::LegalizedScalarInstruction,
    ) -> Option<FoldedByteSubsliceIndex<'a>> {
        if !self.add_i64_immediate {
            return None;
        }
        let index = match &operation.kind {
            LegalizedScalarInstructionKind::ByteSequenceRead { source, index, .. }
            | LegalizedScalarInstructionKind::ByteSequenceWrite {
                destination: source,
                index,
                ..
            } if source.path.is_empty() => *index,
            _ => return None,
        };
        let entry = self.entry(index)?;
        let semantic_vocabulary::ClosedScalarType::Integer(integer) = entry.scalar_type else {
            return None;
        };
        if integer.sign() != IntegerSign::Unsigned || integer.bits() != 64 {
            return None;
        }
        let immediate = decode_u12(entry.constant)?;
        Some(FoldedByteSubsliceIndex {
            immediate,
            scalar_type: entry.scalar_type,
            folded_constant: (entry.folded_into == Some(operation.operation)).then_some(entry.row),
        })
    }

    #[inline]
    pub(crate) fn is_folded_constant(&self, operation: semantic_vocabulary::OperationId) -> bool {
        self.folded_constant_ops.binary_search(&operation).is_ok()
    }

    fn entry(&self, value: semantic_vocabulary::ValueId) -> Option<&ConstantEntry<'a>> {
        let slot = self
            .entries
            .binary_search_by_key(&value, |entry| entry.value)
            .ok()?;
        Some(&self.entries[slot])
    }

    fn bitwise_and_mask(
        &self,
        operation: &legalized_operations::LegalizedScalarInstruction,
        architecture: target::Architecture,
    ) -> Option<FoldedBitwiseAndMask<'a>> {
        let LegalizedScalarInstructionKind::BitwiseAnd { left, right } = operation.kind else {
            return None;
        };
        let result = operation.result?;
        fixed_integer_word(result.scalar_type)?;
        for (constant_value, other) in [(right, left), (left, right)] {
            let Some(entry) = self.entry(constant_value) else {
                continue;
            };
            if entry.scalar_type != result.scalar_type {
                continue;
            }
            let Some(mask) = decode_integer_constant_bits(entry.constant) else {
                continue;
            };
            let Some(width) = bitwise_and_mask_width(mask, architecture) else {
                continue;
            };
            return Some(FoldedBitwiseAndMask {
                other,
                constant: constant_value,
                width,
                folded_constant: (entry.folded_into == Some(operation.operation))
                    .then_some(entry.row),
            });
        }
        None
    }

    fn bitwise_logical_immediate(
        &self,
        operation: &legalized_operations::LegalizedScalarInstruction,
        architecture: target::Architecture,
    ) -> Option<FoldedBitwiseLogicalImmediate<'a>> {
        let (left, right, make_kind): (_, _, fn(u64) -> SelectedInstructionKind) = match operation
            .kind
        {
            LegalizedScalarInstructionKind::BitwiseAnd { left, right } => (left, right, |mask| {
                SelectedInstructionKind::BitwiseAndI64Immediate { mask }
            }),
            LegalizedScalarInstructionKind::BitwiseOr { left, right } => (left, right, |mask| {
                SelectedInstructionKind::BitwiseOrI64Immediate { mask }
            }),
            LegalizedScalarInstructionKind::BitwiseXor { left, right } => (left, right, |mask| {
                SelectedInstructionKind::BitwiseXorI64Immediate { mask }
            }),
            _ => return None,
        };
        let result = operation.result?;
        fixed_integer_word(result.scalar_type)?;
        for (constant_value, other) in [(right, left), (left, right)] {
            let Some(entry) = self.entry(constant_value) else {
                continue;
            };
            if entry.scalar_type != result.scalar_type {
                continue;
            }
            let Some(mask) = decode_integer_constant_bits(entry.constant) else {
                continue;
            };
            if !bitwise_logical_immediate_supported(mask, architecture) {
                continue;
            }
            return Some(FoldedBitwiseLogicalImmediate {
                other,
                constant: constant_value,
                kind: make_kind(mask),
                folded_constant: (entry.folded_into == Some(operation.operation))
                    .then_some(entry.row),
            });
        }
        None
    }

    fn shift_immediate(
        &self,
        operation: &legalized_operations::LegalizedScalarInstruction,
    ) -> Option<FoldedShiftImmediate<'a>> {
        let count = match operation.kind {
            LegalizedScalarInstructionKind::WrappingShiftLeft { count, .. }
            | LegalizedScalarInstructionKind::WrappingShiftRight { count, .. }
            | LegalizedScalarInstructionKind::ExactShiftLeft { count, .. }
            | LegalizedScalarInstructionKind::ExactShiftRight { count, .. } => count,
            _ => return None,
        };
        let result = operation.result?;
        let value_integer = fixed_integer_word(result.scalar_type)?;
        let entry = self.entry(count)?;
        fixed_integer_word(entry.scalar_type)?;
        let shift = decode_shift_constant(&operation.kind, value_integer.bits(), entry.constant)?;
        Some(FoldedShiftImmediate {
            shift,
            count_type: entry.scalar_type,
            folded_constant: (entry.folded_into == Some(operation.operation)).then_some(entry.row),
        })
    }

    fn exact_add_subtract_immediate(
        &self,
        operation: &legalized_operations::LegalizedScalarInstruction,
        capabilities: ImmediateCapabilities,
    ) -> Option<FoldedExactAddSubImmediate<'a>> {
        let (other, constant, entry, is_add, immediate, constant_is_left) =
            match_exact_add_subtract_immediate(operation, &self.entries, capabilities)?;
        Some(FoldedExactAddSubImmediate {
            other,
            constant,
            constant_type: entry.scalar_type,
            constant_is_left,
            is_add,
            immediate,
            folded_constant: (entry.folded_into == Some(operation.operation)).then_some(entry.row),
        })
    }

    fn power_of_two_multiply_or_divide(
        &self,
        operation: &legalized_operations::LegalizedScalarInstruction,
    ) -> Option<FoldedPowerOfTwoShift<'a>> {
        let (other, constant, entry, shift, is_divide) = match_power_of_two_multiply_or_divide(
            operation,
            &self.entries,
            &self.scoped_ranges,
        )?;
        Some(FoldedPowerOfTwoShift {
            other,
            constant,
            constant_type: entry.scalar_type,
            shift,
            is_divide,
            folded_constant: (entry.folded_into == Some(operation.operation)).then_some(entry.row),
        })
    }

    fn power_of_two_remainder(
        &self,
        operation: &legalized_operations::LegalizedScalarInstruction,
    ) -> Option<FoldedPowerOfTwoRemainder<'a>> {
        let (dividend, constant, entry, shift) =
            match_power_of_two_remainder(operation, &self.entries, &self.scoped_ranges)?;
        Some(FoldedPowerOfTwoRemainder {
            dividend,
            constant,
            constant_type: entry.scalar_type,
            shift,
            folded_constant: (entry.folded_into == Some(operation.operation)).then_some(entry.row),
        })
    }

    pub(crate) fn static_compare(
        &self,
        operation: &legalized_operations::LegalizedScalarInstruction,
    ) -> Option<FoldedStaticCompare<'a>> {
        let (result, folded_entry) =
            match_static_compare(operation, &self.entries, &self.scoped_ranges)?;
        let (folded_constant_value, folded_constant) = match folded_entry {
            Some(entry) => (
                Some(entry.value),
                (entry.folded_into == Some(operation.operation)).then_some(entry.row),
            ),
            None => (None, None),
        };
        Some(FoldedStaticCompare {
            result,
            folded_constant_value,
            folded_constant,
        })
    }

    pub(crate) fn compare_immediate(
        &self,
        operation: &legalized_operations::LegalizedScalarInstruction,
        capabilities: ImmediateCapabilities,
        is_branch_compare: bool,
    ) -> Option<FoldedCompareImmediate<'a>> {
        let (operand, constant, entry, immediate, invert_branch) =
            match_compare_immediate(operation, &self.entries, capabilities, is_branch_compare)?;
        Some(FoldedCompareImmediate {
            operand,
            constant,
            immediate,
            invert_branch,
            folded_constant: (entry.folded_into == Some(operation.operation)).then_some(entry.row),
        })
    }
}

fn decode_u12(value: IntegerValue) -> Option<u16> {
    match value {
        IntegerValue::Unsigned(v) if v <= 4095 => Some(v as u16),
        IntegerValue::Signed(v) if (0..=4095).contains(&v) => Some(v as u16),
        _ => None,
    }
}

fn decode_u12_plus_one(value: IntegerValue) -> Option<u16> {
    match value {
        IntegerValue::Unsigned(v) if v < 4095 => Some((v + 1) as u16),
        IntegerValue::Signed(v) if (-1..4095).contains(&v) => Some((v + 1) as u16),
        _ => None,
    }
}

fn decode_signed_u12_delta(value: IntegerValue) -> Option<(bool, u16)> {
    match value {
        IntegerValue::Unsigned(v) if v <= 4095 => Some((false, v as u16)),
        IntegerValue::Signed(v) if (0..=4095).contains(&v) => Some((false, v as u16)),
        IntegerValue::Signed(v) if (-4095..0).contains(&v) => Some((true, (-v) as u16)),
        _ => None,
    }
}

fn lookup_constant_entry<'b, 'a>(
    entries: &'b [ConstantEntry<'a>],
    value: semantic_vocabulary::ValueId,
) -> Option<&'b ConstantEntry<'a>> {
    let slot = entries
        .binary_search_by_key(&value, |entry| entry.value)
        .ok()?;
    Some(&entries[slot])
}

#[allow(clippy::type_complexity)]
fn match_exact_add_subtract_immediate<'b, 'a>(
    instruction: &legalized_operations::LegalizedScalarInstruction,
    entries: &'b [ConstantEntry<'a>],
    capabilities: ImmediateCapabilities,
) -> Option<(
    semantic_vocabulary::ValueId,
    semantic_vocabulary::ValueId,
    &'b ConstantEntry<'a>,
    bool,
    u16,
    bool,
)> {
    let LegalizedScalarInstructionKind::ExactBinary {
        operator,
        left,
        right,
        ..
    } = instruction.kind
    else {
        return None;
    };
    let is_add_op = match operator {
        legalized_operations::LegalizedExactIntegerOperator::Add => true,
        legalized_operations::LegalizedExactIntegerOperator::Subtract => false,
        _ => return None,
    };
    let result = instruction.result?;
    fixed_integer_word(result.scalar_type)?;
    let candidates: &[(
        semantic_vocabulary::ValueId,
        semantic_vocabulary::ValueId,
        bool,
    )] = if is_add_op {
        &[(right, left, false), (left, right, true)]
    } else {
        &[(right, left, false)]
    };
    for &(constant_value, other, constant_is_left) in candidates {
        let Some(entry) = lookup_constant_entry(entries, constant_value) else {
            continue;
        };
        if fixed_integer_word(entry.scalar_type).is_none() {
            continue;
        }
        let Some((is_neg, magnitude)) = decode_signed_u12_delta(entry.constant) else {
            continue;
        };
        let emit_add = is_add_op ^ is_neg;
        if emit_add && !capabilities.add_i64_immediate {
            continue;
        }
        if !emit_add && !capabilities.subtract_i64_immediate {
            continue;
        }
        return Some((
            other,
            constant_value,
            entry,
            emit_add,
            magnitude,
            constant_is_left,
        ));
    }
    None
}

#[allow(clippy::type_complexity)]
fn match_compare_immediate<'b, 'a>(
    instruction: &legalized_operations::LegalizedScalarInstruction,
    entries: &'b [ConstantEntry<'a>],
    capabilities: ImmediateCapabilities,
    is_branch_compare: bool,
) -> Option<(
    semantic_vocabulary::ValueId,
    semantic_vocabulary::ValueId,
    &'b ConstantEntry<'a>,
    u16,
    bool,
)> {
    let LegalizedScalarInstructionKind::Compare {
        predicate,
        operand_type,
        right_operand_type,
        left,
        right,
    } = instruction.kind
    else {
        return None;
    };
    let result = instruction.result?;
    if result.scalar_type != semantic_vocabulary::ClosedScalarType::Boolean
        || operand_type != right_operand_type
        || super::boolean_value::comparison_signedness(operand_type, predicate).is_none()
    {
        return None;
    }
    // Each candidate is `(constant_value, other_operand, plus_one_and_invert)`.
    // For branch compares on 64-bit normalized integer carriers:
    // - `k < x`  <=> `!(x < k + 1)` (`plus_one_and_invert = true`, flips branch polarity)
    // - `x <= k` <=> `x < k + 1`    (`plus_one_and_invert = true`, cancels LessOrEqual's swap)
    let candidates: &[(
        semantic_vocabulary::ValueId,
        semantic_vocabulary::ValueId,
        bool,
    )] = match predicate {
        legalized_operations::LegalizedScalarComparison::Equal => {
            &[(right, left, false), (left, right, false)]
        }
        legalized_operations::LegalizedScalarComparison::LessThan => {
            if is_branch_compare {
                &[(right, left, false), (left, right, true)]
            } else {
                &[(right, left, false)]
            }
        }
        legalized_operations::LegalizedScalarComparison::LessOrEqual => {
            if is_branch_compare {
                // Branch lowering swaps operands for `LessOrEqual` so `CompareI64(right, left)`
                // sets `<` when `right < left` (i.e. `!(left <= right)`).
                &[(left, right, false), (right, left, true)]
            } else {
                &[(right, left, false)]
            }
        }
    };
    for &(constant_value, other, plus_one_and_invert) in candidates {
        let Some(entry) = lookup_constant_entry(entries, constant_value) else {
            continue;
        };
        if entry.scalar_type != operand_type {
            continue;
        }
        let immediate = if plus_one_and_invert {
            if !matches!(
                operand_type,
                semantic_vocabulary::ClosedScalarType::Integer(_)
            ) {
                continue;
            }
            let Some(imm) = decode_u12_plus_one(entry.constant) else {
                continue;
            };
            imm
        } else {
            let Some(imm) = decode_u12(entry.constant) else {
                continue;
            };
            imm
        };
        if immediate != 0 && !capabilities.compare_i64_immediate {
            continue;
        }
        return Some((other, constant_value, entry, immediate, plus_one_and_invert));
    }
    None
}

fn decode_integer_constant_bits(value: IntegerValue) -> Option<u64> {
    match value {
        IntegerValue::Unsigned(bits) => u64::try_from(bits).ok(),
        IntegerValue::Signed(bits) => i64::try_from(bits).ok().map(|signed| signed as u64),
    }
}

fn decode_shift_constant(
    kind: &LegalizedScalarInstructionKind,
    value_bits: u16,
    count_value: IntegerValue,
) -> Option<u8> {
    match kind {
        LegalizedScalarInstructionKind::ExactShiftLeft { .. }
        | LegalizedScalarInstructionKind::ExactShiftRight { .. } => match count_value {
            IntegerValue::Unsigned(v) if v < u128::from(value_bits) => Some(v as u8),
            IntegerValue::Signed(v) if v >= 0 && v < i128::from(value_bits) => Some(v as u8),
            _ => None,
        },
        LegalizedScalarInstructionKind::WrappingShiftLeft { .. }
        | LegalizedScalarInstructionKind::WrappingShiftRight { .. } => match count_value {
            IntegerValue::Unsigned(v) => {
                let v = u64::try_from(v).ok()?;
                Some((v % u64::from(value_bits)) as u8)
            }
            IntegerValue::Signed(v) => {
                let v = i64::try_from(v).ok()?;
                Some(i128::from(v).rem_euclid(i128::from(value_bits)) as u8)
            }
        },
        _ => None,
    }
}

fn match_byte_subslice_index<'a>(
    instruction: &legalized_operations::LegalizedScalarInstruction,
    entries: &[ConstantEntry<'a>],
    capabilities: ImmediateCapabilities,
    subslice_byte_places: &[semantic_vocabulary::PlaceId],
) -> Option<semantic_vocabulary::ValueId> {
    if !capabilities.add_i64_immediate {
        return None;
    }
    let (source, index) = match &instruction.kind {
        LegalizedScalarInstructionKind::ByteSequenceRead { source, index, .. }
        | LegalizedScalarInstructionKind::ByteSequenceWrite {
            destination: source,
            index,
            ..
        } => (source, *index),
        _ => return None,
    };
    if !source.path.is_empty() || subslice_byte_places.binary_search(&source.place).is_err() {
        return None;
    }
    let entry = lookup_constant_entry(entries, index)?;
    let semantic_vocabulary::ClosedScalarType::Integer(integer) = entry.scalar_type else {
        return None;
    };
    if integer.sign() != IntegerSign::Unsigned || integer.bits() != 64 {
        return None;
    }
    decode_u12(entry.constant)?;
    Some(index)
}

fn decode_power_of_two_shift(value: IntegerValue, value_bits: u16) -> Option<u8> {
    let magnitude = match value {
        IntegerValue::Unsigned(v) if v >= 1 && v.is_power_of_two() => v,
        IntegerValue::Signed(v) if v >= 1 && (v as u128).is_power_of_two() => v as u128,
        _ => return None,
    };
    let shift = magnitude.trailing_zeros() as u8;
    (u16::from(shift) < value_bits && shift <= 63).then_some(shift)
}

fn value_range_of(
    operation: semantic_vocabulary::OperationId,
    value: semantic_vocabulary::ValueId,
    entries: &[ConstantEntry<'_>],
    scoped_ranges: &super::scoped_ranges::ScopedValueRanges,
) -> Option<operation_evidence::value_ranges::ValueRange> {
    if let Some(entry) = lookup_constant_entry(entries, value) {
        return operation_evidence::value_ranges::ValueRange::from_constant(entry.constant);
    }
    scoped_ranges.range_at_operation(operation, value)
}

#[allow(clippy::type_complexity)]
fn match_power_of_two_multiply_or_divide<'b, 'a>(
    instruction: &legalized_operations::LegalizedScalarInstruction,
    entries: &'b [ConstantEntry<'a>],
    scoped_ranges: &super::scoped_ranges::ScopedValueRanges,
) -> Option<(
    semantic_vocabulary::ValueId,
    semantic_vocabulary::ValueId,
    &'b ConstantEntry<'a>,
    u8,
    bool,
)> {
    let result = instruction.result?;
    let value_integer = fixed_integer_word(result.scalar_type)?;
    let (is_divide, candidates): (
        bool,
        [(semantic_vocabulary::ValueId, semantic_vocabulary::ValueId); 2],
    ) = match instruction.kind {
        LegalizedScalarInstructionKind::WrappingMultiply { left, right }
        | LegalizedScalarInstructionKind::ExactBinary {
            operator: legalized_operations::LegalizedExactIntegerOperator::Multiply,
            left,
            right,
            ..
        } => (false, [(right, left), (left, right)]),
        LegalizedScalarInstructionKind::ExactBinary {
            operator: legalized_operations::LegalizedExactIntegerOperator::Divide,
            left,
            right,
            ..
        }
        | LegalizedScalarInstructionKind::WrappingDivide { left, right, .. }
            if value_integer.sign() == IntegerSign::Unsigned
                || scoped_ranges
                    .range_at_operation(instruction.operation, left)
                    .is_some_and(operation_evidence::value_ranges::ValueRange::is_non_negative) =>
        {
            (true, [(right, left), (right, left)])
        }
        _ => return None,
    };
    let candidates = if is_divide {
        &candidates[..1]
    } else {
        &candidates[..]
    };
    for &(constant_value, other) in candidates {
        let Some(entry) = lookup_constant_entry(entries, constant_value) else {
            continue;
        };
        if entry.scalar_type != result.scalar_type {
            continue;
        }
        let Some(shift) = decode_power_of_two_shift(entry.constant, value_integer.bits()) else {
            continue;
        };
        return Some((other, constant_value, entry, shift, is_divide));
    }
    None
}

#[allow(clippy::type_complexity)]
fn match_power_of_two_remainder<'b, 'a>(
    instruction: &legalized_operations::LegalizedScalarInstruction,
    entries: &'b [ConstantEntry<'a>],
    scoped_ranges: &super::scoped_ranges::ScopedValueRanges,
) -> Option<(
    semantic_vocabulary::ValueId,
    semantic_vocabulary::ValueId,
    &'b ConstantEntry<'a>,
    u8,
)> {
    let result = instruction.result?;
    let value_integer = fixed_integer_word(result.scalar_type)?;
    if value_integer.sign() != IntegerSign::Signed {
        return None;
    }
    let (left, right) = match instruction.kind {
        LegalizedScalarInstructionKind::ExactBinary {
            operator: legalized_operations::LegalizedExactIntegerOperator::Remainder,
            left,
            right,
            ..
        }
        | LegalizedScalarInstructionKind::WrappingRemainder { left, right, .. } => (left, right),
        _ => return None,
    };
    if !scoped_ranges
        .range_at_operation(instruction.operation, left)
        .is_some_and(operation_evidence::value_ranges::ValueRange::is_non_negative)
    {
        return None;
    }
    let entry = lookup_constant_entry(entries, right)?;
    if entry.scalar_type != result.scalar_type {
        return None;
    }
    let shift = decode_power_of_two_shift(entry.constant, value_integer.bits())?;
    Some((left, right, entry, shift))
}

fn match_static_compare<'b, 'a>(
    instruction: &legalized_operations::LegalizedScalarInstruction,
    entries: &'b [ConstantEntry<'a>],
    scoped_ranges: &super::scoped_ranges::ScopedValueRanges,
) -> Option<(bool, Option<&'b ConstantEntry<'a>>)> {
    let LegalizedScalarInstructionKind::Compare {
        predicate,
        operand_type,
        right_operand_type,
        left,
        right,
    } = instruction.kind
    else {
        return None;
    };
    let result = instruction.result?;
    if result.scalar_type != semantic_vocabulary::ClosedScalarType::Boolean {
        return None;
    }
    let supported_operand = |ty: semantic_vocabulary::ClosedScalarType| {
        ty == semantic_vocabulary::ClosedScalarType::Boolean || fixed_integer_word(ty).is_some()
    };
    if !supported_operand(operand_type) || !supported_operand(right_operand_type) {
        return None;
    }
    if lookup_constant_entry(entries, left).is_some()
        && lookup_constant_entry(entries, right).is_some()
    {
        return None;
    }
    let left_range = value_range_of(instruction.operation, left, entries, scoped_ranges)?;
    let right_range = value_range_of(instruction.operation, right, entries, scoped_ranges)?;
    let decided = match predicate {
        legalized_operations::LegalizedScalarComparison::Equal => {
            left_range.compare_equal(right_range)?
        }
        legalized_operations::LegalizedScalarComparison::LessThan => {
            left_range.compare_less_than(right_range)?
        }
        legalized_operations::LegalizedScalarComparison::LessOrEqual => {
            left_range.compare_less_or_equal(right_range)?
        }
    };
    let folded_entry = lookup_constant_entry(entries, right)
        .or_else(|| lookup_constant_entry(entries, left));
    Some((decided, folded_entry))
}

fn selected_constant_for(
    instruction: &legalized_operations::LegalizedScalarInstruction,
    entries: &[ConstantEntry<'_>],
    capabilities: ImmediateCapabilities,
    is_branch_compare: bool,
    allow_static_compare: bool,
    subslice_byte_places: &[semantic_vocabulary::PlaceId],
    scoped_ranges: &super::scoped_ranges::ScopedValueRanges,
) -> Option<semantic_vocabulary::ValueId> {
    if let Some((_, constant, _, _, _, _)) =
        match_exact_add_subtract_immediate(instruction, entries, capabilities)
    {
        return Some(constant);
    }
    if let Some((_, constant, _, _, _)) =
        match_power_of_two_multiply_or_divide(instruction, entries, scoped_ranges)
    {
        return Some(constant);
    }
    if let Some((_, constant, _, _)) =
        match_power_of_two_remainder(instruction, entries, scoped_ranges)
    {
        return Some(constant);
    }
    if allow_static_compare
        && let Some((_, folded_entry)) = match_static_compare(instruction, entries, scoped_ranges)
    {
        return folded_entry.map(|entry| entry.value);
    }
    if let Some((_, constant, _, _, _)) =
        match_compare_immediate(instruction, entries, capabilities, is_branch_compare)
    {
        return Some(constant);
    }
    if let Some(constant) =
        match_byte_subslice_index(instruction, entries, capabilities, subslice_byte_places)
    {
        return Some(constant);
    }
    let result = instruction.result?;
    let value_integer = fixed_integer_word(result.scalar_type)?;
    let lookup = |value: semantic_vocabulary::ValueId| lookup_constant_entry(entries, value);
    match instruction.kind {
        LegalizedScalarInstructionKind::BitwiseAnd { left, right } => {
            for candidate in [right, left] {
                let Some(entry) = lookup(candidate) else {
                    continue;
                };
                if entry.scalar_type != result.scalar_type {
                    continue;
                }
                let Some(mask) = decode_integer_constant_bits(entry.constant) else {
                    continue;
                };
                if bitwise_and_mask_width(mask, capabilities.architecture).is_some()
                    || bitwise_logical_immediate_supported(mask, capabilities.architecture)
                {
                    return Some(candidate);
                }
            }
            None
        }
        LegalizedScalarInstructionKind::BitwiseOr { left, right }
        | LegalizedScalarInstructionKind::BitwiseXor { left, right } => {
            for candidate in [right, left] {
                let Some(entry) = lookup(candidate) else {
                    continue;
                };
                if entry.scalar_type != result.scalar_type {
                    continue;
                }
                let Some(mask) = decode_integer_constant_bits(entry.constant) else {
                    continue;
                };
                if bitwise_logical_immediate_supported(mask, capabilities.architecture) {
                    return Some(candidate);
                }
            }
            None
        }
        LegalizedScalarInstructionKind::WrappingShiftLeft { count, .. }
        | LegalizedScalarInstructionKind::WrappingShiftRight { count, .. }
        | LegalizedScalarInstructionKind::ExactShiftLeft { count, .. }
        | LegalizedScalarInstructionKind::ExactShiftRight { count, .. } => {
            let entry = lookup(count)?;
            fixed_integer_word(entry.scalar_type)?;
            decode_shift_constant(&instruction.kind, value_integer.bits(), entry.constant)?;
            Some(count)
        }
        _ => None,
    }
}

fn visit_call_values(
    call: &legalized_operations::LegalizedScalarCall,
    visit: &mut impl FnMut(semantic_vocabulary::ValueId),
) {
    for argument in &call.arguments {
        if let Some(value) = argument.scalar_source() {
            visit(value);
        }
        if let legalized_operations::LegalizedScalarArgument::Structural { indices, .. } = argument
        {
            for index in indices {
                visit(index.operand.value);
            }
        }
    }
}

fn visit_successor_values(
    successor: &legalized_operations::LegalizedScalarSuccessor,
    visit: &mut impl FnMut(semantic_vocabulary::ValueId),
) {
    for binding in &successor.bindings {
        visit(binding.argument);
    }
    for binding in &successor.structural_bindings {
        for index in &binding.indices {
            visit(index.operand.value);
        }
    }
}

pub(crate) fn visit_terminator_values(
    terminator: &legalized_operations::LegalizedScalarTerminator,
    mut visit: impl FnMut(semantic_vocabulary::ValueId),
) {
    use legalized_operations::{
        LegalizedScalarReturnValue, LegalizedScalarTerminator as Terminator,
    };
    for (_, call) in terminator.cleanup_calls() {
        visit_call_values(call, &mut visit);
    }
    match terminator {
        Terminator::InvokeNoNormal { call, .. } => visit_call_values(call, &mut visit),
        Terminator::ExternalCompletion { arguments, .. } => {
            for argument in arguments {
                visit(argument.source.source_value());
            }
        }
        Terminator::Return(returned) | Terminator::ReturnCleanup { returned, .. } => {
            if let LegalizedScalarReturnValue::Value { value, .. } = returned.value {
                visit(value);
            }
        }
        Terminator::Jump { successor, .. } => visit_successor_values(successor, &mut visit),
        Terminator::Conditional {
            condition,
            when_true,
            when_false,
            ..
        } => {
            visit(*condition);
            visit_successor_values(when_true, &mut visit);
            visit_successor_values(when_false, &mut visit);
        }
        Terminator::StructuralCase { cases, indices, .. } => {
            for index in indices {
                visit(index.operand.value);
            }
            for case in cases {
                for binding in &case.structural_bindings {
                    for index in &binding.indices {
                        visit(index.operand.value);
                    }
                }
            }
        }
        Terminator::EliminateEmpty { path, .. } => {
            for segment in path {
                if let Some((index, _)) = segment.runtime_index() {
                    visit(index);
                }
            }
        }
        Terminator::Crash { .. } => {}
        Terminator::PrivilegeExit {
            operands,
            restored_registers,
            ..
        } => {
            for value in operands {
                visit(*value);
            }
            if let Some(regs) = restored_registers {
                for index in &regs.indices {
                    visit(index.operand.value);
                }
            }
        }
    }
}

pub(crate) fn merged_operation_provenance(
    folded_constant: Option<&legalized_operations::LegalizedScalarInstruction>,
    operation: &legalized_operations::LegalizedScalarInstruction,
    values: Vec<semantic_vocabulary::ValueId>,
    obligations: Vec<semantic_vocabulary::ObligationId>,
) -> SelectedInstructionProvenance {
    let mut operations = Vec::with_capacity(if folded_constant.is_some() { 2 } else { 1 });
    let mut work =
        Vec::with_capacity(folded_constant.map_or(0, |row| row.work.len()) + operation.work.len());
    if let Some(constant_row) = folded_constant {
        operations.push(constant_row.operation);
        work.extend(constant_row.work.iter().copied());
    }
    operations.push(operation.operation);
    work.extend(operation.work.iter().copied());
    SelectedInstructionProvenance::from_data(
        selected_instructions::SelectedInstructionProvenanceData {
            operations,
            values,
            obligations,
            work,
            ..Default::default()
        },
    )
}

pub(crate) fn emit(
    function: usize,
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
    operation: &legalized_operations::LegalizedScalarInstruction,
    immediate_constants: &ImmediateConstants<'_>,
    builder: &mut Builder<'_>,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let invalid = || SelectedInstructionError::unsupported_shape(function);
    let result = operation.result.ok_or_else(invalid)?;
    let scalar_type = result.scalar_type;
    let constraints = builder.constraints;
    let normalized_result = |builder: &mut Builder<'_>,
                             normalization: SelectedInstructionKind,
                             raw: VirtualRegisterId|
     -> Result<VirtualRegisterId, SelectedInstructionError> {
        if normalization == SelectedInstructionKind::CopyI64 {
            Ok(raw)
        } else {
            let output = builder.register(result.value, result.definition_site, scalar_type)?;
            builder.emit_integer(
                normalization,
                crate::instruction_selection::selection::scalar_call_abi::normalization_constraint(
                    normalization,
                    &constraints.keys,
                ),
                &[raw, output],
                super::super::value_provenance(result.value),
            )?;
            Ok(output)
        }
    };
    Ok(match &operation.kind {
        LegalizedScalarInstructionKind::Constant(value) => {
            if scalar_type == semantic_vocabulary::ClosedScalarType::Boolean
                && !matches!(value, IntegerValue::Unsigned(0 | 1))
            {
                return Err(invalid());
            }
            if matches!(
                scalar_type,
                semantic_vocabulary::ClosedScalarType::IeeeFloat(
                    semantic_vocabulary::IeeeFloatFormat::Binary32
                )
            ) && !matches!(value, IntegerValue::Unsigned(bits) if *bits <= u128::from(u32::MAX))
                || matches!(
                    scalar_type,
                    semantic_vocabulary::ClosedScalarType::IeeeFloat(
                        semantic_vocabulary::IeeeFloatFormat::Binary64
                    )
                ) && !matches!(value, IntegerValue::Unsigned(bits) if *bits <= u128::from(u64::MAX))
            {
                return Err(invalid());
            }
            if scalar_type == semantic_vocabulary::ClosedScalarType::Boolean
                && !matches!(value, IntegerValue::Unsigned(0 | 1))
            {
                return Err(invalid());
            }
            let output = builder.register(result.value, result.definition_site, scalar_type)?;
            builder.emit_materialize_i64(
                *value,
                output,
                operation_provenance(operation, vec![result.value]),
            )?;
            output
        }
        LegalizedScalarInstructionKind::BitwiseAnd { left, right }
        | LegalizedScalarInstructionKind::BitwiseOr { left, right }
        | LegalizedScalarInstructionKind::BitwiseXor { left, right } => {
            if let Some(folded) =
                immediate_constants.bitwise_and_mask(operation, environment.target().architecture)
            {
                let (_, other_register, _, other_type) =
                    builder.resolve(folded.other).ok_or_else(invalid)?;
                if folded.folded_constant.is_none() {
                    let (_, _, _, constant_type) =
                        builder.resolve(folded.constant).ok_or_else(invalid)?;
                    if constant_type != scalar_type {
                        return Err(invalid());
                    }
                }
                if other_type != scalar_type || fixed_integer_word(scalar_type).is_none() {
                    return Err(invalid());
                }
                let output = builder.register(result.value, result.definition_site, scalar_type)?;
                builder.emit_integer(
                    SelectedInstructionKind::BitwiseAndI64Mask {
                        width: folded.width,
                    },
                    constraints.keys.extend_integer_word,
                    &[other_register, output],
                    merged_operation_provenance(
                        folded.folded_constant,
                        operation,
                        vec![*left, *right, result.value],
                        Vec::new(),
                    ),
                )?;
                return Ok(output);
            }
            if let Some(folded) = immediate_constants
                .bitwise_logical_immediate(operation, environment.target().architecture)
            {
                let (_, other_register, _, other_type) =
                    builder.resolve(folded.other).ok_or_else(invalid)?;
                if folded.folded_constant.is_none() {
                    let (_, _, _, constant_type) =
                        builder.resolve(folded.constant).ok_or_else(invalid)?;
                    if constant_type != scalar_type {
                        return Err(invalid());
                    }
                }
                if other_type != scalar_type || fixed_integer_word(scalar_type).is_none() {
                    return Err(invalid());
                }
                let output = builder.register(result.value, result.definition_site, scalar_type)?;
                builder.emit_integer(
                    folded.kind,
                    constraints.keys.extend_integer_word,
                    &[other_register, output],
                    merged_operation_provenance(
                        folded.folded_constant,
                        operation,
                        vec![*left, *right, result.value],
                        Vec::new(),
                    ),
                )?;
                return Ok(output);
            }
            let (_, left_register, _, left_type) = builder.resolve(*left).ok_or_else(invalid)?;
            let (_, right_register, _, right_type) = builder.resolve(*right).ok_or_else(invalid)?;
            if left_type != scalar_type
                || right_type != scalar_type
                || fixed_integer_word(scalar_type).is_none()
            {
                return Err(invalid());
            }
            let output = builder.register(result.value, result.definition_site, scalar_type)?;
            builder.emit_integer(
                match operation.kind {
                    LegalizedScalarInstructionKind::BitwiseOr { .. } => {
                        SelectedInstructionKind::BitwiseOrI64
                    }
                    LegalizedScalarInstructionKind::BitwiseXor { .. } => {
                        SelectedInstructionKind::BitwiseXorI64
                    }
                    _ => SelectedInstructionKind::BitwiseAndI64,
                },
                constraints.keys.subtract_i64,
                &[left_register, right_register, output],
                operation_provenance(operation, vec![*left, *right, result.value]),
            )?;
            output
        }
        LegalizedScalarInstructionKind::BitwiseNot { operand } => {
            let (_, input, _, operand_type) = builder.resolve(*operand).ok_or_else(invalid)?;
            if operand_type != scalar_type || fixed_integer_word(scalar_type).is_none() {
                return Err(invalid());
            }
            let raw = builder.register(result.value, result.definition_site, scalar_type)?;
            builder.emit_integer(
                SelectedInstructionKind::BitwiseNotI64,
                constraints.keys.copy_i64,
                &[input, raw],
                operation_provenance(operation, vec![*operand, result.value]),
            )?;
            let normalization = if matches!(scalar_type, semantic_vocabulary::ClosedScalarType::Integer(integer)
                    if integer.sign() == IntegerSign::Unsigned)
            {
                crate::instruction_selection::selection::scalar_call_abi::integer_carrier_normalization(scalar_type)
            } else {
                SelectedInstructionKind::CopyI64
            };
            normalized_result(builder, normalization, raw)?
        }
        LegalizedScalarInstructionKind::BitOp {
            operation: bit_op,
            operand,
        } => {
            let (_, input, _, operand_type) = builder.resolve(*operand).ok_or_else(invalid)?;
            if operand_type != scalar_type {
                return Err(invalid());
            }
            let semantic_vocabulary::ClosedScalarType::Integer(fixed) = scalar_type else {
                return Err(invalid());
            };
            if fixed.sign() != IntegerSign::Unsigned {
                return Err(invalid());
            }
            let (kind, constraint_key) = match (fixed.bits(), *bit_op) {
                (64, semantic_vocabulary::ScalarBitOperation::TrailingZeros) => (
                    SelectedInstructionKind::TrailingZerosU64,
                    constraints.keys.extend_integer_word,
                ),
                (32, semantic_vocabulary::ScalarBitOperation::TrailingZeros) => (
                    SelectedInstructionKind::TrailingZerosU32,
                    constraints.keys.extend_integer_word,
                ),
                (64, semantic_vocabulary::ScalarBitOperation::LeadingZeros) => (
                    SelectedInstructionKind::LeadingZerosU64,
                    constraints.keys.extend_integer_word,
                ),
                (32, semantic_vocabulary::ScalarBitOperation::LeadingZeros) => (
                    SelectedInstructionKind::LeadingZerosU32,
                    constraints.keys.extend_integer_word,
                ),
                (64, semantic_vocabulary::ScalarBitOperation::SwapBytes) => (
                    SelectedInstructionKind::SwapBytesU64,
                    constraints.keys.copy_i64,
                ),
                (32, semantic_vocabulary::ScalarBitOperation::SwapBytes) => (
                    SelectedInstructionKind::SwapBytesU32,
                    constraints.keys.copy_i64,
                ),
                _ => return Err(invalid()),
            };
            let output = builder.register(result.value, result.definition_site, scalar_type)?;
            builder.emit_integer(
                kind,
                constraint_key,
                &[input, output],
                operation_provenance(operation, vec![*operand, result.value]),
            )?;
            output
        }
        LegalizedScalarInstructionKind::SaturatingBinary {
            operator,
            left,
            right,
        } => {
            use legalized_operations::LegalizedSaturatingOperator as Operator;
            use semantic_vocabulary::{ClosedScalarType, IntegerCarrier};

            let (_, left_register, _, left_type) = builder.resolve(*left).ok_or_else(invalid)?;
            let (_, right_register, _, right_type) = builder.resolve(*right).ok_or_else(invalid)?;
            let ClosedScalarType::Integer(integer) = scalar_type else {
                return Err(invalid());
            };
            if left_type != scalar_type
                || right_type != scalar_type
                || integer.carrier() != IntegerCarrier::Fixed
                || integer.bits() > 64
            {
                return Err(invalid());
            }
            let carrier = SaturatingCarrier::from_integer(integer.as_checking()).unwrap_or(
                if integer.sign() == IntegerSign::Signed {
                    SaturatingCarrier::I64
                } else {
                    SaturatingCarrier::U64
                },
            );
            let mut provenance = operation_provenance(operation, vec![*left, *right, result.value]);
            let mut pinned = false;
            let (kind, constraint, scratch) = match *operator {
                Operator::Add | Operator::Subtract => saturating_add_or_subtract_selection(
                    *operator == Operator::Add,
                    carrier,
                    &constraints.keys,
                ),
                Operator::Multiply => (
                    SelectedInstructionKind::SaturatingMultiply { carrier },
                    saturating_multiply_selection(carrier, &constraints.keys),
                    BinaryScratch::Signed,
                ),
                Operator::Divide {
                    obligation,
                    accepted_fact,
                }
                | Operator::Remainder {
                    obligation,
                    accepted_fact,
                } => {
                    provenance.obligations.push(obligation);
                    pinned = environment.target().architecture == target::Architecture::X86_64;
                    saturating_division_selection(
                        matches!(operator, Operator::Divide { .. }),
                        carrier,
                        obligation,
                        accepted_fact,
                        &constraints.keys,
                        environment.target().architecture,
                    )
                }
            };
            let physical_type = ClosedScalarType::Integer(
                semantic_vocabulary::ClosedIntegerType::new(carrier.sign(), carrier.bits())
                    .map_err(|_| invalid())?,
            );
            let raw = builder.register(result.value, result.definition_site, physical_type)?;
            let [left_register, right_register] = binary_operands(
                builder,
                constraint,
                (*left, left_register),
                (*right, right_register),
            )?;
            let mut operands = vec![left_register, right_register, raw];
            scratch.append(builder, &mut operands)?;
            builder.emit_integer(kind, constraint, &operands, provenance)?;
            let raw = if pinned {
                builder.copy(raw, result.value, result.definition_site, physical_type)?
            } else {
                raw
            };
            if carrier.bits() == integer.bits() {
                raw
            } else {
                let limited = super::super::ValueSequence {
                    state: builder,
                    value: result.value,
                    site: result.definition_site,
                    provenance: super::super::value_provenance(result.value),
                }
                .clamp_saturating_word(raw, integer)?;
                builder.copy(limited, result.value, result.definition_site, scalar_type)?
            }
        }
        LegalizedScalarInstructionKind::TrappingBinary { form, left, right } => {
            let (_, left_register, _, left_type) = builder.resolve(*left).ok_or_else(invalid)?;
            let (_, right_register, _, right_type) = builder.resolve(*right).ok_or_else(invalid)?;
            let integer = fixed_integer_word(scalar_type).ok_or_else(invalid)?;
            if left_type != scalar_type
                || !carries_trapping(scalar_type, form.carrier)
                || !trapping_right_type(*form, scalar_type, right_type)
            {
                return Err(invalid());
            }
            let provenance = operation_provenance(operation, vec![*left, *right, result.value]);
            if form.carrier.bits() == integer.bits() {
                let output = builder.register(result.value, result.definition_site, scalar_type)?;
                let constraint = trapping_constraint(*form, &constraints.keys)?;
                let [left_register, right_register] = binary_operands(
                    builder,
                    constraint,
                    (*left, left_register),
                    (*right, right_register),
                )?;
                let scratch = instruction_scratch(builder, 3, IntegerSign::Unsigned)?;
                builder.emit_integer(
                    SelectedInstructionKind::TrappingInteger { form: *form },
                    constraint,
                    &[left_register, right_register, output, scratch],
                    provenance,
                )?;
                output
            } else {
                select_partial_trapping_binary(
                    builder,
                    &constraints.keys,
                    result,
                    integer,
                    *form,
                    (*left, left_register),
                    (*right, right_register),
                    provenance,
                )?
            }
        }
        LegalizedScalarInstructionKind::TrappingConvert {
            form,
            source,
            operand,
        } => {
            let (_, input, _, operand_type) = builder.resolve(*operand).ok_or_else(invalid)?;
            let integer = fixed_integer_word(scalar_type).ok_or_else(invalid)?;
            if !carries_trapping(scalar_type, form.carrier)
                || !carries_trapping(operand_type, *source)
                || form.operation
                    != (TrappingOperation::Convert {
                        source: source.sign(),
                    })
            {
                return Err(invalid());
            }
            let provenance = operation_provenance(operation, vec![*operand, result.value]);
            if form.carrier.bits() == integer.bits() {
                let output = builder.register(result.value, result.definition_site, scalar_type)?;
                let scratch = instruction_scratch(builder, 2, IntegerSign::Unsigned)?;
                builder.emit_integer(
                    SelectedInstructionKind::TrappingInteger { form: *form },
                    trapping_constraint(*form, &constraints.keys)?,
                    &[input, output, scratch],
                    provenance,
                )?;
                output
            } else {
                select_partial_trapping_convert(
                    builder,
                    &constraints.keys,
                    result,
                    integer,
                    *form,
                    input,
                    provenance,
                )?
            }
        }
        LegalizedScalarInstructionKind::WrappingRemainder {
            left,
            right,
            obligation,
            accepted_fact,
        }
        | LegalizedScalarInstructionKind::WrappingDivide {
            left,
            right,
            obligation,
            accepted_fact,
        } => {
            let divides = matches!(
                operation.kind,
                LegalizedScalarInstructionKind::WrappingDivide { .. }
            );
            if divides
                && let Some(folded) = immediate_constants.power_of_two_multiply_or_divide(operation)
            {
                let (_, other_register, _, other_type) =
                    builder.resolve(folded.other).ok_or_else(invalid)?;
                let constant_type = if folded.folded_constant.is_some() {
                    folded.constant_type
                } else {
                    builder.resolve(folded.constant).ok_or_else(invalid)?.3
                };
                if other_type != scalar_type
                    || constant_type != scalar_type
                    || fixed_integer_word(scalar_type).is_none()
                {
                    return Err(invalid());
                }
                let output = builder.register(result.value, result.definition_site, scalar_type)?;
                let (kind, key) = if folded.shift == 0 {
                    (SelectedInstructionKind::CopyI64, constraints.keys.copy_i64)
                } else {
                    (
                        SelectedInstructionKind::ShiftRightU64Immediate {
                            shift: folded.shift,
                        },
                        constraints.keys.extend_integer_word,
                    )
                };
                builder.emit_integer(
                    kind,
                    key,
                    &[other_register, output],
                    merged_operation_provenance(
                        folded.folded_constant,
                        operation,
                        vec![*left, *right, result.value],
                        vec![*obligation],
                    ),
                )?;
                return Ok(output);
            }
            if !divides
                && let Some(folded) = immediate_constants.power_of_two_remainder(operation)
            {
                return emit_folded_power_of_two_remainder(
                    function,
                    builder,
                    operation,
                    result,
                    *left,
                    *right,
                    *obligation,
                    folded,
                );
            }
            let (_, left_register, _, left_type) = builder.resolve(*left).ok_or_else(invalid)?;
            let (_, right_register, _, right_type) = builder.resolve(*right).ok_or_else(invalid)?;
            let integer = fixed_integer_word(scalar_type).ok_or_else(invalid)?;
            if left_type != scalar_type || right_type != scalar_type {
                return Err(invalid());
            }
            if !divides
                && let Some(output) = power_of_two_remainder(
                    builder,
                    operation,
                    result,
                    *left,
                    left_register,
                    *right,
                    *obligation,
                )?
            {
                return Ok(output);
            }
            let selection = WrappingDivision::of(divides, integer);
            let (kind, key) =
                selection.kind_and_key(*obligation, *accepted_fact, &constraints.keys);
            let raw = builder.register(result.value, result.definition_site, scalar_type)?;
            let [left_register, right_register] = binary_operands(
                builder,
                key,
                (*left, left_register),
                (*right, right_register),
            )?;
            let mut operands = vec![left_register, right_register, raw];
            let scratch = if selection == WrappingDivision::DivideU64 {
                BinaryScratch::ZeroHighHalf
            } else {
                BinaryScratch::Signed
            };
            scratch.on_x86(builder).append(builder, &mut operands)?;
            builder.emit_integer(
                kind,
                key,
                &operands,
                obligated_binary_provenance(operation, *left, *right, result.value, *obligation),
            )?;
            if selection != WrappingDivision::DivideSignedNarrow {
                if environment.target().architecture == target::Architecture::X86_64 {
                    builder.copy(raw, result.value, result.definition_site, scalar_type)?
                } else {
                    raw
                }
            } else {
                let output = builder.register(result.value, result.definition_site, scalar_type)?;
                let (kind, key) = crate::instruction_selection::selection::scalar_call_abi::integer_carrier_transfer(scalar_type, &constraints.keys);
                builder.emit_integer(
                    kind,
                    key,
                    &[raw, output],
                    super::super::value_provenance(result.value),
                )?;
                output
            }
        }
        LegalizedScalarInstructionKind::WrappingAdd { left, right }
        | LegalizedScalarInstructionKind::WrappingSubtract { left, right }
        | LegalizedScalarInstructionKind::WrappingMultiply { left, right } => {
            if let Some(folded) = immediate_constants.power_of_two_multiply_or_divide(operation) {
                let (_, other_register, _, other_type) =
                    builder.resolve(folded.other).ok_or_else(invalid)?;
                let constant_type = if folded.folded_constant.is_some() {
                    folded.constant_type
                } else {
                    builder.resolve(folded.constant).ok_or_else(invalid)?.3
                };
                if other_type != scalar_type
                    || constant_type != scalar_type
                    || fixed_integer_word(scalar_type).is_none()
                {
                    return Err(invalid());
                }
                let raw = builder.register(result.value, result.definition_site, scalar_type)?;
                let (kind, key) = if folded.shift == 0 {
                    (SelectedInstructionKind::CopyI64, constraints.keys.copy_i64)
                } else {
                    (
                        SelectedInstructionKind::ShiftLeftI64Immediate {
                            shift: folded.shift,
                        },
                        constraints.keys.extend_integer_word,
                    )
                };
                builder.emit_integer(
                    kind,
                    key,
                    &[other_register, raw],
                    merged_operation_provenance(
                        folded.folded_constant,
                        operation,
                        vec![*left, *right, result.value],
                        Vec::new(),
                    ),
                )?;
                let normalization =
                    crate::instruction_selection::selection::scalar_call_abi::integer_carrier_normalization(scalar_type);
                return normalized_result(builder, normalization, raw);
            }
            let (_, left_register, _, left_type) = builder.resolve(*left).ok_or_else(invalid)?;
            let (_, right_register, _, right_type) = builder.resolve(*right).ok_or_else(invalid)?;
            if left_type != scalar_type
                || right_type != scalar_type
                || fixed_integer_word(scalar_type).is_none()
            {
                return Err(invalid());
            }
            let (kind, key) = match operation.kind {
                LegalizedScalarInstructionKind::WrappingSubtract { .. } => (
                    SelectedInstructionKind::WrappingSubtractI64,
                    constraints.keys.subtract_i64,
                ),
                LegalizedScalarInstructionKind::WrappingMultiply { .. } => (
                    SelectedInstructionKind::WrappingMultiplyI64,
                    constraints.keys.multiply_i64,
                ),
                _ => (
                    SelectedInstructionKind::WrappingAddI64,
                    constraints.keys.add_i64,
                ),
            };
            let raw = builder.register(result.value, result.definition_site, scalar_type)?;
            let [left_register, right_register] = binary_operands(
                builder,
                key,
                (*left, left_register),
                (*right, right_register),
            )?;
            builder.emit_integer(
                kind,
                key,
                &[left_register, right_register, raw],
                operation_provenance(operation, vec![*left, *right, result.value]),
            )?;
            let normalization =
                crate::instruction_selection::selection::scalar_call_abi::integer_carrier_normalization(scalar_type);
            normalized_result(builder, normalization, raw)?
        }
        LegalizedScalarInstructionKind::WrappingShiftLeft { value, count }
        | LegalizedScalarInstructionKind::WrappingShiftRight { value, count }
        | LegalizedScalarInstructionKind::ExactShiftLeft { value, count, .. }
        | LegalizedScalarInstructionKind::ExactShiftRight { value, count, .. } => {
            let (_, value_register, _, resolved_value_type) =
                builder.resolve(*value).ok_or_else(invalid)?;
            let semantic_vocabulary::ClosedScalarType::Integer(value_integer) = scalar_type else {
                return Err(invalid());
            };
            let proof = match operation.kind {
                LegalizedScalarInstructionKind::ExactShiftLeft {
                    obligation,
                    accepted_fact,
                    ..
                }
                | LegalizedScalarInstructionKind::ExactShiftRight {
                    obligation,
                    accepted_fact,
                    ..
                } => Some((obligation, accepted_fact)),
                _ => None,
            };
            let left_shift = matches!(
                operation.kind,
                LegalizedScalarInstructionKind::WrappingShiftLeft { .. }
                    | LegalizedScalarInstructionKind::ExactShiftLeft { .. }
            );
            let signed = value_integer.sign() == IntegerSign::Signed;
            let normalization = if proof.is_some() {
                SelectedInstructionKind::CopyI64
            } else {
                crate::instruction_selection::selection::scalar_call_abi::integer_carrier_normalization(scalar_type)
            };
            if let Some(folded) = immediate_constants.shift_immediate(operation) {
                let count_type = if folded.folded_constant.is_some() {
                    folded.count_type
                } else {
                    builder.resolve(*count).ok_or_else(invalid)?.3
                };
                let semantic_vocabulary::ClosedScalarType::Integer(count_integer) = count_type
                else {
                    return Err(invalid());
                };
                if resolved_value_type != scalar_type
                    || value_integer.carrier() != semantic_vocabulary::IntegerCarrier::Fixed
                    || !(1..=64).contains(&value_integer.bits())
                    || count_integer.carrier() != semantic_vocabulary::IntegerCarrier::Fixed
                    || !(1..=64).contains(&count_integer.bits())
                {
                    return Err(invalid());
                }
                let (kind, key) = if folded.shift == 0 {
                    (SelectedInstructionKind::CopyI64, constraints.keys.copy_i64)
                } else if left_shift {
                    (
                        SelectedInstructionKind::ShiftLeftI64Immediate {
                            shift: folded.shift,
                        },
                        constraints.keys.extend_integer_word,
                    )
                } else if signed {
                    (
                        SelectedInstructionKind::ShiftRightI64Immediate {
                            shift: folded.shift,
                        },
                        constraints.keys.extend_integer_word,
                    )
                } else {
                    (
                        SelectedInstructionKind::ShiftRightU64Immediate {
                            shift: folded.shift,
                        },
                        constraints.keys.extend_integer_word,
                    )
                };
                let raw = builder.register(result.value, result.definition_site, scalar_type)?;
                builder.emit_integer(
                    kind,
                    key,
                    &[value_register, raw],
                    merged_operation_provenance(
                        folded.folded_constant,
                        operation,
                        vec![*value, *count, result.value],
                        proof
                            .map(|(obligation, _)| obligation)
                            .into_iter()
                            .collect(),
                    ),
                )?;
                return normalized_result(builder, normalization, raw);
            }
            let (_, mut count_register, count_site, count_type) =
                builder.resolve(*count).ok_or_else(invalid)?;
            let semantic_vocabulary::ClosedScalarType::Integer(count_integer) = count_type else {
                return Err(invalid());
            };
            if resolved_value_type != scalar_type
                || value_integer.carrier() != semantic_vocabulary::IntegerCarrier::Fixed
                || !(1..=64).contains(&value_integer.bits())
                || count_integer.carrier() != semantic_vocabulary::IntegerCarrier::Fixed
                || !(1..=64).contains(&count_integer.bits())
            {
                return Err(invalid());
            }
            if proof.is_none() && value_integer.bits() < 64 {
                count_register = super::super::ValueSequence {
                    state: builder,
                    value: *count,
                    site: count_site,
                    provenance: super::super::value_provenance(*count),
                }
                .wrapping_shift_count(
                    count_register,
                    count_integer.sign(),
                    value_integer.bits(),
                )?;
            }
            let kind = match (proof, left_shift) {
                (None, true) => SelectedInstructionKind::WrappingShiftLeftI64,
                (None, false) if signed => SelectedInstructionKind::WrappingShiftRightI64,
                (None, false) => SelectedInstructionKind::WrappingShiftRightU64,
                (Some((obligation, accepted_fact)), true) => {
                    SelectedInstructionKind::ExactShiftLeftI64 {
                        obligation,
                        accepted_fact,
                    }
                }
                (Some((obligation, accepted_fact)), false) if signed => {
                    SelectedInstructionKind::ExactShiftRightI64 {
                        obligation,
                        accepted_fact,
                    }
                }
                (Some((obligation, accepted_fact)), false) => {
                    SelectedInstructionKind::ExactShiftRightU64 {
                        obligation,
                        accepted_fact,
                    }
                }
            };
            let key = constraints.keys.shift_i64;
            let raw = builder.register(result.value, result.definition_site, scalar_type)?;
            let [value_register, count_register] = binary_operands(
                builder,
                key,
                (*value, value_register),
                (*count, count_register),
            )?;
            builder.emit_integer(
                kind,
                key,
                &[value_register, count_register, raw],
                SelectedInstructionProvenance::from_data(
                    selected_instructions::SelectedInstructionProvenanceData {
                        operations: vec![operation.operation],
                        values: vec![*value, *count, result.value],
                        obligations: proof
                            .map(|(obligation, _)| obligation)
                            .into_iter()
                            .collect(),
                        work: operation.work.clone(),
                        ..Default::default()
                    },
                ),
            )?;
            normalized_result(builder, normalization, raw)?
        }
        LegalizedScalarInstructionKind::ExactBinary {
            operator,
            left,
            right,
            obligation,
            accepted_fact,
        } => {
            let capabilities = ImmediateCapabilities {
                architecture: environment.target().architecture,
                add_i64_immediate: builder
                    .catalog
                    .constraint(constraints.keys.add_i64_immediate)
                    .is_some(),
                subtract_i64_immediate: builder
                    .catalog
                    .constraint(constraints.keys.subtract_i64_immediate)
                    .is_some(),
                compare_i64_immediate: builder
                    .catalog
                    .constraint(constraints.keys.compare_i64_immediate)
                    .is_some(),
            };
            if let Some(folded) =
                immediate_constants.exact_add_subtract_immediate(operation, capabilities)
            {
                let (_, other_register, _, other_type) =
                    builder.resolve(folded.other).ok_or_else(invalid)?;
                let constant_type = if folded.folded_constant.is_some() {
                    folded.constant_type
                } else {
                    builder.resolve(folded.constant).ok_or_else(invalid)?.3
                };
                let (left_type, right_type) = if folded.constant_is_left {
                    (constant_type, other_type)
                } else {
                    (other_type, constant_type)
                };
                let operands_match = if *operator
                    == legalized_operations::LegalizedExactIntegerOperator::Add
                {
                    matches!((scalar_type, left_type, right_type),
                        (semantic_vocabulary::ClosedScalarType::Integer(result), semantic_vocabulary::ClosedScalarType::Integer(left), semantic_vocabulary::ClosedScalarType::Integer(right))
                            if result.as_checking().admits_exact_add_operands(left.as_checking(), right.as_checking()))
                } else {
                    matches!((scalar_type, left_type, right_type),
                        (semantic_vocabulary::ClosedScalarType::Integer(result), semantic_vocabulary::ClosedScalarType::Integer(left), semantic_vocabulary::ClosedScalarType::Integer(right))
                            if result.as_checking().admits_exact_subtract_operands(left.as_checking(), right.as_checking()))
                };
                if !operands_match {
                    return Err(invalid());
                }
                let output = builder.register(result.value, result.definition_site, scalar_type)?;
                let immediate = IntegerValue::Unsigned(u128::from(folded.immediate));
                let (kind, key) = if folded.is_add {
                    (
                        SelectedInstructionKind::ExactAddI64Immediate {
                            immediate,
                            obligation: *obligation,
                            accepted_fact: *accepted_fact,
                        },
                        constraints.keys.add_i64_immediate,
                    )
                } else {
                    (
                        SelectedInstructionKind::ExactSubtractI64Immediate {
                            immediate,
                            obligation: *obligation,
                            accepted_fact: *accepted_fact,
                        },
                        constraints.keys.subtract_i64_immediate,
                    )
                };
                builder.emit_integer(
                    kind,
                    key,
                    &[other_register, output],
                    merged_operation_provenance(
                        folded.folded_constant,
                        operation,
                        vec![*left, *right, result.value],
                        vec![*obligation],
                    ),
                )?;
                return Ok(output);
            }
            if let Some(folded) = immediate_constants.power_of_two_multiply_or_divide(operation) {
                let (_, other_register, _, other_type) =
                    builder.resolve(folded.other).ok_or_else(invalid)?;
                let constant_type = if folded.folded_constant.is_some() {
                    folded.constant_type
                } else {
                    builder.resolve(folded.constant).ok_or_else(invalid)?.3
                };
                if other_type != scalar_type
                    || constant_type != scalar_type
                    || fixed_integer_word(scalar_type).is_none()
                {
                    return Err(invalid());
                }
                let output = builder.register(result.value, result.definition_site, scalar_type)?;
                let (kind, key) = if folded.shift == 0 {
                    (SelectedInstructionKind::CopyI64, constraints.keys.copy_i64)
                } else if folded.is_divide {
                    (
                        SelectedInstructionKind::ShiftRightU64Immediate {
                            shift: folded.shift,
                        },
                        constraints.keys.extend_integer_word,
                    )
                } else {
                    (
                        SelectedInstructionKind::ShiftLeftI64Immediate {
                            shift: folded.shift,
                        },
                        constraints.keys.extend_integer_word,
                    )
                };
                builder.emit_integer(
                    kind,
                    key,
                    &[other_register, output],
                    merged_operation_provenance(
                        folded.folded_constant,
                        operation,
                        vec![*left, *right, result.value],
                        vec![*obligation],
                    ),
                )?;
                return Ok(output);
            }
            if let Some(folded) = immediate_constants.power_of_two_remainder(operation) {
                return emit_folded_power_of_two_remainder(
                    function,
                    builder,
                    operation,
                    result,
                    *left,
                    *right,
                    *obligation,
                    folded,
                );
            }
            let (_, left_register, _, left_type) = builder.resolve(*left).ok_or_else(invalid)?;
            let (_, right_register, _, right_type) = builder.resolve(*right).ok_or_else(invalid)?;
            let operands_match = if *operator
                == legalized_operations::LegalizedExactIntegerOperator::Add
            {
                matches!((scalar_type, left_type, right_type),
                    (semantic_vocabulary::ClosedScalarType::Integer(result), semantic_vocabulary::ClosedScalarType::Integer(left), semantic_vocabulary::ClosedScalarType::Integer(right))
                        if result.as_checking().admits_exact_add_operands(left.as_checking(), right.as_checking()))
            } else if *operator == legalized_operations::LegalizedExactIntegerOperator::Subtract {
                matches!((scalar_type, left_type, right_type),
                    (semantic_vocabulary::ClosedScalarType::Integer(result), semantic_vocabulary::ClosedScalarType::Integer(left), semantic_vocabulary::ClosedScalarType::Integer(right))
                        if result.as_checking().admits_exact_subtract_operands(left.as_checking(), right.as_checking()))
            } else {
                left_type == scalar_type && right_type == scalar_type
            };
            if !operands_match {
                return Err(invalid());
            }
            let divide_operator = matches!(
                *operator,
                legalized_operations::LegalizedExactIntegerOperator::Divide
                    | legalized_operations::LegalizedExactIntegerOperator::Remainder
            );
            if divide_operator && fixed_integer_word(scalar_type).is_none() {
                return Err(invalid());
            }
            let unsigned_divide = divide_operator
                && scalar_type
                    == semantic_vocabulary::ClosedScalarType::Integer(
                        semantic_vocabulary::ClosedIntegerType::new(IntegerSign::Unsigned, 64)
                            .map_err(|_| invalid())?,
                    );
            if *operator == legalized_operations::LegalizedExactIntegerOperator::Remainder
                && let Some(output) = power_of_two_remainder(
                    builder,
                    operation,
                    result,
                    *left,
                    left_register,
                    *right,
                    *obligation,
                )?
            {
                return Ok(output);
            }
            let (kind, key) = match operator {
                legalized_operations::LegalizedExactIntegerOperator::Divide => {
                    if unsigned_divide {
                        (
                            SelectedInstructionKind::ExactDivideU64 {
                                obligation: *obligation,
                                accepted_fact: *accepted_fact,
                            },
                            constraints.keys.divide_u64,
                        )
                    } else {
                        (
                            SelectedInstructionKind::ExactDivideI64 {
                                obligation: *obligation,
                                accepted_fact: *accepted_fact,
                            },
                            constraints.keys.divide_i64,
                        )
                    }
                }
                legalized_operations::LegalizedExactIntegerOperator::Remainder => {
                    if unsigned_divide {
                        (
                            SelectedInstructionKind::ExactRemainderU64 {
                                obligation: *obligation,
                                accepted_fact: *accepted_fact,
                            },
                            constraints.keys.remainder_u64,
                        )
                    } else {
                        (
                            SelectedInstructionKind::ExactRemainderI64 {
                                obligation: *obligation,
                                accepted_fact: *accepted_fact,
                            },
                            constraints.keys.remainder_i64,
                        )
                    }
                }
                legalized_operations::LegalizedExactIntegerOperator::Add => (
                    SelectedInstructionKind::ExactAddI64 {
                        obligation: *obligation,
                        accepted_fact: *accepted_fact,
                    },
                    constraints.keys.add_i64,
                ),
                legalized_operations::LegalizedExactIntegerOperator::Subtract => (
                    SelectedInstructionKind::ExactSubtractI64 {
                        obligation: *obligation,
                        accepted_fact: *accepted_fact,
                    },
                    constraints.keys.subtract_i64,
                ),
                legalized_operations::LegalizedExactIntegerOperator::Multiply => (
                    SelectedInstructionKind::ExactMultiplyI64 {
                        obligation: *obligation,
                        accepted_fact: *accepted_fact,
                    },
                    constraints.keys.multiply_i64,
                ),
            };
            let output = builder.register(result.value, result.definition_site, scalar_type)?;
            let [left_register, right_register] = binary_operands(
                builder,
                key,
                (*left, left_register),
                (*right, right_register),
            )?;
            let mut operands = vec![left_register, right_register, output];
            if divide_operator {
                let scratch = if unsigned_divide
                    && *operator == legalized_operations::LegalizedExactIntegerOperator::Divide
                {
                    BinaryScratch::ZeroHighHalf
                } else {
                    BinaryScratch::Signed
                };
                scratch.on_x86(builder).append(builder, &mut operands)?;
            }
            builder.emit_integer(
                kind,
                key,
                &operands,
                obligated_binary_provenance(operation, *left, *right, result.value, *obligation),
            )?;
            if divide_operator && environment.target().architecture == target::Architecture::X86_64
            {
                builder.copy(output, result.value, result.definition_site, scalar_type)?
            } else {
                output
            }
        }
        _ => return Err(invalid()),
    })
}

#[allow(clippy::too_many_arguments)]
fn emit_folded_power_of_two_remainder(
    function: usize,
    builder: &mut Builder<'_>,
    operation: &legalized_operations::LegalizedScalarInstruction,
    result: legalized_operations::LegalizedValueDefinition,
    left: semantic_vocabulary::ValueId,
    right: semantic_vocabulary::ValueId,
    obligation: semantic_vocabulary::ObligationId,
    folded: FoldedPowerOfTwoRemainder<'_>,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let invalid = || SelectedInstructionError::unsupported_shape(function);
    let scalar_type = result.scalar_type;
    let (_, dividend_register, _, dividend_type) =
        builder.resolve(folded.dividend).ok_or_else(invalid)?;
    let constant_type = if folded.folded_constant.is_some() {
        folded.constant_type
    } else {
        builder.resolve(folded.constant).ok_or_else(invalid)?.3
    };
    if dividend_type != scalar_type
        || constant_type != scalar_type
        || fixed_integer_word(scalar_type).is_none()
    {
        return Err(invalid());
    }
    let provenance = merged_operation_provenance(
        folded.folded_constant,
        operation,
        vec![left, right, result.value],
        vec![obligation],
    );
    let output = builder.register(result.value, result.definition_site, scalar_type)?;
    if folded.shift == 0 {
        builder.emit_materialize_i64(IntegerValue::Unsigned(0), output, provenance)?;
        return Ok(output);
    }
    let mask = (1u64 << folded.shift) - 1;
    if let Some(width) = bitwise_and_mask_width(mask, builder.environment.target().architecture) {
        builder.emit_integer(
            SelectedInstructionKind::BitwiseAndI64Mask { width },
            builder.constraints.keys.extend_integer_word,
            &[dividend_register, output],
            provenance,
        )?;
        return Ok(output);
    }
    let mask_register = instruction_scratch(builder, 0, IntegerSign::Unsigned)?;
    builder.emit_materialize_i64(
        IntegerValue::Unsigned(u128::from(mask)),
        mask_register,
        provenance.clone(),
    )?;
    builder.emit_integer(
        SelectedInstructionKind::BitwiseAndI64,
        builder.constraints.keys.subtract_i64,
        &[dividend_register, mask_register, output],
        provenance,
    )?;
    Ok(output)
}

fn power_of_two_remainder(
    builder: &mut Builder<'_>,
    operation: &legalized_operations::LegalizedScalarInstruction,
    result: legalized_operations::LegalizedValueDefinition,
    left: semantic_vocabulary::ValueId,
    left_register: VirtualRegisterId,
    right: semantic_vocabulary::ValueId,
    obligation: semantic_vocabulary::ObligationId,
) -> Result<Option<VirtualRegisterId>, SelectedInstructionError> {
    if !matches!(result.scalar_type, semantic_vocabulary::ClosedScalarType::Integer(integer)
        if integer.sign() == IntegerSign::Unsigned && integer.carrier() == semantic_vocabulary::IntegerCarrier::Fixed)
    {
        return Ok(None);
    }
    let Ok(slot) = builder
        .remainder_masks
        .binary_search_by_key(&right, |(value, _)| *value)
    else {
        return Ok(None);
    };
    let mask = builder.remainder_masks[slot].1;
    let provenance = obligated_binary_provenance(operation, left, right, result.value, obligation);
    let output = builder.register(result.value, result.definition_site, result.scalar_type)?;
    if let Some(width) = bitwise_and_mask_width(mask, builder.environment.target().architecture) {
        builder.emit_integer(
            SelectedInstructionKind::BitwiseAndI64Mask { width },
            builder.constraints.keys.extend_integer_word,
            &[left_register, output],
            provenance,
        )?;
        return Ok(Some(output));
    }
    let mask_register = instruction_scratch(builder, 0, IntegerSign::Unsigned)?;
    builder.emit_materialize_i64(
        IntegerValue::Unsigned(u128::from(mask)),
        mask_register,
        provenance.clone(),
    )?;
    builder.emit_integer(
        SelectedInstructionKind::BitwiseAndI64,
        builder.constraints.keys.subtract_i64,
        &[left_register, mask_register, output],
        provenance,
    )?;
    Ok(Some(output))
}

fn binary_operands(
    builder: &mut Builder<'_>,
    key: RegisterConstraintKey,
    left: (semantic_vocabulary::ValueId, VirtualRegisterId),
    right: (semantic_vocabulary::ValueId, VirtualRegisterId),
) -> Result<[VirtualRegisterId; 2], SelectedInstructionError> {
    let row = super::super::row(builder.catalog, key)?;
    let inputs = row
        .operands
        .get(..2)
        .ok_or_else(SelectedInstructionError::custody)?;
    if inputs
        .iter()
        .any(|operand| operand.access != register_model::RegisterOperandAccess::Use)
    {
        return Err(SelectedInstructionError::custody());
    }
    let pinned = [
        inputs[0].fixed_view.is_some(),
        inputs[1].fixed_view.is_some(),
    ];
    let distinct = row.operands.iter().any(|operand| operand.early_clobber);
    let mut registers = [left.1, right.1];
    for (index, (value, register)) in [left, right].into_iter().enumerate() {
        if pinned[index] || index == 1 && distinct && registers[0] == registers[1] {
            let (_, _, site, scalar_type) = builder
                .resolve(value)
                .ok_or_else(SelectedInstructionError::custody)?;
            registers[index] = builder.copy(register, value, site, scalar_type)?;
        }
    }
    Ok(registers)
}

fn obligated_binary_provenance(
    operation: &legalized_operations::LegalizedScalarInstruction,
    left: semantic_vocabulary::ValueId,
    right: semantic_vocabulary::ValueId,
    result: semantic_vocabulary::ValueId,
    obligation: semantic_vocabulary::ObligationId,
) -> SelectedInstructionProvenance {
    SelectedInstructionProvenance::from_data(
        selected_instructions::SelectedInstructionProvenanceData {
            operations: vec![operation.operation],
            values: vec![left, right, result],
            obligations: vec![obligation],
            work: operation.work.clone(),
            ..Default::default()
        },
    )
}

fn carries_trapping(
    scalar_type: semantic_vocabulary::ClosedScalarType,
    carrier: SaturatingCarrier,
) -> bool {
    let Some(integer) = fixed_integer_word(scalar_type) else {
        return false;
    };
    let expected = SaturatingCarrier::from_integer(integer.as_checking()).unwrap_or(
        if integer.sign() == IntegerSign::Signed {
            SaturatingCarrier::I64
        } else {
            SaturatingCarrier::U64
        },
    );
    expected == carrier
}

#[allow(clippy::too_many_arguments)]
fn select_partial_trapping_binary(
    builder: &mut Builder<'_>,
    keys: &SelectedConstraintKeys,
    result: legalized_operations::LegalizedValueDefinition,
    integer: semantic_vocabulary::ClosedIntegerType,
    form: TrappingForm,
    left: (semantic_vocabulary::ValueId, VirtualRegisterId),
    right: (semantic_vocabulary::ValueId, VirtualRegisterId),
    provenance: SelectedInstructionProvenance,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let physical_type = semantic_vocabulary::ClosedScalarType::Integer(
        semantic_vocabulary::ClosedIntegerType::new(form.carrier.sign(), 64)
            .map_err(|_| SelectedInstructionError::custody())?,
    );
    if matches!(
        form.operation,
        TrappingOperation::ShiftLeft | TrappingOperation::ShiftRight
    ) {
        emit_partial_trapping_shift_count_check(
            builder,
            keys,
            integer.bits(),
            right.1,
            provenance.clone(),
        )?;
    }
    if form.operation == TrappingOperation::Remainder && integer.sign() == IntegerSign::Signed {
        // Signed partial-width `MIN % -1` traps just like `MIN / -1`, even though
        // the 64-bit remainder is 0. Checking the 64-bit quotient against the
        // partial-width signed range traps on `right == 0` and `MIN / -1`.
        let div_form = TrappingForm {
            operation: TrappingOperation::Divide,
            carrier: SaturatingCarrier::I64,
        };
        let div_constraint = trapping_constraint(div_form, keys)?;
        let [div_left, div_right] = binary_operands(builder, div_constraint, left, right)?;
        let div_raw = builder.register(result.value, result.definition_site, physical_type)?;
        let div_scratch = instruction_scratch(builder, 3, IntegerSign::Unsigned)?;
        builder.emit_integer(
            SelectedInstructionKind::TrappingInteger { form: div_form },
            div_constraint,
            &[div_left, div_right, div_raw, div_scratch],
            provenance.clone(),
        )?;
        let div_unpinned =
            builder.copy(div_raw, result.value, result.definition_site, physical_type)?;
        emit_partial_trapping_range_check(
            builder,
            keys,
            integer,
            div_unpinned,
            provenance.clone(),
        )?;
    }
    let constraint = trapping_constraint(form, keys)?;
    let [left_register, right_register] = binary_operands(builder, constraint, left, right)?;
    let raw = builder.register(result.value, result.definition_site, physical_type)?;
    let scratch = instruction_scratch(builder, 3, IntegerSign::Unsigned)?;
    builder.emit_integer(
        SelectedInstructionKind::TrappingInteger { form },
        constraint,
        &[left_register, right_register, raw, scratch],
        provenance.clone(),
    )?;
    let raw = builder.copy(raw, result.value, result.definition_site, physical_type)?;
    let needs_range_check = matches!(
        (integer.sign(), form.operation),
        (
            IntegerSign::Unsigned,
            TrappingOperation::Add | TrappingOperation::Multiply | TrappingOperation::ShiftLeft,
        ) | (
            IntegerSign::Signed,
            TrappingOperation::Add
                | TrappingOperation::Subtract
                | TrappingOperation::Multiply
                | TrappingOperation::Divide
                | TrappingOperation::ShiftLeft,
        )
    );
    if needs_range_check {
        emit_partial_trapping_range_check(builder, keys, integer, raw, provenance)?;
    }
    builder.copy(
        raw,
        result.value,
        result.definition_site,
        result.scalar_type,
    )
}

fn select_partial_trapping_convert(
    builder: &mut Builder<'_>,
    keys: &SelectedConstraintKeys,
    result: legalized_operations::LegalizedValueDefinition,
    integer: semantic_vocabulary::ClosedIntegerType,
    form: TrappingForm,
    input: VirtualRegisterId,
    provenance: SelectedInstructionProvenance,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let physical_type = semantic_vocabulary::ClosedScalarType::Integer(
        semantic_vocabulary::ClosedIntegerType::new(form.carrier.sign(), 64)
            .map_err(|_| SelectedInstructionError::custody())?,
    );
    let raw = builder.register(result.value, result.definition_site, physical_type)?;
    let scratch = instruction_scratch(builder, 2, IntegerSign::Unsigned)?;
    builder.emit_integer(
        SelectedInstructionKind::TrappingInteger { form },
        trapping_constraint(form, keys)?,
        &[input, raw, scratch],
        provenance.clone(),
    )?;
    let raw = builder.copy(raw, result.value, result.definition_site, physical_type)?;
    emit_partial_trapping_range_check(builder, keys, integer, raw, provenance)?;
    builder.copy(
        raw,
        result.value,
        result.definition_site,
        result.scalar_type,
    )
}

fn emit_partial_trapping_shift_count_check(
    builder: &mut Builder<'_>,
    keys: &SelectedConstraintKeys,
    bits: u16,
    count_register: VirtualRegisterId,
    provenance: SelectedInstructionProvenance,
) -> Result<(), SelectedInstructionError> {
    // Shift counts <= 64 bits are zero- or sign-extended to 64 bits, so adding
    // `u64::MAX - (bits - 1)` overflows u64 iff `count < 0` or `count >= bits`.
    let count_bias = u64::MAX - u64::from(bits - 1);
    let bias_register = instruction_scratch(builder, 0, IntegerSign::Unsigned)?;
    builder.emit_materialize_i64(
        IntegerValue::Unsigned(u128::from(count_bias)),
        bias_register,
        provenance.clone(),
    )?;
    let check_form = TrappingForm {
        operation: TrappingOperation::Add,
        carrier: SaturatingCarrier::U64,
    };
    let check_output = instruction_scratch(builder, 2, IntegerSign::Unsigned)?;
    let check_scratch = instruction_scratch(builder, 3, IntegerSign::Unsigned)?;
    builder.emit_integer(
        SelectedInstructionKind::TrappingInteger { form: check_form },
        trapping_constraint(check_form, keys)?,
        &[count_register, bias_register, check_output, check_scratch],
        provenance,
    )
}

fn emit_partial_trapping_range_check(
    builder: &mut Builder<'_>,
    keys: &SelectedConstraintKeys,
    integer: semantic_vocabulary::ClosedIntegerType,
    raw: VirtualRegisterId,
    provenance: SelectedInstructionProvenance,
) -> Result<(), SelectedInstructionError> {
    let bits = integer.bits();
    if integer.sign() == IntegerSign::Unsigned {
        // `raw + (u64::MAX << bits)` overflows u64 iff `raw > (1 << bits) - 1`.
        let upper_bias = u64::MAX << bits;
        let bias_register = instruction_scratch(builder, 0, IntegerSign::Unsigned)?;
        builder.emit_materialize_i64(
            IntegerValue::Unsigned(u128::from(upper_bias)),
            bias_register,
            provenance.clone(),
        )?;
        let check_form = TrappingForm {
            operation: TrappingOperation::Add,
            carrier: SaturatingCarrier::U64,
        };
        let check_output = instruction_scratch(builder, 2, IntegerSign::Unsigned)?;
        let check_scratch = instruction_scratch(builder, 3, IntegerSign::Unsigned)?;
        builder.emit_integer(
            SelectedInstructionKind::TrappingInteger { form: check_form },
            trapping_constraint(check_form, keys)?,
            &[raw, bias_register, check_output, check_scratch],
            provenance,
        )
    } else {
        // For signed `i<W>` (`1 <= W <= 63`), `bias = i64::MAX - ((1 << (W - 1)) - 1)`.
        // `raw + bias` overflows i64 iff `raw > max(i<W>)`, and `raw - bias`
        // overflows i64 iff `raw < min(i<W>)`.
        let max_signed = (1_i64 << (bits - 1)) - 1;
        let signed_bias = (i64::MAX - max_signed) as u64;
        let bias_register = instruction_scratch(builder, 0, IntegerSign::Signed)?;
        builder.emit_materialize_i64(
            IntegerValue::Unsigned(u128::from(signed_bias)),
            bias_register,
            provenance.clone(),
        )?;
        let add_form = TrappingForm {
            operation: TrappingOperation::Add,
            carrier: SaturatingCarrier::I64,
        };
        let add_output = instruction_scratch(builder, 2, IntegerSign::Signed)?;
        let add_scratch = instruction_scratch(builder, 3, IntegerSign::Unsigned)?;
        builder.emit_integer(
            SelectedInstructionKind::TrappingInteger { form: add_form },
            trapping_constraint(add_form, keys)?,
            &[raw, bias_register, add_output, add_scratch],
            provenance.clone(),
        )?;
        let sub_form = TrappingForm {
            operation: TrappingOperation::Subtract,
            carrier: SaturatingCarrier::I64,
        };
        let sub_output = instruction_scratch(builder, 2, IntegerSign::Signed)?;
        let sub_scratch = instruction_scratch(builder, 3, IntegerSign::Unsigned)?;
        builder.emit_integer(
            SelectedInstructionKind::TrappingInteger { form: sub_form },
            trapping_constraint(sub_form, keys)?,
            &[raw, bias_register, sub_output, sub_scratch],
            provenance,
        )
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum BinaryScratch {
    None,
    Signed,
    ZeroHighHalf,
}

impl BinaryScratch {
    pub(crate) fn on_x86(self, builder: &Builder<'_>) -> Self {
        if builder.environment.target().architecture == target::Architecture::X86_64 {
            self
        } else {
            Self::None
        }
    }

    pub(crate) fn append(
        self,
        builder: &mut Builder<'_>,
        operands: &mut Vec<VirtualRegisterId>,
    ) -> Result<(), SelectedInstructionError> {
        let register = match self {
            Self::None => return Ok(()),
            Self::Signed => instruction_scratch(builder, 3, IntegerSign::Signed)?,
            Self::ZeroHighHalf => {
                let high = instruction_scratch(builder, 0, IntegerSign::Unsigned)?;
                builder.emit_materialize_i64(
                    IntegerValue::Unsigned(0),
                    high,
                    Default::default(),
                )?;
                high
            }
        };
        operands.push(register);
        Ok(())
    }
}

fn saturating_add_or_subtract_selection(
    adds: bool,
    carrier: SaturatingCarrier,
    keys: &SelectedConstraintKeys,
) -> (
    SelectedInstructionKind,
    RegisterConstraintKey,
    BinaryScratch,
) {
    if adds {
        let kind = SelectedInstructionKind::SaturatingAdd { carrier };
        if carrier == SaturatingCarrier::U64 {
            (kind, keys.saturating_add_u64, BinaryScratch::None)
        } else {
            (kind, keys.saturating_add_clamped, BinaryScratch::Signed)
        }
    } else {
        let kind = SelectedInstructionKind::SaturatingSubtract { carrier };
        if carrier.is_signed() {
            (
                kind,
                keys.saturating_subtract_clamped,
                BinaryScratch::Signed,
            )
        } else {
            (kind, keys.saturating_subtract_unsigned, BinaryScratch::None)
        }
    }
}

fn saturating_division_selection(
    divides: bool,
    carrier: SaturatingCarrier,
    obligation: semantic_vocabulary::ObligationId,
    accepted_fact: optimization_core::AcceptedObligationFactIdentity,
    keys: &SelectedConstraintKeys,
    architecture: target::Architecture,
) -> (
    SelectedInstructionKind,
    RegisterConstraintKey,
    BinaryScratch,
) {
    let x86 = architecture == target::Architecture::X86_64;
    let signed = carrier.is_signed();
    if divides {
        let key = if signed {
            keys.saturating_divide_signed
        } else {
            keys.divide_u64
        };
        let scratch = match (x86, signed) {
            (true, _) => BinaryScratch::ZeroHighHalf,
            (false, true) => BinaryScratch::Signed,
            (false, false) => BinaryScratch::None,
        };
        let kind = SelectedInstructionKind::SaturatingDivide {
            carrier,
            obligation,
            accepted_fact,
        };
        (kind, key, scratch)
    } else {
        let key = if signed {
            keys.remainder_i64
        } else {
            keys.remainder_u64
        };
        let scratch = if x86 {
            BinaryScratch::Signed
        } else {
            BinaryScratch::None
        };
        let kind = SelectedInstructionKind::SaturatingRemainder {
            carrier,
            obligation,
            accepted_fact,
        };
        (kind, key, scratch)
    }
}

fn saturating_multiply_selection(
    carrier: SaturatingCarrier,
    keys: &SelectedConstraintKeys,
) -> RegisterConstraintKey {
    if carrier == SaturatingCarrier::U64 {
        keys.saturating_multiply_u64
    } else {
        keys.saturating_multiply_clamped
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum WrappingDivision {
    DivideSignedNarrow,
    DivideI64,
    DivideU64,
    RemainderI64,
    RemainderU64,
}

impl WrappingDivision {
    fn of(divides: bool, integer: semantic_vocabulary::ClosedIntegerType) -> Self {
        let u64_carrier = integer.sign() == IntegerSign::Unsigned && integer.bits() == 64;
        match (divides, u64_carrier) {
            (true, true) => Self::DivideU64,
            (false, true) => Self::RemainderU64,
            (false, false) => Self::RemainderI64,
            (true, false) if integer.sign() == IntegerSign::Signed && integer.bits() < 64 => {
                Self::DivideSignedNarrow
            }
            (true, false) => Self::DivideI64,
        }
    }

    fn kind_and_key(
        self,
        obligation: semantic_vocabulary::ObligationId,
        accepted_fact: optimization_core::AcceptedObligationFactIdentity,
        keys: &SelectedConstraintKeys,
    ) -> (SelectedInstructionKind, RegisterConstraintKey) {
        match self {
            Self::DivideSignedNarrow | Self::DivideI64 => (
                SelectedInstructionKind::WrappingDivideI64 {
                    obligation,
                    accepted_fact,
                },
                keys.divide_i64,
            ),
            Self::DivideU64 => (
                SelectedInstructionKind::ExactDivideU64 {
                    obligation,
                    accepted_fact,
                },
                keys.divide_u64,
            ),
            Self::RemainderI64 => (
                SelectedInstructionKind::WrappingRemainderI64 {
                    obligation,
                    accepted_fact,
                },
                keys.remainder_i64,
            ),
            Self::RemainderU64 => (
                SelectedInstructionKind::ExactRemainderU64 {
                    obligation,
                    accepted_fact,
                },
                keys.remainder_u64,
            ),
        }
    }
}

fn trapping_right_type(
    form: TrappingForm,
    scalar_type: semantic_vocabulary::ClosedScalarType,
    right_type: semantic_vocabulary::ClosedScalarType,
) -> bool {
    match form.operation {
        TrappingOperation::ShiftLeft | TrappingOperation::ShiftRight => {
            fixed_integer_word(right_type).is_some()
        }
        _ => right_type == scalar_type,
    }
}

fn trapping_constraint(
    form: TrappingForm,
    keys: &SelectedConstraintKeys,
) -> Result<RegisterConstraintKey, SelectedInstructionError> {
    keys.for_semantic(MachineSemanticKind::TrappingInteger(form))
        .ok_or(SelectedInstructionError::custody())
}

#[track_caller]
pub(crate) fn instruction_scratch(
    builder: &mut Builder<'_>,
    operand: u16,
    sign: IntegerSign,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let instruction = SelectedInstructionId(super::super::next_index(builder.instructions.len())?);
    super::super::push_scratch(
        &mut builder.registers,
        builder.class,
        sign,
        instruction,
        operand,
    )
    .ok_or_else(SelectedInstructionError::custody)
}

#[cfg(test)]
mod tests;
