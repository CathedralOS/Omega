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
    };
    (1..=max_width).contains(&width).then_some(width)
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
        )
    }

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
    ) -> Self {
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
            return Self::default();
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
                let Some(constant_value) = selected_constant_for(
                    instruction,
                    &entries,
                    capabilities,
                    is_branch_compare,
                    &subslice_byte_places,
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

fn selected_constant_for(
    instruction: &legalized_operations::LegalizedScalarInstruction,
    entries: &[ConstantEntry<'_>],
    capabilities: ImmediateCapabilities,
    is_branch_compare: bool,
    subslice_byte_places: &[semantic_vocabulary::PlaceId],
) -> Option<semantic_vocabulary::ValueId> {
    if let Some((_, constant, _, _, _, _)) =
        match_exact_add_subtract_immediate(instruction, entries, capabilities)
    {
        return Some(constant);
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
                if bitwise_and_mask_width(mask, capabilities.architecture).is_some() {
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
                    constraints.keys.copy_i64,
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
            let (_, left_register, _, left_type) = builder.resolve(*left).ok_or_else(invalid)?;
            let (_, right_register, _, right_type) = builder.resolve(*right).ok_or_else(invalid)?;
            let integer = fixed_integer_word(scalar_type).ok_or_else(invalid)?;
            if left_type != scalar_type || right_type != scalar_type {
                return Err(invalid());
            }
            let divides = matches!(
                operation.kind,
                LegalizedScalarInstructionKind::WrappingDivide { .. }
            );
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
                let kind = if folded.shift == 0 {
                    SelectedInstructionKind::CopyI64
                } else if left_shift {
                    SelectedInstructionKind::ShiftLeftI64Immediate {
                        shift: folded.shift,
                    }
                } else if signed {
                    SelectedInstructionKind::ShiftRightI64Immediate {
                        shift: folded.shift,
                    }
                } else {
                    SelectedInstructionKind::ShiftRightU64Immediate {
                        shift: folded.shift,
                    }
                };
                let raw = builder.register(result.value, result.definition_site, scalar_type)?;
                builder.emit_integer(
                    kind,
                    constraints.keys.copy_i64,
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
            builder.constraints.keys.copy_i64,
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
mod tests {
    use super::*;
    use legalized_operations::{
        LegalizedScalarBlock, LegalizedScalarFunction, LegalizedScalarInstruction,
        LegalizedScalarInstructionKind, LegalizedScalarReturn, LegalizedScalarReturnValue,
        LegalizedScalarTerminator, LegalizedValueDefinition,
    };
    use operation_evidence::provenance::{EffectLink, ValueDefinitionSite};
    use semantic_vocabulary::{
        BlockId, ClosedIntegerType, ClosedScalarType, EdgeId, MachineId, ObligationId, OperationId,
        ValueId,
    };

    fn u64_type() -> ClosedScalarType {
        ClosedScalarType::Integer(ClosedIntegerType::new(IntegerSign::Unsigned, 64).unwrap())
    }

    fn i64_type() -> ClosedScalarType {
        ClosedScalarType::Integer(ClosedIntegerType::new(IntegerSign::Signed, 64).unwrap())
    }

    fn u8_type() -> ClosedScalarType {
        ClosedScalarType::Integer(ClosedIntegerType::new(IntegerSign::Unsigned, 8).unwrap())
    }

    fn def(value: u64, scalar_type: ClosedScalarType) -> LegalizedValueDefinition {
        LegalizedValueDefinition {
            value: ValueId::new(value).unwrap(),
            scalar_type,
            definition_site: ValueDefinitionSite::Node {
                block: BlockId::new(1).unwrap(),
                node: value as u32,
            },
        }
    }

    fn effect() -> EffectLink {
        EffectLink {
            input: 0,
            output: 0,
        }
    }

    fn inst(
        op: u64,
        result: Option<LegalizedValueDefinition>,
        kind: LegalizedScalarInstructionKind,
    ) -> LegalizedScalarInstruction {
        LegalizedScalarInstruction {
            operation: OperationId::new(op).unwrap(),
            result,
            kind,
            work: Vec::new(),
            effect: effect(),
            ownership: Vec::new(),
        }
    }

    fn function_with_instructions(
        instructions: Vec<LegalizedScalarInstruction>,
        returned: ValueId,
    ) -> LegalizedScalarFunction {
        let entry_block = BlockId::new(1).unwrap();
        let call_plan = calling_conventions::evaluate_call_plan(
            calling_conventions::CallingPolicy::native_for_target(target::NativeTarget::host()),
            &calling_conventions::CallSignature {
                parameters: Vec::new(),
                result: Some(calling_conventions::ValueShape::integer(8, 8)),
            },
        )
        .unwrap();
        LegalizedScalarFunction {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            call_plan,
            structural: None,
            parameters: Vec::new(),
            entry_block,
            blocks: vec![LegalizedScalarBlock {
                id: entry_block,
                parameters: Vec::new(),
                structural_parameters: std::sync::Arc::new([]),
                instructions,
                terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                    edge: EdgeId::new(1).unwrap(),
                    value: LegalizedScalarReturnValue::Value {
                        value: returned,
                        scalar_type: u64_type(),
                    },
                    work: Vec::new(),
                    effect: effect(),
                    ownership: Vec::new(),
                }),
            }],
        }
    }

    #[test]
    fn bitwise_and_mask_width_respects_target_immediate_limits() {
        assert_eq!(
            bitwise_and_mask_width(0, target::Architecture::Aarch64),
            None
        );
        assert_eq!(
            bitwise_and_mask_width(0, target::Architecture::X86_64),
            None
        );
        assert_eq!(
            bitwise_and_mask_width(0xff, target::Architecture::Aarch64),
            Some(8)
        );
        assert_eq!(
            bitwise_and_mask_width(0xff, target::Architecture::X86_64),
            Some(8)
        );
        assert_eq!(
            bitwise_and_mask_width(0x7fff_ffff, target::Architecture::X86_64),
            Some(31)
        );
        assert_eq!(
            bitwise_and_mask_width(0xffff_ffff, target::Architecture::X86_64),
            None
        );
        assert_eq!(
            bitwise_and_mask_width(0xffff_ffff, target::Architecture::Aarch64),
            Some(32)
        );
        assert_eq!(
            bitwise_and_mask_width(u64::MAX >> 1, target::Architecture::Aarch64),
            Some(63)
        );
        assert_eq!(
            bitwise_and_mask_width(u64::MAX, target::Architecture::Aarch64),
            None
        );
        assert_eq!(
            bitwise_and_mask_width(0x101, target::Architecture::Aarch64),
            None
        );
    }

    #[test]
    fn decode_shift_constant_handles_wrapping_and_exact_bounds() {
        let wrap_left = LegalizedScalarInstructionKind::WrappingShiftLeft {
            value: ValueId::new(1).unwrap(),
            count: ValueId::new(2).unwrap(),
        };
        assert_eq!(
            decode_shift_constant(&wrap_left, 64, IntegerValue::Unsigned(13)),
            Some(13)
        );
        assert_eq!(
            decode_shift_constant(&wrap_left, 64, IntegerValue::Unsigned(64)),
            Some(0)
        );
        assert_eq!(
            decode_shift_constant(&wrap_left, 8, IntegerValue::Unsigned(11)),
            Some(3)
        );
        assert_eq!(
            decode_shift_constant(&wrap_left, 24, IntegerValue::Signed(-1)),
            Some(23)
        );

        let exact_right = LegalizedScalarInstructionKind::ExactShiftRight {
            value: ValueId::new(1).unwrap(),
            count: ValueId::new(2).unwrap(),
            obligation: ObligationId::new(1).unwrap(),
            accepted_fact: optimization_core::AcceptedObligationFactIdentity::from_canonical_bytes(
                b"shift",
            ),
        };
        assert_eq!(
            decode_shift_constant(&exact_right, 64, IntegerValue::Unsigned(51)),
            Some(51)
        );
        assert_eq!(
            decode_shift_constant(&exact_right, 64, IntegerValue::Unsigned(64)),
            None
        );
        assert_eq!(
            decode_shift_constant(&exact_right, 64, IntegerValue::Signed(-1)),
            None
        );
        assert_eq!(
            decode_shift_constant(&exact_right, 8, IntegerValue::Unsigned(8)),
            None
        );
    }

    #[test]
    fn immediate_constants_elides_single_use_and_keeps_shared_or_self_referencing_constants() {
        let v_x = ValueId::new(1).unwrap();
        let v_shift = ValueId::new(2).unwrap();
        let v_shifted = ValueId::new(3).unwrap();
        let v_mask_shared = ValueId::new(4).unwrap();
        let v_and1 = ValueId::new(5).unwrap();
        let v_and2 = ValueId::new(6).unwrap();
        let v_c1 = ValueId::new(7).unwrap();
        let v_c2 = ValueId::new(8).unwrap();
        let v_and_two_consts = ValueId::new(9).unwrap();
        let v_self = ValueId::new(10).unwrap();
        let v_self_shift = ValueId::new(11).unwrap();
        let v_wide_mask = ValueId::new(12).unwrap();
        let v_wide_and = ValueId::new(13).unwrap();

        let instructions = vec![
            inst(
                1,
                Some(def(1, u64_type())),
                LegalizedScalarInstructionKind::Constant(IntegerValue::Unsigned(99)),
            ),
            inst(
                2,
                Some(def(2, u64_type())),
                LegalizedScalarInstructionKind::Constant(IntegerValue::Unsigned(13)),
            ),
            inst(
                3,
                Some(def(3, u64_type())),
                LegalizedScalarInstructionKind::WrappingShiftLeft {
                    value: v_x,
                    count: v_shift,
                },
            ),
            inst(
                4,
                Some(def(4, u64_type())),
                LegalizedScalarInstructionKind::Constant(IntegerValue::Unsigned(0xff)),
            ),
            inst(
                5,
                Some(def(5, u64_type())),
                LegalizedScalarInstructionKind::BitwiseAnd {
                    left: v_shifted,
                    right: v_mask_shared,
                },
            ),
            inst(
                6,
                Some(def(6, u64_type())),
                LegalizedScalarInstructionKind::BitwiseAnd {
                    left: v_mask_shared,
                    right: v_and1,
                },
            ),
            inst(
                7,
                Some(def(7, u64_type())),
                LegalizedScalarInstructionKind::Constant(IntegerValue::Unsigned(0x1f)),
            ),
            inst(
                8,
                Some(def(8, u64_type())),
                LegalizedScalarInstructionKind::Constant(IntegerValue::Unsigned(0x7)),
            ),
            inst(
                9,
                Some(def(9, u64_type())),
                LegalizedScalarInstructionKind::BitwiseAnd {
                    left: v_c1,
                    right: v_c2,
                },
            ),
            inst(
                10,
                Some(def(10, u8_type())),
                LegalizedScalarInstructionKind::Constant(IntegerValue::Unsigned(3)),
            ),
            inst(
                11,
                Some(def(11, u8_type())),
                LegalizedScalarInstructionKind::WrappingShiftLeft {
                    value: v_self,
                    count: v_self,
                },
            ),
            inst(
                12,
                Some(def(12, i64_type())),
                LegalizedScalarInstructionKind::Constant(IntegerValue::Unsigned(0xffff_ffff)),
            ),
            inst(
                13,
                Some(def(13, i64_type())),
                LegalizedScalarInstructionKind::BitwiseAnd {
                    left: v_wide_mask,
                    right: v_wide_mask,
                },
            ),
        ];
        let func = function_with_instructions(instructions, v_and2);

        let caps = |architecture| ImmediateCapabilities {
            architecture,
            add_i64_immediate: true,
            subtract_i64_immediate: true,
            compare_i64_immediate: true,
        };
        let no_branch = [func.blocks[0].instructions.len()];
        let all_results: Vec<ValueId> = func.blocks[0]
            .instructions
            .iter()
            .filter_map(|instruction| instruction.result.map(|result| result.value))
            .collect();
        let required_values =
            crate::instruction_selection::selection::value_transport::required_values(
                &func,
                &all_results,
            );
        let aarch64 = ImmediateConstants::analyze(
            &func,
            caps(target::Architecture::Aarch64),
            &no_branch,
            &[],
            &required_values,
            None,
        );
        // Single-use shift count is folded and skipped.
        assert!(aarch64.is_folded_constant(OperationId::new(2).unwrap()));
        let folded_shift = aarch64
            .shift_immediate(&func.blocks[0].instructions[2])
            .unwrap();
        assert_eq!(folded_shift.shift, 13);
        assert!(folded_shift.folded_constant.is_some());

        // Multi-use mask is NOT skipped, yet still folds at both BitwiseAnd sites (including commutative left).
        assert!(!aarch64.is_folded_constant(OperationId::new(4).unwrap()));
        let and1 = aarch64
            .bitwise_and_mask(
                &func.blocks[0].instructions[4],
                target::Architecture::Aarch64,
            )
            .unwrap();
        assert_eq!(and1.width, 8);
        assert_eq!(and1.other, v_shifted);
        assert!(and1.folded_constant.is_none());
        let and2 = aarch64
            .bitwise_and_mask(
                &func.blocks[0].instructions[5],
                target::Architecture::Aarch64,
            )
            .unwrap();
        assert_eq!(and2.width, 8);
        assert_eq!(and2.other, v_and1);
        assert!(and2.folded_constant.is_none());

        // When both operands of BitwiseAnd are single-use constants, only the selected right operand is skipped.
        assert!(!aarch64.is_folded_constant(OperationId::new(7).unwrap()));
        assert!(aarch64.is_folded_constant(OperationId::new(8).unwrap()));
        let two_consts = aarch64
            .bitwise_and_mask(
                &func.blocks[0].instructions[8],
                target::Architecture::Aarch64,
            )
            .unwrap();
        assert_eq!(two_consts.other, v_c1);
        assert_eq!(two_consts.width, 3);
        assert!(two_consts.folded_constant.is_some());

        // Self-referencing `c << c` has 2 uses, so `c` is NOT skipped, while shift still uses immediate 3.
        assert!(!aarch64.is_folded_constant(OperationId::new(10).unwrap()));
        let self_shift = aarch64
            .shift_immediate(&func.blocks[0].instructions[10])
            .unwrap();
        assert_eq!(self_shift.shift, 3);
        assert!(self_shift.folded_constant.is_none());

        // On x86-64, 0xffff_ffff exceeds the 31-bit immediate mask width.
        let x86 = ImmediateConstants::analyze(
            &func,
            caps(target::Architecture::X86_64),
            &no_branch,
            &[],
            &required_values,
            None,
        );
        assert!(
            x86.bitwise_and_mask(
                &func.blocks[0].instructions[12],
                target::Architecture::X86_64
            )
            .is_none()
        );
        assert!(
            aarch64
                .bitwise_and_mask(
                    &func.blocks[0].instructions[12],
                    target::Architecture::Aarch64
                )
                .is_some()
        );
        let _ = (v_and_two_consts, v_self_shift, v_wide_and);
    }

    #[test]
    fn immediate_constants_folds_exact_add_sub_and_compare_across_widths_and_predicates() {
        let u8_type =
            ClosedScalarType::Integer(ClosedIntegerType::new(IntegerSign::Unsigned, 8).unwrap());
        let i32_type =
            ClosedScalarType::Integer(ClosedIntegerType::new(IntegerSign::Signed, 32).unwrap());
        let bool_type = ClosedScalarType::Boolean;
        let ob = ObligationId::new(1).unwrap();
        let fact = optimization_core::AcceptedObligationFactIdentity::from_bytes([1; 32]);

        let v_x = ValueId::new(1).unwrap();
        let v_neg5 = ValueId::new(2).unwrap();
        let v_add_neg = ValueId::new(3).unwrap();
        let v_pos7 = ValueId::new(4).unwrap();
        let v_sub_left = ValueId::new(5).unwrap();
        let v_big = ValueId::new(6).unwrap();
        let v_add_big = ValueId::new(7).unwrap();
        let v_byte = ValueId::new(8).unwrap();
        let v_space = ValueId::new(9).unwrap();
        let v_cmp_eq = ValueId::new(10).unwrap();
        let v_limit = ValueId::new(11).unwrap();
        let v_cmp_le = ValueId::new(12).unwrap();

        let instructions = vec![
            // 0: v_x (non-constant via bitwise not of itself placeholder? use Copy-like: BitwiseNot on v_byte? no, just a large constant >= 4096)
            inst(
                1,
                Some(def(1, i32_type)),
                LegalizedScalarInstructionKind::Constant(IntegerValue::Signed(100_000)),
            ),
            // 1: v_neg5 = -5i32
            inst(
                2,
                Some(def(2, i32_type)),
                LegalizedScalarInstructionKind::Constant(IntegerValue::Signed(-5)),
            ),
            // 2: v_add_neg = v_neg5 + v_x (commutative negative constant -> ExactSubtractI64Immediate(5))
            inst(
                3,
                Some(def(3, i32_type)),
                LegalizedScalarInstructionKind::ExactBinary {
                    operator: legalized_operations::LegalizedExactIntegerOperator::Add,
                    left: v_neg5,
                    right: v_x,
                    obligation: ob,
                    accepted_fact: fact,
                },
            ),
            // 3: v_pos7 = 7i32
            inst(
                4,
                Some(def(4, i32_type)),
                LegalizedScalarInstructionKind::Constant(IntegerValue::Signed(7)),
            ),
            // 4: v_sub_left = v_pos7 - v_x (left constant on Subtract must NOT fold)
            inst(
                5,
                Some(def(5, i32_type)),
                LegalizedScalarInstructionKind::ExactBinary {
                    operator: legalized_operations::LegalizedExactIntegerOperator::Subtract,
                    left: v_pos7,
                    right: v_x,
                    obligation: ob,
                    accepted_fact: fact,
                },
            ),
            // 5: v_big = 4096i32 (out of u12 range)
            inst(
                6,
                Some(def(6, i32_type)),
                LegalizedScalarInstructionKind::Constant(IntegerValue::Signed(4096)),
            ),
            // 6: v_add_big = v_x + v_big
            inst(
                7,
                Some(def(7, i32_type)),
                LegalizedScalarInstructionKind::ExactBinary {
                    operator: legalized_operations::LegalizedExactIntegerOperator::Add,
                    left: v_x,
                    right: v_big,
                    obligation: ob,
                    accepted_fact: fact,
                },
            ),
            // 7: v_byte = 65u8 (also used as non-folded operand since we test u8 compare)
            inst(
                8,
                Some(def(8, u8_type)),
                LegalizedScalarInstructionKind::Constant(IntegerValue::Unsigned(65)),
            ),
            // 8: v_space = 32u8
            inst(
                9,
                Some(def(9, u8_type)),
                LegalizedScalarInstructionKind::Constant(IntegerValue::Unsigned(32)),
            ),
            // 9: v_cmp_eq = (v_byte == v_space) (u8 equality folds right constant 32)
            inst(
                10,
                Some(def(10, bool_type)),
                LegalizedScalarInstructionKind::Compare {
                    predicate: legalized_operations::LegalizedScalarComparison::Equal,
                    operand_type: u8_type,
                    right_operand_type: u8_type,
                    left: v_byte,
                    right: v_space,
                },
            ),
            // 10: v_limit = 10i32
            inst(
                11,
                Some(def(11, i32_type)),
                LegalizedScalarInstructionKind::Constant(IntegerValue::Signed(10)),
            ),
            // 11: v_cmp_le = (v_limit <= v_x) as branch suffix (swaps operands -> folds left constant 10)
            inst(
                12,
                Some(def(12, bool_type)),
                LegalizedScalarInstructionKind::Compare {
                    predicate: legalized_operations::LegalizedScalarComparison::LessOrEqual,
                    operand_type: i32_type,
                    right_operand_type: i32_type,
                    left: v_limit,
                    right: v_x,
                },
            ),
        ];
        let func = function_with_instructions(instructions, v_add_neg);
        let caps = ImmediateCapabilities {
            architecture: target::Architecture::Aarch64,
            add_i64_immediate: true,
            subtract_i64_immediate: true,
            compare_i64_immediate: true,
        };
        let branch_suffix = [11usize];
        let all_results: Vec<ValueId> = func.blocks[0]
            .instructions
            .iter()
            .filter_map(|instruction| instruction.result.map(|result| result.value))
            .collect();
        let required_values =
            crate::instruction_selection::selection::value_transport::required_values(
                &func,
                &all_results,
            );
        let analyzed = ImmediateConstants::analyze(
            &func,
            caps,
            &branch_suffix,
            &[v_byte],
            &required_values,
            None,
        );

        // v_neg5 + v_x folds to ExactSubtractI64Immediate(5) and elides v_neg5.
        assert!(analyzed.is_folded_constant(OperationId::new(2).unwrap()));
        let add_neg = analyzed
            .exact_add_subtract_immediate(&func.blocks[0].instructions[2], caps)
            .unwrap();
        assert!(!add_neg.is_add);
        assert_eq!(add_neg.immediate, 5);
        assert_eq!(add_neg.other, v_x);
        assert!(add_neg.folded_constant.is_some());

        // 7 - v_x does NOT fold left constant on Subtract.
        assert!(!analyzed.is_folded_constant(OperationId::new(4).unwrap()));
        assert!(
            analyzed
                .exact_add_subtract_immediate(&func.blocks[0].instructions[4], caps)
                .is_none()
        );

        // 4096 exceeds u12 range and does NOT fold.
        assert!(!analyzed.is_folded_constant(OperationId::new(6).unwrap()));
        assert!(
            analyzed
                .exact_add_subtract_immediate(&func.blocks[0].instructions[6], caps)
                .is_none()
        );

        // u8 equality folds right constant 32 and elides v_space (while pinned v_byte stays).
        assert!(!analyzed.is_folded_constant(OperationId::new(8).unwrap()));
        assert!(analyzed.is_folded_constant(OperationId::new(9).unwrap()));
        let cmp_eq = analyzed
            .compare_immediate(&func.blocks[0].instructions[9], caps, false)
            .unwrap();
        assert_eq!(cmp_eq.operand, v_byte);
        assert_eq!(cmp_eq.immediate, 32);
        assert!(cmp_eq.folded_constant.is_some());

        // Branch-suffix LessOrEqual folds left constant 10 (and does NOT fold as non-branch compare).
        assert!(analyzed.is_folded_constant(OperationId::new(11).unwrap()));
        let cmp_le = analyzed
            .compare_immediate(&func.blocks[0].instructions[11], caps, true)
            .unwrap();
        assert_eq!(cmp_le.operand, v_x);
        assert_eq!(cmp_le.immediate, 10);
        assert!(cmp_le.folded_constant.is_some());
        assert!(
            analyzed
                .compare_immediate(&func.blocks[0].instructions[11], caps, false)
                .is_none()
        );
        let _ = (v_sub_left, v_add_big, v_cmp_eq, v_cmp_le);
    }

    #[test]
    fn branch_compare_folds_left_constant_less_than_and_right_constant_less_or_equal() {
        let i64_type =
            ClosedScalarType::Integer(ClosedIntegerType::new(IntegerSign::Signed, 64).unwrap());
        let u64_type =
            ClosedScalarType::Integer(ClosedIntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let bool_type = ClosedScalarType::Boolean;
        let v_x = ValueId::new(1).unwrap();
        let v_u = ValueId::new(2).unwrap();
        let v_k20 = ValueId::new(3).unwrap();
        let v_cmp_left_lt = ValueId::new(4).unwrap();
        let v_km1 = ValueId::new(5).unwrap();
        let v_cmp_neg_lt = ValueId::new(6).unwrap();
        let v_k4094 = ValueId::new(7).unwrap();
        let v_cmp_right_le = ValueId::new(8).unwrap();
        let v_k4095 = ValueId::new(9).unwrap();
        let v_cmp_overflow = ValueId::new(10).unwrap();

        let instructions = vec![
            inst(
                1,
                Some(def(3, i64_type)),
                LegalizedScalarInstructionKind::Constant(IntegerValue::Signed(20)),
            ),
            inst(
                2,
                Some(def(4, bool_type)),
                LegalizedScalarInstructionKind::Compare {
                    predicate: legalized_operations::LegalizedScalarComparison::LessThan,
                    operand_type: i64_type,
                    right_operand_type: i64_type,
                    left: v_k20,
                    right: v_x,
                },
            ),
            inst(
                3,
                Some(def(5, i64_type)),
                LegalizedScalarInstructionKind::Constant(IntegerValue::Signed(-1)),
            ),
            inst(
                4,
                Some(def(6, bool_type)),
                LegalizedScalarInstructionKind::Compare {
                    predicate: legalized_operations::LegalizedScalarComparison::LessThan,
                    operand_type: i64_type,
                    right_operand_type: i64_type,
                    left: v_km1,
                    right: v_x,
                },
            ),
            inst(
                5,
                Some(def(7, u64_type)),
                LegalizedScalarInstructionKind::Constant(IntegerValue::Unsigned(4094)),
            ),
            inst(
                6,
                Some(def(8, bool_type)),
                LegalizedScalarInstructionKind::Compare {
                    predicate: legalized_operations::LegalizedScalarComparison::LessOrEqual,
                    operand_type: u64_type,
                    right_operand_type: u64_type,
                    left: v_u,
                    right: v_k4094,
                },
            ),
            inst(
                7,
                Some(def(9, u64_type)),
                LegalizedScalarInstructionKind::Constant(IntegerValue::Unsigned(4095)),
            ),
            inst(
                8,
                Some(def(10, bool_type)),
                LegalizedScalarInstructionKind::Compare {
                    predicate: legalized_operations::LegalizedScalarComparison::LessOrEqual,
                    operand_type: u64_type,
                    right_operand_type: u64_type,
                    left: v_u,
                    right: v_k4095,
                },
            ),
        ];
        let _ = (v_cmp_left_lt, v_cmp_neg_lt, v_cmp_right_le);
        let func = function_with_instructions(instructions, v_cmp_overflow);
        let caps = ImmediateCapabilities {
            architecture: target::Architecture::Aarch64,
            add_i64_immediate: true,
            subtract_i64_immediate: true,
            compare_i64_immediate: true,
        };
        let all_results: Vec<ValueId> = func.blocks[0]
            .instructions
            .iter()
            .filter_map(|instruction| instruction.result.map(|result| result.value))
            .collect();
        let required_values =
            crate::instruction_selection::selection::value_transport::required_values(
                &func,
                &all_results,
            );
        let analyzed =
            ImmediateConstants::analyze(&func, caps, &[0usize], &[], &required_values, None);

        // Positive: `20 < x` folds to `!(x < 21)` for branch compares only.
        let left_lt = analyzed
            .compare_immediate(&func.blocks[0].instructions[1], caps, true)
            .unwrap();
        assert_eq!(left_lt.operand, v_x);
        assert_eq!(left_lt.immediate, 21);
        assert!(left_lt.invert_branch);
        assert!(
            analyzed
                .compare_immediate(&func.blocks[0].instructions[1], caps, false)
                .is_none()
        );

        // Positive: `-1 < x` folds to `!(x < 0)` for signed branch compares.
        let neg_lt = analyzed
            .compare_immediate(&func.blocks[0].instructions[3], caps, true)
            .unwrap();
        assert_eq!(neg_lt.operand, v_x);
        assert_eq!(neg_lt.immediate, 0);
        assert!(neg_lt.invert_branch);

        // Positive: `u <= 4094` folds to `u < 4095` with `invert_branch` canceling `LessOrEqual`'s
        // normal `(when_false, when_true)` polarity swap.
        let right_le = analyzed
            .compare_immediate(&func.blocks[0].instructions[5], caps, true)
            .unwrap();
        assert_eq!(right_le.operand, v_u);
        assert_eq!(right_le.immediate, 4095);
        assert!(right_le.invert_branch);
        // Non-branch `u <= 4094` uses `4094` directly with `MaterializeBooleanU64LessOrEqual`.
        let non_branch_le = analyzed
            .compare_immediate(&func.blocks[0].instructions[5], caps, false)
            .unwrap();
        assert_eq!(non_branch_le.operand, v_u);
        assert_eq!(non_branch_le.immediate, 4094);
        assert!(!non_branch_le.invert_branch);

        // Negative: `u <= 4095` would need `4096`, exceeding the 12-bit immediate range.
        assert!(
            analyzed
                .compare_immediate(&func.blocks[0].instructions[7], caps, true)
                .is_none()
        );
    }

    #[test]
    fn immediate_constants_folds_byte_subslice_read_indices_within_u12() {
        use legalized_operations::{
            LegalizedScalarBlock, LegalizedScalarFunction, LegalizedScalarInstruction,
            LegalizedScalarInstructionKind as Kind, LegalizedScalarReturn,
            LegalizedScalarReturnValue, LegalizedScalarTerminator, LegalizedValueDefinition,
        };
        use operation_evidence::provenance::{EffectLink, ValueDefinitionSite};
        use semantic_vocabulary::{
            BlockId, ClosedIntegerType, ClosedScalarType, EdgeId, MachineId, ObligationId,
            OperationId, PlaceId, StructuralTypeId, ValueId,
        };
        use terminal_psi::{
            StructuralAccess, StructuralArgument, StructuralMultiplicity, StructuralOperationResult,
        };

        let u8_ty =
            ClosedScalarType::Integer(ClosedIntegerType::new(IntegerSign::Unsigned, 8).unwrap());
        let u64_ty =
            ClosedScalarType::Integer(ClosedIntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let b1 = BlockId::new(1).unwrap();
        let effect = EffectLink {
            input: 0,
            output: 0,
        };
        let root_place = PlaceId::new(1).unwrap();
        let sub_place = PlaceId::new(2).unwrap();
        let slice_ty = StructuralTypeId::new(1).unwrap();
        let ob = ObligationId::new(1).unwrap();
        let fact = optimization_core::AcceptedObligationFactIdentity::from_bytes([1; 32]);
        let v_start = ValueId::new(1).unwrap();
        let v_end = ValueId::new(2).unwrap();
        let v_len = ValueId::new(3).unwrap();
        let v_zero = ValueId::new(4).unwrap();
        let v_fifteen = ValueId::new(5).unwrap();
        let v_big = ValueId::new(6).unwrap();
        let v_unsliced_idx = ValueId::new(7).unwrap();
        let v_b0 = ValueId::new(8).unwrap();
        let v_b15 = ValueId::new(9).unwrap();
        let v_bbig = ValueId::new(10).unwrap();
        let v_bunsliced = ValueId::new(11).unwrap();

        let mk_const = |op: u64, node: u32, value: ValueId, imm: u128| LegalizedScalarInstruction {
            operation: OperationId::new(op).unwrap(),
            kind: Kind::Constant(IntegerValue::Unsigned(imm)),
            result: Some(LegalizedValueDefinition {
                value,
                definition_site: ValueDefinitionSite::Node { block: b1, node },
                scalar_type: u64_ty,
            }),
            work: vec![],
            effect,
            ownership: vec![],
        };
        let mk_read = |op: u64, node: u32, place: PlaceId, index: ValueId, out: ValueId| {
            LegalizedScalarInstruction {
                operation: OperationId::new(op).unwrap(),
                kind: Kind::ByteSequenceRead {
                    source: StructuralArgument {
                        place,
                        path: vec![],
                        access: StructuralAccess::SharedBorrow,
                    },
                    indices: vec![],
                    index,
                    length: v_len,
                    obligation: ob,
                    accepted_fact: fact,
                },
                result: Some(LegalizedValueDefinition {
                    value: out,
                    definition_site: ValueDefinitionSite::Node { block: b1, node },
                    scalar_type: u8_ty,
                }),
                work: vec![],
                effect,
                ownership: vec![],
            }
        };

        let func = LegalizedScalarFunction {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            call_plan: calling_conventions::evaluate_call_plan(
                calling_conventions::CallingPolicy::native_for_target(
                    target::NativeTarget::macos_arm64(),
                ),
                &calling_conventions::CallSignature {
                    parameters: vec![],
                    result: None,
                },
            )
            .unwrap(),
            parameters: vec![],
            entry_block: b1,
            structural: None,
            blocks: vec![LegalizedScalarBlock {
                id: b1,
                parameters: vec![],
                structural_parameters: Default::default(),
                instructions: vec![
                    LegalizedScalarInstruction {
                        operation: OperationId::new(1).unwrap(),
                        kind: Kind::ByteSequenceSubslice {
                            result: StructuralOperationResult {
                                place: sub_place,
                                structural_type: slice_ty,
                                multiplicity: StructuralMultiplicity::Unrestricted,
                                qualifications: Vec::new(),
                                projected_qualifications: Vec::new(),
                                additional_input_qualifications: Vec::new(),
                                qualification_establishments: Vec::new(),
                                claims: Vec::new(),
                            },
                            source: StructuralArgument {
                                place: root_place,
                                path: vec![],
                                access: StructuralAccess::SharedBorrow,
                            },
                            indices: vec![],
                            start: v_start,
                            end: v_end,
                            length: v_len,
                            obligation: ob,
                            accepted_fact: fact,
                        },
                        result: None,
                        work: vec![],
                        effect,
                        ownership: vec![],
                    },
                    mk_const(2, 1, v_zero, 0),
                    mk_read(3, 2, sub_place, v_zero, v_b0),
                    mk_const(4, 3, v_fifteen, 15),
                    mk_read(5, 4, sub_place, v_fifteen, v_b15),
                    mk_const(6, 5, v_big, 4096),
                    mk_read(7, 6, sub_place, v_big, v_bbig),
                    mk_const(8, 7, v_unsliced_idx, 3),
                    mk_read(9, 8, root_place, v_unsliced_idx, v_bunsliced),
                ],
                terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                    edge: EdgeId::new(1).unwrap(),
                    value: LegalizedScalarReturnValue::Unit,
                    work: vec![],
                    effect,
                    ownership: vec![],
                }),
            }],
        };
        let caps = ImmediateCapabilities {
            architecture: target::Architecture::Aarch64,
            add_i64_immediate: true,
            subtract_i64_immediate: true,
            compare_i64_immediate: true,
        };
        let required =
            crate::instruction_selection::selection::value_transport::required_values(&func, &[]);
        let analyzed =
            ImmediateConstants::analyze(&func, caps, &[usize::MAX], &[], &required, None);

        // Positive: subslice indices 0 and 15 fold and elide their single-use constants.
        let zero = analyzed
            .byte_subslice_index(&func.blocks[0].instructions[2])
            .unwrap();
        assert_eq!(zero.immediate, 0);
        assert!(zero.folded_constant.is_some());
        assert!(analyzed.is_folded_constant(OperationId::new(2).unwrap()));

        let fifteen = analyzed
            .byte_subslice_index(&func.blocks[0].instructions[4])
            .unwrap();
        assert_eq!(fifteen.immediate, 15);
        assert!(fifteen.folded_constant.is_some());
        assert!(analyzed.is_folded_constant(OperationId::new(4).unwrap()));

        // Negative: 4096 exceeds u12, and unsliced root_place is not elided.
        assert!(
            analyzed
                .byte_subslice_index(&func.blocks[0].instructions[6])
                .is_none()
        );
        assert!(!analyzed.is_folded_constant(OperationId::new(6).unwrap()));
        assert!(!analyzed.is_folded_constant(OperationId::new(8).unwrap()));
    }
}
