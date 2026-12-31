// Fixed-width (<=64-bit) integer arithmetic, bitwise/shift ops, and function-wide immediate folding.

use super::super::{
    Builder, IntegerSign, IntegerValue, LegalizedScalarInstructionKind, MachineSemanticKind,
    RegisterConstraintKey, SaturatingCarrier, SelectedConstraintKeys, SelectedInstructionId,
    SelectedInstructionKind, SelectedInstructionProvenance, TrappingForm, TrappingOperation,
    VirtualRegisterId,
};
use super::value_slots::ValueSlots;
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::construction::scalar_graph::structural::operation_provenance;
use crate::instruction_selection::selection::scalar_graph::EmissionRow;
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
        target::Architecture::Alpha
        | target::Architecture::Riscv64
        | target::Architecture::Wasm32
        | target::Architecture::Wasm64 => return None,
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
        target::Architecture::Alpha
        | target::Architecture::Riscv64
        | target::Architecture::Wasm32
        | target::Architecture::Wasm64 => false,
    }
}

// Only a single later instruction in the defining block can absorb a constant.
// Reuse the definition index's storage for the consumer and final fold decision.
#[derive(Clone, Copy, PartialEq, Eq)]
enum ConstantUse {
    Unused { definition_index: usize },
    Single { instruction_index: usize },
    Retain,
    Folded(semantic_vocabulary::OperationId),
}

pub(crate) struct ConstantEntry<'a> {
    value: semantic_vocabulary::ValueId,
    constant: IntegerValue,
    scalar_type: semantic_vocabulary::ClosedScalarType,
    block_index: usize,
    row: legalized_operations::native_geometry::NativeRow<'a>,
    usage: ConstantUse,
}

impl<'a> ConstantEntry<'a> {
    fn record_use(&mut self, block_index: usize, instruction_index: usize) {
        self.usage = match self.usage {
            ConstantUse::Unused { definition_index }
                if self.block_index == block_index && definition_index < instruction_index =>
            {
                ConstantUse::Single { instruction_index }
            }
            ConstantUse::Unused { .. }
            | ConstantUse::Single { .. }
            | ConstantUse::Retain
            | ConstantUse::Folded(_) => ConstantUse::Retain,
        };
    }

    fn folded_for(
        &self,
        consumer: semantic_vocabulary::OperationId,
    ) -> Option<legalized_operations::native_geometry::NativeRow<'a>> {
        (self.usage == ConstantUse::Folded(consumer)).then_some(self.row)
    }
}

#[derive(Clone, Copy)]
pub(crate) struct ImmediateCapabilities {
    pub architecture: target::Architecture,
    pub add_i64_immediate: bool,
    pub subtract_i64_immediate: bool,
    pub compare_i64_immediate: bool,
}

#[derive(Default)]
struct ConstantTable<'a> {
    entries: Vec<ConstantEntry<'a>>,
    slots: ValueSlots,
}

impl<'a> ConstantTable<'a> {
    fn from_entries(mut entries: Vec<ConstantEntry<'a>>) -> Self {
        if !entries.is_sorted_by_key(|entry| entry.value) {
            entries.sort_unstable_by_key(|entry| entry.value);
        }
        let slots = ValueSlots::new(&entries, |entry| entry.value);
        Self { entries, slots }
    }

    #[inline]
    fn slot(&self, value: semantic_vocabulary::ValueId) -> Option<usize> {
        self.slots.lookup(value, &self.entries, |entry| entry.value)
    }

    #[inline]
    fn get(&self, value: semantic_vocabulary::ValueId) -> Option<&ConstantEntry<'a>> {
        let slot = self.slot(value)?;
        Some(&self.entries[slot])
    }
}

/// Explicit opt-in folding controls for `ImmediateConstants`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct ImmediateFoldingPolicy {
    pub(crate) signed_power_of_two_remainder: bool,
    pub(crate) power_of_two_multiply_or_divide: bool,
    pub(crate) static_compare: bool,
}

impl ImmediateFoldingPolicy {
    #[cfg(test)]
    pub(crate) const fn all() -> Self {
        Self {
            signed_power_of_two_remainder: true,
            power_of_two_multiply_or_divide: true,
            static_compare: true,
        }
    }
}

/// Function-wide table of fixed-width (`<= 64`-bit) integer and Boolean
/// constants used to select immediate arithmetic, shifts, bitmasks, and
/// comparisons in Stage 05 and elide single-use same-block constant
/// materializations when folded into their consumer.
#[derive(Default)]
pub(crate) struct ImmediateConstants<'a> {
    constants: ConstantTable<'a>,
    add_i64_immediate: bool,
    folding_policy: ImmediateFoldingPolicy, // Opt-in gates for strength reductions and static compares.
    scoped_ranges: super::scoped_ranges::ScopedValueRanges,
}

pub(crate) struct FoldedByteSubsliceIndex<'a> {
    pub immediate: u16,
    pub scalar_type: semantic_vocabulary::ClosedScalarType,
    pub folded_constant: Option<legalized_operations::native_geometry::NativeRow<'a>>,
}

struct FoldedBitwiseAndMask<'a> {
    other: semantic_vocabulary::ValueId,
    constant: semantic_vocabulary::ValueId,
    width: u8,
    folded_constant: Option<legalized_operations::native_geometry::NativeRow<'a>>,
}

struct FoldedBitwiseLogicalImmediate<'a> {
    other: semantic_vocabulary::ValueId,
    constant: semantic_vocabulary::ValueId,
    kind: SelectedInstructionKind,
    folded_constant: Option<legalized_operations::native_geometry::NativeRow<'a>>,
}

struct FoldedShiftImmediate<'a> {
    shift: u8,
    folded_constant: Option<legalized_operations::native_geometry::NativeRow<'a>>,
}

struct FoldedExactAddSubImmediate<'a> {
    other: semantic_vocabulary::ValueId,
    constant: semantic_vocabulary::ValueId,
    emit_add: bool,
    immediate: u16,
    folded_constant: Option<legalized_operations::native_geometry::NativeRow<'a>>,
}

struct FoldedPowerOfTwoShift<'a> {
    other: semantic_vocabulary::ValueId,
    constant: semantic_vocabulary::ValueId,
    constant_type: semantic_vocabulary::ClosedScalarType,
    shift: u8,
    is_divide: bool,
    folded_constant: Option<legalized_operations::native_geometry::NativeRow<'a>>,
}

struct FoldedPowerOfTwoRemainder<'a> {
    dividend: semantic_vocabulary::ValueId,
    constant: semantic_vocabulary::ValueId,
    constant_type: semantic_vocabulary::ClosedScalarType,
    shift: u8,
    folded_constant: Option<legalized_operations::native_geometry::NativeRow<'a>>,
}

pub(crate) struct FoldedStaticCompare<'a> {
    pub result: bool,
    pub folded_constant_value: Option<semantic_vocabulary::ValueId>,
    pub folded_constant: Option<legalized_operations::native_geometry::NativeRow<'a>>,
}

pub(crate) struct FoldedCompareImmediate<'a> {
    pub operand: semantic_vocabulary::ValueId,
    pub constant: semantic_vocabulary::ValueId,
    pub immediate: u16,
    pub invert_branch: bool,
    pub folded_constant: Option<legalized_operations::native_geometry::NativeRow<'a>>,
}

impl<'a> ImmediateConstants<'a> {
    pub(crate) fn boolean_guards(&self) -> &super::scoped_ranges::BooleanGuards {
        &self.scoped_ranges.boolean_guards
    }

    pub(crate) fn scoped_ranges(&self) -> &super::scoped_ranges::ScopedValueRanges {
        &self.scoped_ranges
    }

    #[cfg(test)]
    pub(crate) fn analyze(
        source: &legalized_operations::native_geometry::NativeBody<'a>,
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
    pub(crate) fn analyze_with_aliases(
        source: &legalized_operations::native_geometry::NativeBody<'a>,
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
        Self::analyze_with_scoped_ranges(
            source,
            capabilities,
            branch_suffix_starts,
            pinned_values,
            required_values,
            publication,
            byte_slice_aliases,
            absorbed_branch_constants,
            super::scoped_ranges::ScopedValueRanges::analyze_with_scratch(
                source,
                proved_ranges,
                None,
                &mut Default::default(),
            ),
            ImmediateFoldingPolicy::all(),
        )
    }

    pub(crate) fn empty_with_scoped_ranges(
        scoped_ranges: super::scoped_ranges::ScopedValueRanges,
        folding_policy: ImmediateFoldingPolicy,
    ) -> Self {
        Self {
            folding_policy,
            scoped_ranges,
            ..Self::default()
        }
    }

    #[cfg(test)]
    pub(crate) fn analyze_with_scoped_ranges(
        source: &legalized_operations::native_geometry::NativeBody<'a>,
        capabilities: ImmediateCapabilities,
        branch_suffix_starts: &[usize],
        pinned_values: &[semantic_vocabulary::ValueId],
        required_values: &crate::instruction_selection::selection::value_transport::RequiredValues,
        publication: Option<&target_vocabulary::NativeFunctionPublication>,
        byte_slice_aliases: Option<
            &crate::instruction_selection::selection::construction::scalar_graph::structural::aggregates::scalar_array::ByteSliceArrayAliasPlan,
        >,
        absorbed_branch_constants: &[semantic_vocabulary::OperationId],
        scoped_ranges: super::scoped_ranges::ScopedValueRanges,
        folding_policy: ImmediateFoldingPolicy,
    ) -> Self {
        Self::analyze_in(
            source,
            capabilities,
            branch_suffix_starts,
            pinned_values,
            required_values,
            publication,
            byte_slice_aliases,
            absorbed_branch_constants,
            scoped_ranges,
            folding_policy,
            Vec::new(),
        )
    }

    pub(crate) fn into_entries(self) -> Vec<ConstantEntry<'a>> {
        self.constants.entries
    }

    pub(crate) fn analyze_in(
        source: &legalized_operations::native_geometry::NativeBody<'a>,
        capabilities: ImmediateCapabilities,
        branch_suffix_starts: &[usize],
        pinned_values: &[semantic_vocabulary::ValueId],
        required_values: &crate::instruction_selection::selection::value_transport::RequiredValues,
        publication: Option<&target_vocabulary::NativeFunctionPublication>,
        byte_slice_aliases: Option<
            &crate::instruction_selection::selection::construction::scalar_graph::structural::aggregates::scalar_array::ByteSliceArrayAliasPlan,
        >,
        absorbed_branch_constants: &[semantic_vocabulary::OperationId],
        scoped_ranges: super::scoped_ranges::ScopedValueRanges,
        folding_policy: ImmediateFoldingPolicy,
        mut entries: Vec<ConstantEntry<'a>>,
    ) -> Self {
        let mut subslice_byte_places = Vec::new();
        for (block_index, block) in source.blocks.iter().enumerate() {
            for (index, row) in block.instructions.iter().enumerate() {
                if let Some(LegalizedScalarInstructionKind::ByteSequenceSubslice {
                    result, ..
                }) = row.structural()
                {
                    subslice_byte_places.push(result.place);
                }
                if crate::instruction_selection::selection::value_transport::is_dead_elidable_scalar(
                    row,
                    required_values,
                ) {
                    continue;
                }
                let Some(constant) = row.constant() else {
                    continue;
                };
                let Some(result) = row.result else {
                    continue;
                };
                if fixed_integer_word(result.scalar_type).is_none()
                    && !matches!(
                        result.scalar_type,
                        semantic_vocabulary::ClosedScalarType::BooleanBits(_)
                    )
                {
                    continue;
                }
                entries.push(ConstantEntry {
                    value: result.value,
                    constant,
                    scalar_type: result.scalar_type,
                    block_index,
                    row,
                    usage: ConstantUse::Unused {
                        definition_index: index,
                    },
                });
            }
        }
        if entries.is_empty() {
            return Self {
                folding_policy,
                scoped_ranges,
                constants: ConstantTable {
                    entries,
                    ..Default::default()
                },
                ..Self::default()
            };
        }
        let mut constants = ConstantTable::from_entries(entries);
        if !subslice_byte_places.is_sorted() {
            subslice_byte_places.sort_unstable();
        }
        subslice_byte_places.dedup();

        for value in pinned_values {
            if let Some(slot) = constants.slot(*value) {
                constants.entries[slot].usage = ConstantUse::Retain;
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
                    || byte_slice_aliases.is_some_and(|plan| {
                        plan.is_aliased_array(instruction.operation)
                            || (plan.is_elidable_read(instruction.operation)
                                && instruction
                                    .result
                                    .is_some_and(|result_info| !required_values.contains(&result_info.value)))
                    })
                {
                    continue;
                }
                if index >= branch_suffix
                    && let Some(guard) = scoped_ranges.boolean_guards.get(instruction)
                {
                    if let Some(slot) = constants.slot(guard.operand) {
                        constants.entries[slot].usage = ConstantUse::Retain;
                    }
                    continue;
                }
                instruction.visit_scalar_operands(|value| {
                    if let Some(slot) = constants.slot(value) {
                        constants.entries[slot].record_use(block_index, index);
                    }
                });
            }
            visit_terminator_values(&block.terminator, |value| {
                if let Some(slot) = constants.slot(value) {
                    constants.entries[slot].usage = ConstantUse::Retain;
                }
            });
        }

        for slot in 0..constants.entries.len() {
            let entry = &constants.entries[slot];
            let ConstantUse::Single { instruction_index } = entry.usage else {
                continue;
            };
            if !entry.row.ownership.is_empty() {
                continue;
            }
            let block_index = entry.block_index;
            let block = &source.blocks[block_index];
            let instruction = block.instructions.at(instruction_index);
            if instruction
                .result
                .is_some_and(|result| required_values.bitwise_source(result.value).is_some())
            {
                continue;
            }
            let branch_suffix = branch_suffix_starts[block_index];
            let is_branch_compare = instruction_index == branch_suffix
                && scoped_ranges.boolean_guards.get(instruction).is_none();
            let allow_static_compare = folding_policy.static_compare
                && (!is_branch_compare || block.terminator.cleanup_calls().next().is_none());
            let Some(constant_value) = selected_constant_for(
                &FoldInput {
                    operation: instruction.operation,
                    result: instruction.result,
                    kind: instruction.op_kind(),
                },
                &constants,
                capabilities,
                is_branch_compare,
                allow_static_compare,
                folding_policy,
                &subslice_byte_places,
                &scoped_ranges,
            ) else {
                continue;
            };
            if constant_value == entry.value {
                constants.entries[slot].usage = ConstantUse::Folded(instruction.operation);
            }
        }
        Self {
            constants,
            add_i64_immediate: capabilities.add_i64_immediate,
            folding_policy,
            scoped_ranges,
        }
    }

    pub(crate) fn byte_subslice_index(
        &self,
        operation: &EmissionRow<'_>,
    ) -> Option<FoldedByteSubsliceIndex<'a>> {
        if !self.add_i64_immediate {
            return None;
        }
        let legalized_operations::control_flow::slab::NativeOpKind::Structural(kind) =
            operation.op_kind()
        else {
            return None;
        };
        #[allow(
            clippy::wildcard_enum_match_arm,
            reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
        )]
        let index = match kind {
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
            folded_constant: entry.folded_for(operation.operation),
        })
    }

    #[inline]
    pub(crate) fn is_folded_constant<'row>(
        &self,
        instruction: impl Into<legalized_operations::native_geometry::NativeRow<'row>>,
    ) -> bool {
        let instruction = instruction.into();
        if instruction.constant().is_none() {
            return false;
        };
        let Some(result) = &instruction.result else {
            return false;
        };
        self.entry(result.value).is_some_and(|entry| {
            entry.row.operation == instruction.operation
                && matches!(entry.usage, ConstantUse::Folded(_))
        })
    }

    #[inline]
    fn entry(&self, value: semantic_vocabulary::ValueId) -> Option<&ConstantEntry<'a>> {
        self.constants.get(value)
    }

    fn bitwise_and_mask(
        &self,
        operation: &EmissionRow<'_>,
        architecture: target::Architecture,
    ) -> Option<FoldedBitwiseAndMask<'a>> {
        match_bitwise_and_mask(&FoldInput::from(operation), &self.constants, architecture)
    }

    fn bitwise_logical_immediate(
        &self,
        operation: &EmissionRow<'_>,
        architecture: target::Architecture,
    ) -> Option<FoldedBitwiseLogicalImmediate<'a>> {
        match_bitwise_logical_immediate(&FoldInput::from(operation), &self.constants, architecture)
    }

    fn shift_immediate(&self, operation: &EmissionRow<'_>) -> Option<FoldedShiftImmediate<'a>> {
        use legalized_operations::control_flow::slab::NativeOpKind;
        let op_kind = operation.op_kind();
        let count = match op_kind {
            NativeOpKind::WrappingShiftLeft { count, .. }
            | NativeOpKind::WrappingShiftRight { count, .. } => count,
            NativeOpKind::Structural(kind) => {
                let (LegalizedScalarInstructionKind::ExactShiftLeft { count, .. }
                | LegalizedScalarInstructionKind::ExactShiftRight { count, .. }) = *kind
                else {
                    return None;
                };
                count
            }
            NativeOpKind::Constant(_)
            | NativeOpKind::Call(_)
            | NativeOpKind::NormalizedForeignCall(_)
            | NativeOpKind::BooleanNot { .. }
            | NativeOpKind::BitwiseNot { .. }
            | NativeOpKind::WrappingAdd { .. }
            | NativeOpKind::WrappingSubtract { .. }
            | NativeOpKind::WrappingMultiply { .. }
            | NativeOpKind::BitwiseAnd { .. }
            | NativeOpKind::BitwiseOr { .. }
            | NativeOpKind::BitwiseXor { .. }
            | NativeOpKind::Compare { .. }
            | NativeOpKind::ExactBinary { .. } => return None,
        };
        let result = operation.result?;
        let value_integer = fixed_integer_word(result.scalar_type)?;
        let entry = self.entry(count)?;
        fixed_integer_word(entry.scalar_type)?;
        let shift = decode_shift_constant(op_kind, value_integer.bits(), entry.constant)?;
        Some(FoldedShiftImmediate {
            shift,
            folded_constant: entry.folded_for(operation.operation),
        })
    }

    fn exact_add_subtract_immediate(
        &self,
        operation: &EmissionRow<'_>,
        capabilities: ImmediateCapabilities,
    ) -> Option<FoldedExactAddSubImmediate<'a>> {
        match_exact_add_subtract_immediate(
            &FoldInput::from(operation),
            &self.constants,
            capabilities,
        )
    }

    fn power_of_two_multiply_or_divide(
        &self,
        operation: &EmissionRow<'_>,
    ) -> Option<FoldedPowerOfTwoShift<'a>> {
        if !self.folding_policy.power_of_two_multiply_or_divide {
            return None;
        }
        let (other, constant, entry, shift, is_divide) = match_power_of_two_multiply_or_divide(
            &FoldInput::from(operation),
            &self.constants,
            &self.scoped_ranges,
        )?;
        Some(FoldedPowerOfTwoShift {
            other,
            constant,
            constant_type: entry.scalar_type,
            shift,
            is_divide,
            folded_constant: entry.folded_for(operation.operation),
        })
    }

    fn power_of_two_remainder(
        &self,
        operation: &EmissionRow<'_>,
    ) -> Option<FoldedPowerOfTwoRemainder<'a>> {
        if !self.folding_policy.signed_power_of_two_remainder {
            return None;
        }
        let (dividend, constant, entry, shift) = match_power_of_two_remainder(
            &FoldInput::from(operation),
            &self.constants,
            &self.scoped_ranges,
        )?;
        Some(FoldedPowerOfTwoRemainder {
            dividend,
            constant,
            constant_type: entry.scalar_type,
            shift,
            folded_constant: entry.folded_for(operation.operation),
        })
    }

    pub(crate) fn static_compare(
        &self,
        operation: &EmissionRow<'_>,
    ) -> Option<FoldedStaticCompare<'a>> {
        if !self.folding_policy.static_compare {
            return None;
        }
        let (result, folded_entry) = match_static_compare(
            &FoldInput::from(operation),
            &self.constants,
            &self.scoped_ranges,
        )?;
        let (folded_constant_value, folded_constant) = match folded_entry {
            Some(entry) => (Some(entry.value), entry.folded_for(operation.operation)),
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
        operation: &EmissionRow<'_>,
        capabilities: ImmediateCapabilities,
        is_branch_compare: bool,
    ) -> Option<FoldedCompareImmediate<'a>> {
        match_compare_immediate(
            &FoldInput::from(operation),
            &self.constants,
            capabilities,
            is_branch_compare,
        )
    }
}

fn decode_u12(value: IntegerValue) -> Option<u16> {
    match value {
        IntegerValue::Unsigned(unsigned_value) if unsigned_value <= 4095 => {
            Some(unsigned_value as u16)
        }
        IntegerValue::Signed(signed_value) if (0..=4095).contains(&signed_value) => {
            Some(signed_value as u16)
        }
        IntegerValue::Signed(_) | IntegerValue::Unsigned(_) => None,
    }
}

fn decode_u12_plus_one(value: IntegerValue) -> Option<u16> {
    match value {
        IntegerValue::Unsigned(unsigned_value) if unsigned_value < 4095 => {
            Some((unsigned_value + 1) as u16)
        }
        IntegerValue::Signed(signed_value) if (-1..4095).contains(&signed_value) => {
            Some((signed_value + 1) as u16)
        }
        IntegerValue::Signed(_) | IntegerValue::Unsigned(_) => None,
    }
}

fn decode_signed_u12_delta(value: IntegerValue) -> Option<(bool, u16)> {
    match value {
        IntegerValue::Unsigned(unsigned_value) if unsigned_value <= 4095 => {
            Some((false, unsigned_value as u16))
        }
        IntegerValue::Signed(signed_value) if (0..=4095).contains(&signed_value) => {
            Some((false, signed_value as u16))
        }
        IntegerValue::Signed(signed_value) if (-4095..0).contains(&signed_value) => {
            Some((true, (-signed_value) as u16))
        }
        IntegerValue::Signed(_) | IntegerValue::Unsigned(_) => None,
    }
}

struct FoldInput<'a> {
    operation: semantic_vocabulary::OperationId,
    result: Option<legalized_operations::LegalizedValueDefinition>,
    kind: legalized_operations::control_flow::slab::NativeOpKind<'a>,
}
impl<'a> From<&'a EmissionRow<'a>> for FoldInput<'a> {
    fn from(input: &'a EmissionRow<'a>) -> Self {
        Self {
            operation: input.operation,
            result: input.result,
            kind: input.op_kind(),
        }
    }
}
fn match_exact_add_subtract_immediate<'a>(
    instruction: &FoldInput<'_>,
    constants: &ConstantTable<'a>,
    capabilities: ImmediateCapabilities,
) -> Option<FoldedExactAddSubImmediate<'a>> {
    let legalized_operations::control_flow::slab::NativeOpKind::ExactBinary {
        operator,
        left,
        right,
        ..
    } = instruction.kind
    else {
        return None;
    };
    let addition = match operator {
        legalized_operations::LegalizedExactIntegerOperator::Add => true,
        legalized_operations::LegalizedExactIntegerOperator::Subtract => false,
        legalized_operations::LegalizedExactIntegerOperator::Divide
        | legalized_operations::LegalizedExactIntegerOperator::Multiply
        | legalized_operations::LegalizedExactIntegerOperator::Remainder => return None,
    };
    let result_type = instruction.result?.scalar_type;
    fixed_integer_word(result_type)?;
    let try_candidate = |other, constant| {
        let entry = constants.get(constant)?;
        if entry.scalar_type != result_type {
            return None;
        }
        let (negative, immediate) = decode_signed_u12_delta(entry.constant)?;
        let emit_add = addition != negative;
        let supported = if emit_add {
            capabilities.add_i64_immediate
        } else {
            capabilities.subtract_i64_immediate
        };
        supported.then(|| FoldedExactAddSubImmediate {
            other,
            constant,
            emit_add,
            immediate,
            folded_constant: entry.folded_for(instruction.operation),
        })
    };
    // Only addition can move a constant from the left to the immediate slot.
    try_candidate(left, right).or_else(|| {
        if addition {
            try_candidate(right, left)
        } else {
            None
        }
    })
}

fn match_compare_immediate<'a>(
    instruction: &FoldInput<'_>,
    constants: &ConstantTable<'a>,
    capabilities: ImmediateCapabilities,
    is_branch_compare: bool,
) -> Option<FoldedCompareImmediate<'a>> {
    use legalized_operations::LegalizedScalarComparison::{Equal, LessOrEqual};

    let legalized_operations::control_flow::slab::NativeOpKind::Compare {
        predicate,
        operand_type: &operand_type,
        right_operand_type: &right_operand_type,
        left,
        right,
    } = instruction.kind
    else {
        return None;
    };
    let result = instruction.result?;
    if !matches!(
        result.scalar_type,
        semantic_vocabulary::ClosedScalarType::BooleanBits(_)
    ) || operand_type != right_operand_type
        || super::boolean_value::comparison_signedness(operand_type, predicate).is_none()
    {
        return None;
    }
    let try_candidate = |operand, constant, invert_branch: bool| {
        let entry = constants.get(constant)?;
        if entry.scalar_type != operand_type {
            return None;
        }
        let immediate = if invert_branch {
            decode_u12_plus_one(entry.constant)?
        } else {
            decode_u12(entry.constant)?
        };
        if immediate != 0 && !capabilities.compare_i64_immediate {
            return None;
        }
        Some(FoldedCompareImmediate {
            operand,
            constant,
            immediate,
            invert_branch,
            folded_constant: entry.folded_for(instruction.operation),
        })
    };

    // Branch lowering swaps the inputs of <=. Try the direct encoding first.
    let (operand, constant) = if is_branch_compare && predicate == LessOrEqual {
        (right, left)
    } else {
        (left, right)
    };
    try_candidate(operand, constant, false).or_else(|| {
        if predicate == Equal {
            try_candidate(constant, operand, false)
        } else if is_branch_compare {
            // Only integer ordering reaches here. k < x becomes !(x < k + 1),
            // and x <= k becomes x < k + 1 by cancelling the branch swap.
            try_candidate(constant, operand, true)
        } else {
            None
        }
    })
}

fn decode_integer_constant_bits(value: IntegerValue) -> Option<u64> {
    match value {
        IntegerValue::Unsigned(bits) => u64::try_from(bits).ok(),
        IntegerValue::Signed(bits) => i64::try_from(bits).ok().map(|signed| signed as u64),
    }
}

fn decode_shift_constant(
    kind: legalized_operations::control_flow::slab::NativeOpKind<'_>,
    value_bits: u16,
    count_value: IntegerValue,
) -> Option<u8> {
    use legalized_operations::control_flow::slab::NativeOpKind;
    match kind {
        NativeOpKind::Structural(kind) => {
            let (LegalizedScalarInstructionKind::ExactShiftLeft { .. }
            | LegalizedScalarInstructionKind::ExactShiftRight { .. }) = *kind
            else {
                return None;
            };
            match count_value {
                IntegerValue::Unsigned(count) if count < u128::from(value_bits) => {
                    Some(count as u8)
                }
                IntegerValue::Signed(count) if (0..i128::from(value_bits)).contains(&count) => {
                    Some(count as u8)
                }
                IntegerValue::Signed(_) | IntegerValue::Unsigned(_) => None,
            }
        }
        NativeOpKind::WrappingShiftLeft { .. } | NativeOpKind::WrappingShiftRight { .. } => {
            match count_value {
                IntegerValue::Unsigned(count) => {
                    let count = u64::try_from(count).ok()?;
                    Some((count % u64::from(value_bits)) as u8)
                }
                IntegerValue::Signed(count) => {
                    let count = i64::try_from(count).ok()?;
                    Some(count.rem_euclid(i64::from(value_bits)) as u8)
                }
            }
        }
        NativeOpKind::Constant(_)
        | NativeOpKind::Call(_)
        | NativeOpKind::NormalizedForeignCall(_)
        | NativeOpKind::BooleanNot { .. }
        | NativeOpKind::BitwiseNot { .. }
        | NativeOpKind::WrappingAdd { .. }
        | NativeOpKind::WrappingSubtract { .. }
        | NativeOpKind::WrappingMultiply { .. }
        | NativeOpKind::BitwiseAnd { .. }
        | NativeOpKind::BitwiseOr { .. }
        | NativeOpKind::BitwiseXor { .. }
        | NativeOpKind::Compare { .. }
        | NativeOpKind::ExactBinary { .. } => None,
    }
}

fn match_byte_subslice_index<'a>(
    instruction: &FoldInput<'_>,
    constants: &ConstantTable<'a>,
    capabilities: ImmediateCapabilities,
    subslice_byte_places: &[semantic_vocabulary::PlaceId],
) -> Option<semantic_vocabulary::ValueId> {
    if !capabilities.add_i64_immediate {
        return None;
    }
    let legalized_operations::control_flow::slab::NativeOpKind::Structural(kind) = instruction.kind
    else {
        return None;
    };
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
    )]
    let (source, index) = match kind {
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
    let entry = constants.get(index)?;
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
        IntegerValue::Unsigned(unsigned_value)
            if unsigned_value >= 1 && unsigned_value.is_power_of_two() =>
        {
            unsigned_value
        }
        IntegerValue::Signed(signed_value)
            if signed_value >= 1 && (signed_value as u128).is_power_of_two() =>
        {
            signed_value as u128
        }
        IntegerValue::Signed(_) | IntegerValue::Unsigned(_) => return None,
    };
    let shift = magnitude.trailing_zeros() as u8;
    (u16::from(shift) < value_bits && shift <= 63).then_some(shift)
}

fn match_power_of_two_multiply_or_divide<'b, 'a>(
    instruction: &FoldInput<'_>,
    constants: &'b ConstantTable<'a>,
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
    use legalized_operations::control_flow::slab::NativeOpKind;
    let (is_divide, candidates): (
        bool,
        [(semantic_vocabulary::ValueId, semantic_vocabulary::ValueId); 2],
    ) = match instruction.kind {
        NativeOpKind::WrappingMultiply { left, right }
        | NativeOpKind::ExactBinary {
            operator: legalized_operations::LegalizedExactIntegerOperator::Multiply,
            left,
            right,
            ..
        } => (false, [(right, left), (left, right)]),
        NativeOpKind::Structural(kind) => {
            let LegalizedScalarInstructionKind::WrappingDivide { left, right, .. } = *kind else {
                return None;
            };
            if value_integer.sign() == IntegerSign::Signed
                && !scoped_ranges.nonnegative_at(instruction.operation, left)
            {
                return None;
            }
            (true, [(right, left), (right, left)])
        }
        NativeOpKind::ExactBinary {
            operator: legalized_operations::LegalizedExactIntegerOperator::Divide,
            left,
            right,
            ..
        } => {
            if value_integer.sign() == IntegerSign::Signed
                && !scoped_ranges.nonnegative_at(instruction.operation, left)
            {
                return None;
            }
            (true, [(right, left), (right, left)])
        }
        NativeOpKind::ExactBinary {
            operator:
                legalized_operations::LegalizedExactIntegerOperator::Add
                | legalized_operations::LegalizedExactIntegerOperator::Subtract
                | legalized_operations::LegalizedExactIntegerOperator::Remainder,
            ..
        }
        | NativeOpKind::Constant(_)
        | NativeOpKind::Call(_)
        | NativeOpKind::NormalizedForeignCall(_)
        | NativeOpKind::BooleanNot { .. }
        | NativeOpKind::BitwiseNot { .. }
        | NativeOpKind::WrappingAdd { .. }
        | NativeOpKind::WrappingSubtract { .. }
        | NativeOpKind::WrappingShiftLeft { .. }
        | NativeOpKind::WrappingShiftRight { .. }
        | NativeOpKind::BitwiseAnd { .. }
        | NativeOpKind::BitwiseOr { .. }
        | NativeOpKind::BitwiseXor { .. }
        | NativeOpKind::Compare { .. } => return None,
    };
    let candidates = if is_divide {
        &candidates[..1]
    } else {
        &candidates[..]
    };
    for &(constant_value, other) in candidates {
        let Some(entry) = constants.get(constant_value) else {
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

fn match_power_of_two_remainder<'b, 'a>(
    instruction: &FoldInput<'_>,
    constants: &'b ConstantTable<'a>,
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
    use legalized_operations::control_flow::slab::NativeOpKind;
    let (left, right) = match instruction.kind {
        NativeOpKind::ExactBinary {
            operator: legalized_operations::LegalizedExactIntegerOperator::Remainder,
            left,
            right,
            ..
        } => (left, right),
        NativeOpKind::Structural(kind) => {
            let LegalizedScalarInstructionKind::WrappingRemainder { left, right, .. } = *kind
            else {
                return None;
            };
            (left, right)
        }
        NativeOpKind::ExactBinary {
            operator:
                legalized_operations::LegalizedExactIntegerOperator::Add
                | legalized_operations::LegalizedExactIntegerOperator::Subtract
                | legalized_operations::LegalizedExactIntegerOperator::Multiply
                | legalized_operations::LegalizedExactIntegerOperator::Divide,
            ..
        }
        | NativeOpKind::Constant(_)
        | NativeOpKind::Call(_)
        | NativeOpKind::NormalizedForeignCall(_)
        | NativeOpKind::BooleanNot { .. }
        | NativeOpKind::BitwiseNot { .. }
        | NativeOpKind::WrappingAdd { .. }
        | NativeOpKind::WrappingSubtract { .. }
        | NativeOpKind::WrappingMultiply { .. }
        | NativeOpKind::WrappingShiftLeft { .. }
        | NativeOpKind::WrappingShiftRight { .. }
        | NativeOpKind::BitwiseAnd { .. }
        | NativeOpKind::BitwiseOr { .. }
        | NativeOpKind::BitwiseXor { .. }
        | NativeOpKind::Compare { .. } => return None,
    };
    if !scoped_ranges.nonnegative_at(instruction.operation, left) {
        return None;
    }
    let entry = constants.get(right)?;
    if entry.scalar_type != result.scalar_type {
        return None;
    }
    let shift = decode_power_of_two_shift(entry.constant, value_integer.bits())?;
    Some((left, right, entry, shift))
}

fn match_static_compare<'b, 'a>(
    instruction: &FoldInput<'_>,
    constants: &'b ConstantTable<'a>,
    scoped_ranges: &super::scoped_ranges::ScopedValueRanges,
) -> Option<(bool, Option<&'b ConstantEntry<'a>>)> {
    let legalized_operations::control_flow::slab::NativeOpKind::Compare {
        operand_type,
        right_operand_type,
        left,
        right,
        ..
    } = instruction.kind
    else {
        return None;
    };
    if constants.get(left).is_some() && constants.get(right).is_some() {
        return None;
    }
    let decided = scoped_ranges.decided_comparison_types(
        *operand_type,
        *right_operand_type,
        instruction.result,
    )?;
    let folded_entry = constants.get(right).or_else(|| constants.get(left));
    Some((decided, folded_entry))
}

fn selected_constant_for(
    instruction: &FoldInput<'_>,
    constants: &ConstantTable<'_>,
    capabilities: ImmediateCapabilities,
    is_branch_compare: bool,
    allow_static_compare: bool,
    folding_policy: ImmediateFoldingPolicy,
    subslice_byte_places: &[semantic_vocabulary::PlaceId],
    scoped_ranges: &super::scoped_ranges::ScopedValueRanges,
) -> Option<semantic_vocabulary::ValueId> {
    if let Some(folded) = match_exact_add_subtract_immediate(instruction, constants, capabilities) {
        return Some(folded.constant);
    }
    if folding_policy.power_of_two_multiply_or_divide
        && let Some((_, constant, _, _, _)) =
            match_power_of_two_multiply_or_divide(instruction, constants, scoped_ranges)
    {
        return Some(constant);
    }
    if folding_policy.signed_power_of_two_remainder
        && let Some((_, constant, _, _)) =
            match_power_of_two_remainder(instruction, constants, scoped_ranges)
    {
        return Some(constant);
    }
    if allow_static_compare
        && let Some((_, folded_entry)) = match_static_compare(instruction, constants, scoped_ranges)
    {
        return folded_entry.map(|entry| entry.value);
    }
    if let Some(folded) =
        match_compare_immediate(instruction, constants, capabilities, is_branch_compare)
    {
        return Some(folded.constant);
    }
    if let Some(constant) =
        match_byte_subslice_index(instruction, constants, capabilities, subslice_byte_places)
    {
        return Some(constant);
    }
    if let Some(folded) = match_bitwise_and_mask(instruction, constants, capabilities.architecture)
    {
        return Some(folded.constant);
    }
    if let Some(folded) =
        match_bitwise_logical_immediate(instruction, constants, capabilities.architecture)
    {
        return Some(folded.constant);
    }
    let result = instruction.result?;
    let value_integer = fixed_integer_word(result.scalar_type)?;
    use legalized_operations::control_flow::slab::NativeOpKind;
    let count = match instruction.kind {
        NativeOpKind::WrappingShiftLeft { count, .. }
        | NativeOpKind::WrappingShiftRight { count, .. } => count,
        NativeOpKind::Structural(kind) => {
            let (LegalizedScalarInstructionKind::ExactShiftLeft { count, .. }
            | LegalizedScalarInstructionKind::ExactShiftRight { count, .. }) = *kind
            else {
                return None;
            };
            count
        }
        NativeOpKind::Constant(_)
        | NativeOpKind::Call(_)
        | NativeOpKind::NormalizedForeignCall(_)
        | NativeOpKind::BooleanNot { .. }
        | NativeOpKind::BitwiseNot { .. }
        | NativeOpKind::WrappingAdd { .. }
        | NativeOpKind::WrappingSubtract { .. }
        | NativeOpKind::WrappingMultiply { .. }
        | NativeOpKind::BitwiseAnd { .. }
        | NativeOpKind::BitwiseOr { .. }
        | NativeOpKind::BitwiseXor { .. }
        | NativeOpKind::Compare { .. }
        | NativeOpKind::ExactBinary { .. } => return None,
    };
    let entry = constants.get(count)?;
    fixed_integer_word(entry.scalar_type)?;
    decode_shift_constant(instruction.kind, value_integer.bits(), entry.constant)?;
    Some(count)
}

fn match_bitwise_and_mask<'a>(
    operation: &FoldInput<'_>,
    constants: &ConstantTable<'a>,
    architecture: target::Architecture,
) -> Option<FoldedBitwiseAndMask<'a>> {
    let legalized_operations::control_flow::slab::NativeOpKind::BitwiseAnd { left, right } =
        operation.kind
    else {
        return None;
    };
    let result = operation.result?;
    fixed_integer_word(result.scalar_type)?;
    for (constant_value, other) in [(right, left), (left, right)] {
        let Some(entry) = constants.get(constant_value) else {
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
            folded_constant: entry.folded_for(operation.operation),
        });
    }
    None
}

fn match_bitwise_logical_immediate<'a>(
    operation: &FoldInput<'_>,
    constants: &ConstantTable<'a>,
    architecture: target::Architecture,
) -> Option<FoldedBitwiseLogicalImmediate<'a>> {
    use legalized_operations::control_flow::slab::NativeOpKind;
    let (left, right, make_kind): (_, _, fn(u64) -> SelectedInstructionKind) = match operation.kind
    {
        NativeOpKind::BitwiseAnd { left, right } => (left, right, |mask| {
            SelectedInstructionKind::BitwiseAndI64Immediate { mask }
        }),
        NativeOpKind::BitwiseOr { left, right } => (left, right, |mask| {
            SelectedInstructionKind::BitwiseOrI64Immediate { mask }
        }),
        NativeOpKind::BitwiseXor { left, right } => (left, right, |mask| {
            SelectedInstructionKind::BitwiseXorI64Immediate { mask }
        }),
        NativeOpKind::Constant(_)
        | NativeOpKind::Call(_)
        | NativeOpKind::NormalizedForeignCall(_)
        | NativeOpKind::BooleanNot { .. }
        | NativeOpKind::BitwiseNot { .. }
        | NativeOpKind::WrappingAdd { .. }
        | NativeOpKind::WrappingSubtract { .. }
        | NativeOpKind::WrappingMultiply { .. }
        | NativeOpKind::WrappingShiftLeft { .. }
        | NativeOpKind::WrappingShiftRight { .. }
        | NativeOpKind::Compare { .. }
        | NativeOpKind::ExactBinary { .. }
        | NativeOpKind::Structural(_) => return None,
    };
    let result = operation.result?;
    fixed_integer_word(result.scalar_type)?;
    for (constant_value, other) in [(right, left), (left, right)] {
        let Some(entry) = constants.get(constant_value) else {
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
            folded_constant: entry.folded_for(operation.operation),
        });
    }
    None
}

pub(crate) fn visit_path_runtime_indices(
    path: &[terminal_psi::StructuralPathSegment],
    visit: &mut impl FnMut(semantic_vocabulary::ValueId),
) {
    for segment in path {
        if let Some((index, _)) = segment.runtime_index() {
            visit(index);
        }
    }
}

pub(crate) fn visit_call_values(
    call: &legalized_operations::LegalizedScalarCall,
    visit: &mut impl FnMut(semantic_vocabulary::ValueId),
) {
    if let Some(selector) = call.target.selector() {
        visit(selector);
    }
    for argument in call.arguments.iter() {
        if let Some(value) = argument.scalar_source() {
            visit(value);
        }
        if let legalized_operations::LegalizedScalarArgument::Structural {
            semantic, indices, ..
        } = argument
        {
            visit_path_runtime_indices(&semantic.path, visit);
            for index in indices.iter() {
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
        visit_path_runtime_indices(&binding.semantic.argument.path, visit);
        for index in binding.indices.iter() {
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
        Terminator::ExternalCompletion {
            arguments,
            structural_arguments,
            ..
        } => {
            for argument in arguments.iter() {
                visit(argument.source.source_value());
            }
            for argument in structural_arguments.iter() {
                visit_path_runtime_indices(&argument.path, &mut visit);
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
        Terminator::StructuralCase {
            path,
            cases,
            indices,
            ..
        } => {
            visit_path_runtime_indices(path, &mut visit);
            for index in indices.iter() {
                visit(index.operand.value);
            }
            for case in cases.iter() {
                for binding in case.structural_bindings.iter() {
                    visit_path_runtime_indices(&binding.semantic.argument.path, &mut visit);
                    for index in binding.indices.iter() {
                        visit(index.operand.value);
                    }
                }
            }
        }
        Terminator::EliminateEmpty { path, .. } => {
            visit_path_runtime_indices(path, &mut visit);
        }
        Terminator::Crash { .. } => {}
        Terminator::PrivilegeExit {
            operands,
            restored_registers,
            ..
        } => {
            for value in operands.iter() {
                visit(*value);
            }
            if let Some(regs) = restored_registers {
                visit_path_runtime_indices(&regs.path, &mut visit);
                for index in regs.indices.iter() {
                    visit(index.operand.value);
                }
            }
        }
    }
}

pub(crate) fn merged_operation_provenance(
    folded_constant: Option<legalized_operations::native_geometry::NativeRow<'_>>,
    operation: &EmissionRow<'_>,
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
    operation: &EmissionRow<'_>,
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
                    constraints,
                ),
                &[raw, output],
                super::super::value_provenance(result.value),
            )?;
            Ok(output)
        }
    };
    use legalized_operations::control_flow::slab::NativeOpKind;
    let op_kind = operation.op_kind();
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
    )]
    Ok(match op_kind {
        NativeOpKind::Constant(ref value) => {
            if matches!(
                scalar_type,
                semantic_vocabulary::ClosedScalarType::BooleanBits(_)
            ) && !matches!(value, IntegerValue::Unsigned(0 | 1))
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
            let output = builder.register(result.value, result.definition_site, scalar_type)?;
            builder.emit_materialize_i64(
                *value,
                output,
                operation_provenance(operation, [result.value]),
            )?;
            output
        }
        NativeOpKind::BitwiseAnd {
            ref left,
            ref right,
        }
        | NativeOpKind::BitwiseOr {
            ref left,
            ref right,
        }
        | NativeOpKind::BitwiseXor {
            ref left,
            ref right,
        } => {
            if let Some(source) = builder.required_values.bitwise_source(result.value) {
                let (_, input, _, input_type) = builder.resolve(source).ok_or_else(invalid)?;
                if input_type != scalar_type {
                    return Err(invalid());
                }
                let output = builder.register(result.value, result.definition_site, scalar_type)?;
                builder.emit_integer(
                    SelectedInstructionKind::CopyI64,
                    constraints.copy_i64,
                    &[input, output],
                    operation_provenance(operation, [*left, *right, result.value]),
                )?;
                return Ok(output);
            }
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
                    constraints.extend_integer_word,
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
                    constraints.extend_integer_word,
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
            #[allow(
                clippy::wildcard_enum_match_arm,
                reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
            )]
            builder.emit_integer(
                match op_kind {
                    NativeOpKind::BitwiseOr { .. } => SelectedInstructionKind::BitwiseOrI64,
                    NativeOpKind::BitwiseXor { .. } => SelectedInstructionKind::BitwiseXorI64,
                    _ => SelectedInstructionKind::BitwiseAndI64,
                },
                constraints.subtract_i64,
                &[left_register, right_register, output],
                operation_provenance(operation, [*left, *right, result.value]),
            )?;
            output
        }
        NativeOpKind::BitwiseNot { ref operand } => {
            let (_, input, _, operand_type) = builder.resolve(*operand).ok_or_else(invalid)?;
            if operand_type != scalar_type || fixed_integer_word(scalar_type).is_none() {
                return Err(invalid());
            }
            let raw = builder.register(result.value, result.definition_site, scalar_type)?;
            builder.emit_integer(
                SelectedInstructionKind::BitwiseNotI64,
                constraints.copy_i64,
                &[input, raw],
                operation_provenance(operation, [*operand, result.value]),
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
        NativeOpKind::Structural(LegalizedScalarInstructionKind::BitOp {
            operation: bit_op,
            operand,
        }) => {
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
                    constraints.extend_integer_word,
                ),
                (32, semantic_vocabulary::ScalarBitOperation::TrailingZeros) => (
                    SelectedInstructionKind::TrailingZerosU32,
                    constraints.extend_integer_word,
                ),
                (64, semantic_vocabulary::ScalarBitOperation::LeadingZeros) => (
                    SelectedInstructionKind::LeadingZerosU64,
                    constraints.extend_integer_word,
                ),
                (32, semantic_vocabulary::ScalarBitOperation::LeadingZeros) => (
                    SelectedInstructionKind::LeadingZerosU32,
                    constraints.extend_integer_word,
                ),
                (64, semantic_vocabulary::ScalarBitOperation::SwapBytes) => {
                    (SelectedInstructionKind::SwapBytesU64, constraints.copy_i64)
                }
                (32, semantic_vocabulary::ScalarBitOperation::SwapBytes) => {
                    (SelectedInstructionKind::SwapBytesU32, constraints.copy_i64)
                }
                (64, semantic_vocabulary::ScalarBitOperation::CountOnes) => (
                    SelectedInstructionKind::CountOnesU64,
                    constraints.count_ones_u64.ok_or_else(invalid)?,
                ),
                (32, semantic_vocabulary::ScalarBitOperation::CountOnes) => (
                    SelectedInstructionKind::CountOnesU32,
                    constraints.count_ones_u32.ok_or_else(invalid)?,
                ),
                _ => return Err(invalid()),
            };
            let output = builder.register(result.value, result.definition_site, scalar_type)?;
            builder.emit_integer(
                kind,
                constraint_key,
                &[input, output],
                operation_provenance(operation, [*operand, result.value]),
            )?;
            output
        }
        NativeOpKind::Structural(LegalizedScalarInstructionKind::SaturatingBinary {
            operator,
            left,
            right,
        }) => {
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
            let mut provenance = operation_provenance(operation, [*left, *right, result.value]);
            let mut pinned = false;
            let (kind, constraint, scratch) = match *operator {
                Operator::Add | Operator::Subtract => saturating_add_or_subtract_selection(
                    *operator == Operator::Add,
                    carrier,
                    constraints,
                ),
                Operator::Multiply => (
                    SelectedInstructionKind::SaturatingMultiply { carrier },
                    saturating_multiply_selection(carrier, constraints),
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
                    provenance.extend_obligations([obligation]);
                    pinned = environment.target().architecture == target::Architecture::X86_64;
                    saturating_division_selection(
                        matches!(operator, Operator::Divide { .. }),
                        carrier,
                        obligation,
                        builder.payloads.exact_facts.push(accepted_fact),
                        constraints,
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
                    comparison_width: semantic_vocabulary::BooleanWidth::BYTE,
                    state: builder,
                    value: result.value,
                    site: result.definition_site,
                    provenance: super::super::value_provenance(result.value),
                }
                .clamp_saturating_word(raw, integer)?;
                builder.copy(limited, result.value, result.definition_site, scalar_type)?
            }
        }
        NativeOpKind::Structural(LegalizedScalarInstructionKind::TrappingBinary {
            form,
            left,
            right,
        }) => {
            let (_, left_register, _, left_type) = builder.resolve(*left).ok_or_else(invalid)?;
            let (_, right_register, _, right_type) = builder.resolve(*right).ok_or_else(invalid)?;
            let integer = fixed_integer_word(scalar_type).ok_or_else(invalid)?;
            if left_type != scalar_type
                || !carries_trapping(scalar_type, form.carrier)
                || !trapping_right_type(*form, scalar_type, right_type)
            {
                return Err(invalid());
            }
            let provenance = operation_provenance(operation, [*left, *right, result.value]);
            if form.carrier.bits() == integer.bits() {
                let output = builder.register(result.value, result.definition_site, scalar_type)?;
                let constraint = trapping_constraint(*form, constraints)?;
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
                    constraints,
                    result,
                    integer,
                    *form,
                    (*left, left_register),
                    (*right, right_register),
                    provenance,
                )?
            }
        }
        NativeOpKind::Structural(LegalizedScalarInstructionKind::TrappingConvert {
            form,
            source,
            operand,
        }) => {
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
            let provenance = operation_provenance(operation, [*operand, result.value]);
            if form.carrier.bits() == integer.bits() {
                let output = builder.register(result.value, result.definition_site, scalar_type)?;
                let scratch = instruction_scratch(builder, 2, IntegerSign::Unsigned)?;
                builder.emit_integer(
                    SelectedInstructionKind::TrappingInteger { form: *form },
                    trapping_constraint(*form, constraints)?,
                    &[input, output, scratch],
                    provenance,
                )?;
                output
            } else {
                select_partial_trapping_convert(
                    builder,
                    constraints,
                    result,
                    integer,
                    *form,
                    input,
                    provenance,
                )?
            }
        }
        NativeOpKind::Structural(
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
            },
        ) => {
            let divides = matches!(
                op_kind,
                NativeOpKind::Structural(LegalizedScalarInstructionKind::WrappingDivide { .. })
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
                    (SelectedInstructionKind::CopyI64, constraints.copy_i64)
                } else {
                    (
                        SelectedInstructionKind::ShiftRightU64Immediate {
                            shift: folded.shift,
                        },
                        constraints.extend_integer_word,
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
            if !divides && let Some(folded) = immediate_constants.power_of_two_remainder(operation)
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
            let (kind, key) = selection.kind_and_key(
                *obligation,
                builder.payloads.exact_facts.push(*accepted_fact),
                constraints,
            );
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
                let (kind, key) = crate::instruction_selection::selection::scalar_call_abi::integer_carrier_transfer(scalar_type, constraints);
                builder.emit_integer(
                    kind,
                    key,
                    &[raw, output],
                    super::super::value_provenance(result.value),
                )?;
                output
            }
        }
        NativeOpKind::WrappingAdd {
            ref left,
            ref right,
        }
        | NativeOpKind::WrappingSubtract {
            ref left,
            ref right,
        }
        | NativeOpKind::WrappingMultiply {
            ref left,
            ref right,
        } => {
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
                    (SelectedInstructionKind::CopyI64, constraints.copy_i64)
                } else {
                    (
                        SelectedInstructionKind::ShiftLeftI64Immediate {
                            shift: folded.shift,
                        },
                        constraints.extend_integer_word,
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
            #[allow(
                clippy::wildcard_enum_match_arm,
                reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
            )]
            let (kind, key) = match op_kind {
                NativeOpKind::WrappingSubtract { .. } => (
                    SelectedInstructionKind::WrappingSubtractI64,
                    constraints.subtract_i64,
                ),
                NativeOpKind::WrappingMultiply { .. } => (
                    SelectedInstructionKind::WrappingMultiplyI64,
                    constraints.multiply_i64,
                ),
                _ => (SelectedInstructionKind::WrappingAddI64, constraints.add_i64),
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
                operation_provenance(operation, [*left, *right, result.value]),
            )?;
            let normalization =
                crate::instruction_selection::selection::scalar_call_abi::integer_carrier_normalization(scalar_type);
            normalized_result(builder, normalization, raw)?
        }
        NativeOpKind::WrappingShiftLeft { value, count }
        | NativeOpKind::WrappingShiftRight { value, count }
        | NativeOpKind::Structural(
            &LegalizedScalarInstructionKind::ExactShiftLeft { value, count, .. }
            | &LegalizedScalarInstructionKind::ExactShiftRight { value, count, .. },
        ) => {
            let (value, count) = (&value, &count);
            let (_, value_register, _, resolved_value_type) =
                builder.resolve(*value).ok_or_else(invalid)?;
            if resolved_value_type != scalar_type {
                return Err(invalid());
            }
            let value_integer = fixed_integer_word(scalar_type).ok_or_else(invalid)?;
            #[allow(
                clippy::wildcard_enum_match_arm,
                reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
            )]
            let proof = match op_kind {
                NativeOpKind::Structural(
                    LegalizedScalarInstructionKind::ExactShiftLeft {
                        obligation,
                        accepted_fact,
                        ..
                    }
                    | LegalizedScalarInstructionKind::ExactShiftRight {
                        obligation,
                        accepted_fact,
                        ..
                    },
                ) => Some((*obligation, *accepted_fact)),
                _ => None,
            };
            let left_shift = matches!(
                op_kind,
                NativeOpKind::WrappingShiftLeft { .. }
                    | NativeOpKind::Structural(
                        LegalizedScalarInstructionKind::ExactShiftLeft { .. }
                    )
            );
            let signed = value_integer.sign() == IntegerSign::Signed;
            let normalization = if proof.is_some() {
                SelectedInstructionKind::CopyI64
            } else {
                crate::instruction_selection::selection::scalar_call_abi::integer_carrier_normalization(scalar_type)
            };
            if let Some(folded) = immediate_constants.shift_immediate(operation) {
                if folded.folded_constant.is_none() {
                    let (_, _, _, count_type) = builder.resolve(*count).ok_or_else(invalid)?;
                    fixed_integer_word(count_type).ok_or_else(invalid)?;
                }
                let (kind, key) = if folded.shift == 0 {
                    (SelectedInstructionKind::CopyI64, constraints.copy_i64)
                } else if left_shift {
                    (
                        SelectedInstructionKind::ShiftLeftI64Immediate {
                            shift: folded.shift,
                        },
                        constraints.extend_integer_word,
                    )
                } else if signed {
                    (
                        SelectedInstructionKind::ShiftRightI64Immediate {
                            shift: folded.shift,
                        },
                        constraints.extend_integer_word,
                    )
                } else {
                    (
                        SelectedInstructionKind::ShiftRightU64Immediate {
                            shift: folded.shift,
                        },
                        constraints.extend_integer_word,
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
            let count_integer = fixed_integer_word(count_type).ok_or_else(invalid)?;
            if proof.is_none() && value_integer.bits() < 64 {
                count_register = super::super::ValueSequence {
                    comparison_width: semantic_vocabulary::BooleanWidth::BYTE,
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
                        accepted_fact: builder.payloads.exact_facts.push(accepted_fact),
                    }
                }
                (Some((obligation, accepted_fact)), false) if signed => {
                    SelectedInstructionKind::ExactShiftRightI64 {
                        obligation,
                        accepted_fact: builder.payloads.exact_facts.push(accepted_fact),
                    }
                }
                (Some((obligation, accepted_fact)), false) => {
                    SelectedInstructionKind::ExactShiftRightU64 {
                        obligation,
                        accepted_fact: builder.payloads.exact_facts.push(accepted_fact),
                    }
                }
            };
            let key = constraints.shift_i64;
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
                        work: operation.work.to_vec(),
                        ..Default::default()
                    },
                ),
            )?;
            normalized_result(builder, normalization, raw)?
        }
        NativeOpKind::ExactBinary {
            ref operator,
            ref left,
            ref right,
            ref obligation,
            accepted_fact,
        } => {
            let capabilities = ImmediateCapabilities {
                architecture: environment.target().architecture,
                add_i64_immediate: builder
                    .catalog
                    .constraint(constraints.add_i64_immediate)
                    .is_some(),
                subtract_i64_immediate: builder
                    .catalog
                    .constraint(constraints.subtract_i64_immediate)
                    .is_some(),
                compare_i64_immediate: builder
                    .catalog
                    .constraint(constraints.compare_i64_immediate)
                    .is_some(),
            };
            if let Some(folded) =
                immediate_constants.exact_add_subtract_immediate(operation, capabilities)
            {
                let (_, other_register, _, other_type) =
                    builder.resolve(folded.other).ok_or_else(invalid)?;
                // The matcher admits only fixed words. Address arithmetic uses
                // the general path below with its distinct operand rules.
                if other_type != scalar_type
                    || (folded.folded_constant.is_none()
                        && builder.resolve(folded.constant).ok_or_else(invalid)?.3 != scalar_type)
                {
                    return Err(invalid());
                }
                let output = builder.register(result.value, result.definition_site, scalar_type)?;
                let immediate = selected_instructions::SelectedInt64Immediate::unsigned(
                    folded.immediate.into(),
                );
                let (kind, key) = if folded.emit_add {
                    (
                        SelectedInstructionKind::ExactAddI64Immediate {
                            immediate,
                            obligation: *obligation,
                            accepted_fact: builder.payloads.exact_facts.push(*accepted_fact),
                        },
                        constraints.add_i64_immediate,
                    )
                } else {
                    (
                        SelectedInstructionKind::ExactSubtractI64Immediate {
                            immediate,
                            obligation: *obligation,
                            accepted_fact: builder.payloads.exact_facts.push(*accepted_fact),
                        },
                        constraints.subtract_i64_immediate,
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
                    (SelectedInstructionKind::CopyI64, constraints.copy_i64)
                } else if folded.is_divide {
                    (
                        SelectedInstructionKind::ShiftRightU64Immediate {
                            shift: folded.shift,
                        },
                        constraints.extend_integer_word,
                    )
                } else {
                    (
                        SelectedInstructionKind::ShiftLeftI64Immediate {
                            shift: folded.shift,
                        },
                        constraints.extend_integer_word,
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
                                accepted_fact: builder.payloads.exact_facts.push(*accepted_fact),
                            },
                            constraints.divide_u64,
                        )
                    } else {
                        (
                            SelectedInstructionKind::ExactDivideI64 {
                                obligation: *obligation,
                                accepted_fact: builder.payloads.exact_facts.push(*accepted_fact),
                            },
                            constraints.divide_i64,
                        )
                    }
                }
                legalized_operations::LegalizedExactIntegerOperator::Remainder => {
                    if unsigned_divide {
                        (
                            SelectedInstructionKind::ExactRemainderU64 {
                                obligation: *obligation,
                                accepted_fact: builder.payloads.exact_facts.push(*accepted_fact),
                            },
                            constraints.remainder_u64,
                        )
                    } else {
                        (
                            SelectedInstructionKind::ExactRemainderI64 {
                                obligation: *obligation,
                                accepted_fact: builder.payloads.exact_facts.push(*accepted_fact),
                            },
                            constraints.remainder_i64,
                        )
                    }
                }
                legalized_operations::LegalizedExactIntegerOperator::Add => (
                    SelectedInstructionKind::ExactAddI64 {
                        obligation: *obligation,
                        accepted_fact: builder.payloads.exact_facts.push(*accepted_fact),
                    },
                    constraints.add_i64,
                ),
                legalized_operations::LegalizedExactIntegerOperator::Subtract => (
                    SelectedInstructionKind::ExactSubtractI64 {
                        obligation: *obligation,
                        accepted_fact: builder.payloads.exact_facts.push(*accepted_fact),
                    },
                    constraints.subtract_i64,
                ),
                legalized_operations::LegalizedExactIntegerOperator::Multiply => (
                    SelectedInstructionKind::ExactMultiplyI64 {
                        obligation: *obligation,
                        accepted_fact: builder.payloads.exact_facts.push(*accepted_fact),
                    },
                    constraints.multiply_i64,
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

fn emit_folded_power_of_two_remainder(
    function: usize,
    builder: &mut Builder<'_>,
    operation: &EmissionRow<'_>,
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
            builder.constraints.extend_integer_word,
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
        builder.constraints.subtract_i64,
        &[dividend_register, mask_register, output],
        provenance,
    )?;
    Ok(output)
}

fn power_of_two_remainder(
    builder: &mut Builder<'_>,
    operation: &EmissionRow<'_>,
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
            builder.constraints.extend_integer_word,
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
        builder.constraints.subtract_i64,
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
    operation: &EmissionRow<'_>,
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
            work: operation.work.to_vec(),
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
            Self::None => None,
            Self::Signed => Some(instruction_scratch(builder, 3, IntegerSign::Signed)?),
            Self::ZeroHighHalf => {
                let high = instruction_scratch(builder, 0, IntegerSign::Unsigned)?;
                builder.emit_materialize_i64(
                    IntegerValue::Unsigned(0),
                    high,
                    Default::default(),
                )?;
                Some(high)
            }
        };
        if let Some(register) = register {
            operands.push(register);
        }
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
    accepted_fact: selected_instructions::ExactFactHandle,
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
        accepted_fact: selected_instructions::ExactFactHandle,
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
        TrappingOperation::Add
        | TrappingOperation::Subtract
        | TrappingOperation::Multiply
        | TrappingOperation::Divide
        | TrappingOperation::Remainder
        | TrappingOperation::Convert { .. } => right_type == scalar_type,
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
