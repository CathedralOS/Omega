// Computes backward scalar value demand over a legalized function so dead pure
// scalars, decided range comparisons, and identity bitwise ops can be skipped
// during instruction selection.

use crate::instruction_selection::selection::scalar_graph::arithmetic::scoped_ranges::ScopedValueRanges;
use legalized_operations::{
    LegalizedScalarInstruction, LegalizedScalarInstructionKind, LegalizedScalarReturnValue,
    LegalizedScalarTerminator as Terminator,
};
use semantic_vocabulary::{ClosedScalarType, ValueId};

const DENSE_VALUE_LIMIT: usize = 65_536;

#[derive(Default)]
pub(crate) struct RequiredValues {
    words: Vec<u64>,        // Dense bitset for ValueIds below `DENSE_VALUE_LIMIT`.
    overflow: Vec<ValueId>, // Sorted fallback list for ValueIds >= `DENSE_VALUE_LIMIT`.
    bitwise_sources: Vec<(ValueId, ValueId)>, // Sorted `(result, unchanged_source)` pairs where range analysis proved a bitwise op is an identity.
}

impl RequiredValues {
    #[inline]
    pub(crate) fn bitwise_source(&self, result: ValueId) -> Option<ValueId> {
        if self.bitwise_sources.is_empty() {
            return None;
        }
        let index = self
            .bitwise_sources
            .binary_search_by_key(&result, |&(value, _)| value)
            .ok()?;
        Some(self.bitwise_sources[index].1)
    }

    #[inline]
    pub(crate) fn contains(&self, value: &ValueId) -> bool {
        let index = value.get() as usize;
        if index < DENSE_VALUE_LIMIT {
            let word = index >> 6;
            self.words
                .get(word)
                .is_some_and(|bits| (bits & (1u64 << (index & 63))) != 0)
        } else {
            self.overflow.binary_search(value).is_ok()
        }
    }

    #[inline]
    fn insert(&mut self, value: ValueId) -> bool {
        let index = value.get() as usize;
        if index < DENSE_VALUE_LIMIT {
            let word = index >> 6;
            if word >= self.words.len() {
                self.words.resize(word + 1, 0);
            }
            let mask = 1u64 << (index & 63);
            let slot = &mut self.words[word];
            if (*slot & mask) != 0 {
                return false;
            }
            *slot |= mask;
            true
        } else {
            match self.overflow.binary_search(&value) {
                Ok(_) => false,
                Err(position) => {
                    self.overflow.insert(position, value);
                    true
                }
            }
        }
    }
}

/// Pure, non-trapping, zero-ownership scalar instructions that fit in a normal
/// scalar register. When their single result value is never demanded by a live
/// root, skipping them preserves observable execution while allowing upstream
/// comparisons to fuse into conditional branches.
pub(crate) fn is_elidable_pure_scalar(instruction: &LegalizedScalarInstruction) -> bool {
    if !instruction.ownership.is_empty() {
        return false;
    }
    let Some(result) = instruction.result else {
        return false;
    };
    if matches!(result.scalar_type, ClosedScalarType::Integer(integer) if integer.bits() > 64) {
        return false;
    }
    matches!(
        instruction.kind,
        LegalizedScalarInstructionKind::BooleanNot { .. }
            | LegalizedScalarInstructionKind::Compare { .. }
            | LegalizedScalarInstructionKind::Constant(_)
            | LegalizedScalarInstructionKind::BitwiseAnd { .. }
            | LegalizedScalarInstructionKind::BitwiseOr { .. }
            | LegalizedScalarInstructionKind::BitwiseXor { .. }
            | LegalizedScalarInstructionKind::BitwiseNot { .. }
            | LegalizedScalarInstructionKind::BitOp { .. }
            | LegalizedScalarInstructionKind::WrappingAdd { .. }
            | LegalizedScalarInstructionKind::WrappingSubtract { .. }
            | LegalizedScalarInstructionKind::WrappingMultiply { .. }
            | LegalizedScalarInstructionKind::WrappingShiftLeft { .. }
            | LegalizedScalarInstructionKind::WrappingShiftRight { .. }
            | LegalizedScalarInstructionKind::SaturatingBinary { .. }
            | LegalizedScalarInstructionKind::IntegerWiden { .. }
            | LegalizedScalarInstructionKind::ScalarRepresentationView { .. }
    )
}

#[inline]
pub(crate) fn is_dead_elidable_scalar_with(
    instruction: &LegalizedScalarInstruction,
    is_required: impl Fn(ValueId) -> bool,
) -> bool {
    is_elidable_pure_scalar(instruction)
        && instruction
            .result
            .is_some_and(|result| !is_required(result.value))
}

#[inline]
pub(crate) fn is_dead_elidable_scalar(
    instruction: &LegalizedScalarInstruction,
    required: &RequiredValues,
) -> bool {
    is_dead_elidable_scalar_with(instruction, |value| required.contains(&value))
}

pub(crate) fn is_pooled_scalar_array(
    instruction: &LegalizedScalarInstruction,
    publication: Option<&target_vocabulary::NativeFunctionPublication>,
) -> bool {
    matches!(
        instruction.kind,
        LegalizedScalarInstructionKind::EstablishScalarArray { .. }
            | LegalizedScalarInstructionKind::EstablishRecord { .. }
            | LegalizedScalarInstructionKind::EstablishStructuralArray { .. }
    ) && publication.is_some_and(|pub_fn| pub_fn.byte_literal(instruction.operation).is_some())
}

#[cfg(test)]
pub(crate) fn required_values(
    function: &legalized_operations::LegalizedScalarFunction,
    pinned: &[ValueId],
) -> RequiredValues {
    required_values_with_publication(function, pinned, None)
}

#[cfg(test)]
pub(crate) fn required_values_with_publication(
    function: &legalized_operations::LegalizedScalarFunction,
    pinned: &[ValueId],
    publication: Option<&target_vocabulary::NativeFunctionPublication>,
) -> RequiredValues {
    required_values_with_publication_and_cleanup(function, pinned, publication, true)
}

pub(crate) fn required_values_with_publication_and_cleanup(
    function: &legalized_operations::LegalizedScalarFunction,
    pinned: &[ValueId],
    publication: Option<&target_vocabulary::NativeFunctionPublication>,
    allow_scalar_cleanup: bool,
) -> RequiredValues {
    required_values_with_ranges(
        function,
        pinned,
        publication,
        None,
        &ScopedValueRanges::default(),
        allow_scalar_cleanup,
    )
}

#[cfg(test)]
pub(crate) fn required_values_with_aliases(
    function: &legalized_operations::LegalizedScalarFunction,
    pinned: &[ValueId],
    publication: Option<&target_vocabulary::NativeFunctionPublication>,
    byte_slice_aliases: Option<
        &crate::instruction_selection::selection::construction::scalar_graph::structural::aggregates::scalar_array::ByteSliceArrayAliasPlan,
    >,
) -> RequiredValues {
    required_values_with_ranges(
        function,
        pinned,
        publication,
        byte_slice_aliases,
        &ScopedValueRanges::default(),
        true,
    )
}

pub(crate) fn required_values_with_ranges(
    function: &legalized_operations::LegalizedScalarFunction,
    pinned: &[ValueId],
    publication: Option<&target_vocabulary::NativeFunctionPublication>,
    byte_slice_aliases: Option<
        &crate::instruction_selection::selection::construction::scalar_graph::structural::aggregates::scalar_array::ByteSliceArrayAliasPlan,
    >,
    ranges: &ScopedValueRanges,
    allow_scalar_cleanup: bool,
) -> RequiredValues {
    let mut bitwise_sources = Vec::new();
    let mut pending = pinned.to_vec();
    let mut incoming: Vec<(ValueId, ValueId)> = Vec::new();
    for block in &function.blocks {
        // A cleanup edge can require a real comparison. Boolean comparisons
        // may also turn into branch polarity changes that still use an input.
        let can_fold = block.terminator.cleanup_calls().next().is_none();
        for instruction in &block.instructions {
            if is_pooled_scalar_array(instruction, publication)
                || byte_slice_aliases
                    .is_some_and(|plan| plan.is_aliased_array(instruction.operation))
            {
                continue;
            }
            let elidable_pure_scalar = allow_scalar_cleanup && is_elidable_pure_scalar(instruction);
            if (elidable_pure_scalar
                || byte_slice_aliases
                    .is_some_and(|plan| plan.is_elidable_read(instruction.operation)))
                && let Some(result) = instruction.result
            {
                // A constant result has no runtime dependencies. Keep walking
                // every other use, including pinned and effectful producers.
                if allow_scalar_cleanup
                    && can_fold
                    && matches!(
                        instruction.kind,
                        LegalizedScalarInstructionKind::Compare {
                            operand_type: ClosedScalarType::Integer(_),
                            right_operand_type: ClosedScalarType::Integer(_),
                            ..
                        }
                    )
                    && ranges.decided_comparison(instruction).is_some()
                {
                    continue;
                }
                if allow_scalar_cleanup
                    && let Some(source) = ranges.unchanged_bitwise_operand(instruction)
                {
                    bitwise_sources.push((result.value, source));
                    incoming.push((result.value, source));
                    continue;
                }
                instruction.visit_scalar_operands(|value| incoming.push((result.value, value)));
            } else {
                if !allow_scalar_cleanup
                    && is_elidable_pure_scalar(instruction)
                    && let Some(result) = instruction.result
                {
                    pending.push(result.value);
                }
                instruction.visit_scalar_operands(|value| pending.push(value));
            }
        }
        let mut bind = |successor: &legalized_operations::LegalizedScalarSuccessor,
                        pending: &mut Vec<ValueId>| {
            pending.extend(
                successor
                    .structural_bindings
                    .iter()
                    .flat_map(|binding| binding.indices.iter().map(|index| index.operand.value)),
            );
            for binding in &successor.bindings {
                incoming.push((binding.parameter, binding.argument));
            }
        };
        match &block.terminator {
            Terminator::InvokeNoNormal { call, .. } => {
                for argument in &call.arguments {
                    if let Some(value) = argument.scalar_source() {
                        pending.push(value);
                    }
                    if let legalized_operations::LegalizedScalarArgument::Structural {
                        indices,
                        ..
                    } = argument
                    {
                        pending.extend(indices.iter().map(|index| index.operand.value));
                    }
                }
            }
            Terminator::ExternalCompletion { arguments, .. } => {
                pending.extend(
                    arguments
                        .iter()
                        .map(|argument| argument.source.source_value()),
                );
            }
            Terminator::Return(returned) | Terminator::ReturnCleanup { returned, .. } => {
                if let LegalizedScalarReturnValue::Value { value, .. } = returned.value {
                    pending.push(value);
                }
            }
            Terminator::Jump { successor, .. } => bind(successor, &mut pending),
            Terminator::Conditional {
                condition,
                when_true,
                when_false,
                ..
            } => {
                pending.push(*condition);
                bind(when_true, &mut pending);
                bind(when_false, &mut pending);
            }
            Terminator::StructuralCase { cases, indices, .. } => {
                pending.extend(indices.iter().map(|index| index.operand.value));
                pending.extend(
                    cases
                        .iter()
                        .flat_map(|case| &case.structural_bindings)
                        .flat_map(|binding| {
                            binding.indices.iter().map(|index| index.operand.value)
                        }),
                );
            }
            Terminator::EliminateEmpty { path, .. } => {
                pending.extend(
                    path.iter()
                        .filter_map(|segment| segment.runtime_index().map(|(index, _)| index)),
                );
            }
            Terminator::Crash { .. } => {}
            Terminator::PrivilegeExit {
                operands,
                restored_registers,
                ..
            } => {
                pending.extend(operands.iter().copied());
                if let Some(regs) = restored_registers {
                    pending.extend(regs.indices.iter().map(|index| index.operand.value));
                }
            }
        }
    }
    if !bitwise_sources.is_sorted_by_key(|&(value, _)| value) {
        bitwise_sources.sort_unstable_by_key(|&(value, _)| value);
    }
    if pending.is_empty() {
        return RequiredValues {
            words: Vec::new(),
            overflow: Vec::new(),
            bitwise_sources,
        };
    }
    if !incoming.is_sorted_by_key(|(parameter, _)| *parameter) {
        incoming.sort_unstable_by_key(|(parameter, _)| *parameter);
    }
    let max_dense = pending
        .iter()
        .copied()
        .chain(
            incoming
                .iter()
                .flat_map(|&(parameter, argument)| [parameter, argument]),
        )
        .filter_map(|value| {
            let idx = value.get() as usize;
            (idx < DENSE_VALUE_LIMIT).then_some(idx)
        })
        .max();
    let mut required = RequiredValues {
        words: max_dense.map_or_else(Vec::new, |max| vec![0u64; (max >> 6) + 1]),
        overflow: Vec::new(),
        bitwise_sources,
    };
    if incoming.is_empty() {
        for value in pending {
            required.insert(value);
        }
        return required;
    }
    while let Some(value) = pending.pop() {
        if !required.insert(value) {
            continue;
        }
        let start = incoming.partition_point(|(parameter, _)| *parameter < value);
        for &(_, argument) in incoming[start..]
            .iter()
            .take_while(|(parameter, _)| *parameter == value)
        {
            pending.push(argument);
        }
    }
    required
}
