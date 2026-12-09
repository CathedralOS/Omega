use legalized_operations::{
    LegalizedScalarInstruction, LegalizedScalarInstructionKind, LegalizedScalarReturnValue,
    LegalizedScalarTerminator as Terminator,
};
use semantic_vocabulary::{ClosedScalarType, ValueId};

#[derive(Default)]
pub(crate) struct RequiredValues {
    values: Vec<ValueId>,
}

impl RequiredValues {
    #[inline]
    pub(crate) fn contains(&self, value: &ValueId) -> bool {
        self.values.binary_search(value).is_ok()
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

pub(crate) fn required_values_with_publication(
    function: &legalized_operations::LegalizedScalarFunction,
    pinned: &[ValueId],
    publication: Option<&target_vocabulary::NativeFunctionPublication>,
) -> RequiredValues {
    required_values_with_aliases(function, pinned, publication, None)
}

pub(crate) fn required_values_with_aliases(
    function: &legalized_operations::LegalizedScalarFunction,
    pinned: &[ValueId],
    publication: Option<&target_vocabulary::NativeFunctionPublication>,
    byte_slice_aliases: Option<
        &crate::instruction_selection::selection::construction::scalar_graph::structural::aggregates::scalar_array::ByteSliceArrayAliasPlan,
    >,
) -> RequiredValues {
    let mut pending = pinned.to_vec();
    let mut incoming: Vec<(ValueId, ValueId)> = Vec::new();
    for block in &function.blocks {
        for instruction in &block.instructions {
            if is_pooled_scalar_array(instruction, publication)
                || byte_slice_aliases
                    .is_some_and(|plan| plan.is_aliased_array(instruction.operation))
            {
                continue;
            }
            if (is_elidable_pure_scalar(instruction)
                || byte_slice_aliases
                    .is_some_and(|plan| plan.is_elidable_read(instruction.operation)))
                && let Some(result) = instruction.result
            {
                instruction.visit_scalar_operands(|value| incoming.push((result.value, value)));
            } else {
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
                pending.extend(
                    call.arguments
                        .iter()
                        .filter_map(|argument| argument.scalar_source()),
                );
                pending.extend(call.arguments.iter().flat_map(|argument| {
                    match argument {
                        legalized_operations::LegalizedScalarArgument::Structural {
                            indices,
                            ..
                        } => indices
                            .iter()
                            .map(|index| index.operand.value)
                            .collect::<Vec<_>>(),
                        _ => Vec::new(),
                    }
                }));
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
    incoming.sort_unstable_by_key(|(parameter, _)| *parameter);
    let mut values = Vec::new();
    while let Some(value) = pending.pop() {
        let Err(position) = values.binary_search(&value) else {
            continue;
        };
        values.insert(position, value);
        let start = incoming.partition_point(|(parameter, _)| *parameter < value);
        for &(_, argument) in incoming[start..]
            .iter()
            .take_while(|(parameter, _)| *parameter == value)
        {
            pending.push(argument);
        }
    }
    RequiredValues { values }
}
