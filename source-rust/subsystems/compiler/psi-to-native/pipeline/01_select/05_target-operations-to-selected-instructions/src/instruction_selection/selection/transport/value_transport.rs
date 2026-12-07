use legalized_operations::{LegalizedScalarReturnValue, LegalizedScalarTerminator as Terminator};
use semantic_vocabulary::ValueId;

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

impl Extend<ValueId> for RequiredValues {
    fn extend<T: IntoIterator<Item = ValueId>>(&mut self, iter: T) {
        self.values.extend(iter);
        self.values.sort_unstable();
        self.values.dedup();
    }
}

pub(crate) fn required_values(
    function: &legalized_operations::LegalizedScalarFunction,
) -> RequiredValues {
    let mut pending = Vec::new();
    let mut incoming: Vec<(ValueId, ValueId)> = Vec::new();
    for block in &function.blocks {
        for instruction in &block.instructions {
            instruction.visit_scalar_operands(|value| pending.push(value));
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
