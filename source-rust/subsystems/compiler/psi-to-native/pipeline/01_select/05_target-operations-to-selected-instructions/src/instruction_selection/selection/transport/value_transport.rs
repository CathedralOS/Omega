use std::collections::{BTreeMap, BTreeSet};

use legalized_operations::{LegalizedScalarReturnValue, LegalizedScalarTerminator as Terminator};
use semantic_vocabulary::ValueId;

pub(crate) fn required_values(
    function: &legalized_operations::LegalizedScalarFunction,
) -> BTreeSet<ValueId> {
    let mut pending = Vec::new();
    let mut incoming = BTreeMap::<ValueId, Vec<ValueId>>::new();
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
                incoming
                    .entry(binding.parameter)
                    .or_default()
                    .push(binding.argument);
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
            Terminator::PrivilegeExit { operands, .. } => {
                pending.extend(operands.iter().copied());
            }
        }
    }
    let mut required = BTreeSet::new();
    while let Some(value) = pending.pop() {
        if required.insert(value)
            && let Some(arguments) = incoming.get(&value)
        {
            pending.extend(arguments);
        }
    }
    required
}
