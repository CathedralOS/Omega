//! Optional explanation for a nested scan that the work algebra cannot close.
//! Nothing here constructs a Bound or contributes to a budget comparison.
use super::{Analysis, Failure, Frame};
use semantic_vocabulary::{IntegerValue, ValueId};
use terminal_psi::{Block, OperationKind, Terminator};

fn constant(block: &Block, id: ValueId) -> Option<u64> {
    block
        .operations
        .iter()
        .find_map(|operation| match operation.kind {
            OperationKind::IntegerConstant {
                value: IntegerValue::Unsigned(amount),
            } if operation.result.as_scalar()?.id == id => u64::try_from(amount).ok(),
            _ => None,
        })
}

impl Analysis<'_> {
    pub(super) fn estimate_nested(&mut self, frame: &Frame<'_>) -> Result<(), Failure> {
        // Look for a transfer (index, index + 1) to a candidate loop.
        // A common literal guard on both indices gives a useful scale even
        // when there are other tests and exits in the same component.
        for id in &frame.cycle {
            let Some(block) = frame.machine.block(id) else {
                continue;
            };
            let Terminator::Jump {
                arguments,
                target,
                edge,
                ..
            } = &block.terminator
            else {
                continue;
            };
            let Some(destination) = frame.machine.block(target) else {
                continue;
            };
            for operation in &block.operations {
                let OperationKind::ExactIntegerAdd { left, right, .. } = operation.kind else {
                    continue;
                };
                self.fuel.pay(block.operations.len() + arguments.len())?;
                if constant(block, right) != Some(1) || !arguments.contains(&left) {
                    continue;
                }
                let Some(result) = operation.result.as_scalar() else {
                    continue;
                };
                let Some((_, inner)) = arguments
                    .iter()
                    .zip(&destination.parameters)
                    .find(|(argument, _)| **argument == result.id)
                else {
                    continue;
                };
                let mut limits = [None, None];
                for member in &frame.cycle {
                    let Some(guard) = frame.machine.block(member) else {
                        continue;
                    };
                    self.fuel.pay(1 + guard.operations.len())?;
                    let Terminator::Conditional { condition, .. } = guard.terminator else {
                        continue;
                    };
                    for comparison in &guard.operations {
                        let OperationKind::IntegerLessThan {
                            left: counter,
                            right: limit,
                        } = comparison.kind
                        else {
                            continue;
                        };
                        if comparison
                            .result
                            .as_scalar()
                            .is_none_or(|value| value.id != condition)
                        {
                            continue;
                        }
                        if let Some(position) =
                            [left, inner.id].iter().position(|value| *value == counter)
                        {
                            self.fuel.pay(guard.operations.len())?;
                            if let Some(amount) = constant(guard, limit) {
                                limits[position] = Some(amount);
                            }
                        }
                    }
                }
                if let [Some(first), Some(second)] = limits
                    && first == second
                {
                    let pairs = u128::from(first) * u128::from(first.saturating_sub(1)) / 2;
                    self.estimate = Some(format!(
                        "Estimate only · edge {} starts the next index at its predecessor + 1. If both scans advance by one to {first}, a full triangular pass visits {pairs} pairs. Other guards and exits may change this.",
                        edge.get()
                    ));
                    return Ok(());
                }
            }
        }
        Ok(())
    }
}
