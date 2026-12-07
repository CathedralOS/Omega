//! Enforces persistent x86-64 `GS.base` machine-state regime tracking across
//! `swapgs` transitions so ordinary checked code never executes with user
//! `GS.base` active
//! (`wiki/spec/language/assembly.md#privilege-and-trap-frame-instructions`).

use crate::refusal;
use semantic_vocabulary::{BlockId, OperationId};
use terminal_check_tables::program::Elaboration;
use terminal_check_tables::{Checked, Construct, RefusalReason};
use terminal_psi::{Operation, OperationKind, RegisterAccessEvent, TerminalMachine, Terminator};

/// Persistent `GS.base` regime tracked forward over a machine's CFG.
///
/// Ordinary Omega machines enter with kernel `GS.base` active. Each `swapgs`
/// exchanges active `GS.base` with `IA32_KERNEL_GS_BASE`, toggling between
/// `Kernel` and `User`. Joining two paths with different active regimes yields
/// `Conflict`, which neither ordinary execution nor another `swapgs` can
/// disambiguate.
#[derive(Clone, Copy, PartialEq, Eq)]
enum GsRegime {
    Kernel,
    User(OperationId),
    Conflict(OperationId),
}

impl GsRegime {
    fn toggle(self, op: OperationId) -> Self {
        match self {
            Self::Kernel => Self::User(op),
            Self::User(_) => Self::Kernel,
            Self::Conflict(first) => Self::Conflict(first),
        }
    }

    fn join(&mut self, incoming: Self) -> bool {
        if *self == incoming {
            return false;
        }
        let next = match (*self, incoming) {
            (Self::Conflict(op), _) | (_, Self::Conflict(op)) => Self::Conflict(op),
            (Self::User(op), Self::Kernel) | (Self::Kernel, Self::User(op)) => Self::Conflict(op),
            (Self::User(op), Self::User(_)) => Self::User(op),
            (Self::Kernel, Self::Kernel) => Self::Kernel,
        };
        if next != *self {
            *self = next;
            true
        } else {
            false
        }
    }
}

fn operation_calls_ordinary_code(operation: &Operation) -> bool {
    matches!(
        operation.kind,
        OperationKind::CallMachine { .. }
            | OperationKind::Call { .. }
            | OperationKind::CallUnit { .. }
            | OperationKind::CallStructuralScalar { .. }
            | OperationKind::CallStructural { .. }
            | OperationKind::CallStructuralWithScalarArguments { .. }
            | OperationKind::BoundaryCall { .. }
    )
}

fn validate_machine(machine: &TerminalMachine) -> Checked<()> {
    let has_swapgs = machine.operations().any(|op| {
        matches!(
            op.kind,
            OperationKind::RegisterAccess {
                event: RegisterAccessEvent::SwapGsBase,
                ..
            }
        )
    });
    if !has_swapgs {
        return Ok(());
    }

    let block_index = |id: BlockId| machine.blocks.iter().position(|b| b.id == id);
    let Some(entry_idx) = block_index(machine.entry) else {
        return Ok(());
    };

    let mut entry_states: Vec<Option<GsRegime>> = vec![None; machine.blocks.len()];
    entry_states[entry_idx] = Some(GsRegime::Kernel);
    let mut worklist = vec![entry_idx];

    while let Some(idx) = worklist.pop() {
        let Some(mut regime) = entry_states[idx] else {
            continue;
        };
        let block = &machine.blocks[idx];
        let mut halted = false;
        for operation in &block.operations {
            match &operation.kind {
                OperationKind::RegisterAccess {
                    event: RegisterAccessEvent::SwapGsBase,
                    ..
                } => {
                    regime = regime.toggle(operation.id);
                }
                OperationKind::RegisterAccess {
                    event: RegisterAccessEvent::ProcessorHalt,
                    ..
                } => {
                    halted = true;
                    break;
                }
                _ => {
                    if operation_calls_ordinary_code(operation) {
                        match regime {
                            GsRegime::Kernel => {}
                            GsRegime::User(_) => {
                                return Err(refusal(
                                    RefusalReason::Violation,
                                    machine.id,
                                    Construct::Operation(operation.id),
                                    "swapgs left user GS.base active before calling ordinary checked code",
                                ));
                            }
                            GsRegime::Conflict(_) => {
                                return Err(refusal(
                                    RefusalReason::Violation,
                                    machine.id,
                                    Construct::Operation(operation.id),
                                    "conflicting swapgs paths leave active GS.base indeterminate before calling ordinary checked code",
                                ));
                            }
                        }
                    }
                }
            }
        }
        if halted {
            continue;
        }
        match &block.terminator {
            Terminator::Return { edge, .. }
            | Terminator::ReturnUnit { edge, .. }
            | Terminator::ReturnStructural { edge, .. }
            | Terminator::InvokeNoNormal { edge, .. }
            | Terminator::ExternalCompletion { edge, .. } => match regime {
                GsRegime::Kernel => {}
                GsRegime::User(_) => {
                    return Err(refusal(
                        RefusalReason::Violation,
                        machine.id,
                        Construct::Edge(*edge),
                        "swapgs left user GS.base active without restoring kernel GS.base before ordinary checked code resumes",
                    ));
                }
                GsRegime::Conflict(_) => {
                    return Err(refusal(
                        RefusalReason::Violation,
                        machine.id,
                        Construct::Edge(*edge),
                        "conflicting swapgs paths leave active GS.base indeterminate at ordinary return",
                    ));
                }
            },
            Terminator::PrivilegeExit { edge, .. } => {
                if let GsRegime::Conflict(_) = regime {
                    return Err(refusal(
                        RefusalReason::Violation,
                        machine.id,
                        Construct::Edge(*edge),
                        "conflicting swapgs paths leave active GS.base indeterminate at privilege exit",
                    ));
                }
            }
            Terminator::Crash { .. } | Terminator::EliminateEmpty { .. } => {}
            Terminator::Jump { target, .. } => {
                propagate(
                    &mut entry_states,
                    &mut worklist,
                    block_index(*target),
                    regime,
                );
            }
            Terminator::Conditional {
                when_true,
                when_false,
                ..
            } => {
                propagate(
                    &mut entry_states,
                    &mut worklist,
                    block_index(when_true.target),
                    regime,
                );
                propagate(
                    &mut entry_states,
                    &mut worklist,
                    block_index(when_false.target),
                    regime,
                );
            }
            Terminator::StructuralCase { cases, .. } => {
                for case in cases {
                    propagate(
                        &mut entry_states,
                        &mut worklist,
                        block_index(case.target),
                        regime,
                    );
                }
            }
        }
    }
    Ok(())
}

fn propagate(
    entry_states: &mut [Option<GsRegime>],
    worklist: &mut Vec<usize>,
    target: Option<usize>,
    regime: GsRegime,
) {
    let Some(target) = target else {
        return;
    };
    match &mut entry_states[target] {
        None => {
            entry_states[target] = Some(regime);
            worklist.push(target);
        }
        Some(existing) => {
            if existing.join(regime) {
                worklist.push(target);
            }
        }
    }
}

pub(crate) fn validate(elaboration: &Elaboration) -> Checked<()> {
    for machine in &elaboration.module.machines {
        validate_machine(machine)?;
    }
    Ok(())
}
