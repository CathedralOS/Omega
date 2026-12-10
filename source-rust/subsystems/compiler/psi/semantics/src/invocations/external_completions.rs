//! Checks that a machine implementing a process-exiting requirement passes the
//! caller's arguments through unchanged.
//!
//! Because a process-exiting requirement never returns, it has no `ensures`
//! clause to detect a provider substituting another exit status
//! (`wiki/spec/terminal-psi/calls_and_outcomes.md`, `wiki/spec/language/process_exit.md`).
//! This check inspects the body directly: every external completion must use
//! the requirement's kind and forward the machine's parameters in order by
//! value identity, requiring no proof search.
//!
//! Provider candidate rows identify which machines implement which requirements.

use semantic_vocabulary::{
    BlockId, BoundaryCompletion, EdgeId, ExternalCompletionKind, MachineId, ValueId,
};
use terminal_psi::{TerminalMachine, TerminalModule, Terminator};

/// How an implementing body violates its requirement's external completion.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExternalRealizationFault {
    /// Passes values other than the machine's own parameters.
    ChangedArguments { edge: EdgeId },
    /// Uses a different completion kind than the requirement declares.
    OtherKind { edge: EdgeId },
    /// Returns normally even though the requirement never returns.
    Returns { block: BlockId },
    /// Exits via a terminator this check does not follow.
    Unfollowed { block: BlockId },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ExternalRealizationError {
    pub machine: MachineId,
    pub fault: ExternalRealizationFault,
}

/// Returns the external completion kind of the requirement `machine`
/// implements via a provider candidate row, if any.
pub(crate) fn realized_external_completion(
    module: &TerminalModule,
    machine: &TerminalMachine,
) -> Option<ExternalCompletionKind> {
    module
        .interfaces
        .provider_candidates
        .iter()
        .filter(|candidate| candidate.candidate == machine.id)
        .find_map(
            |candidate| match module.boundary_machine(candidate.boundary)?.completion {
                BoundaryCompletion::External(kind) => Some(kind),
                BoundaryCompletion::NormalReturn => None,
            },
        )
}

/// Checks one machine; passes if it implements no external-completion requirement.
pub fn validate_machine(
    module: &TerminalModule,
    machine: &TerminalMachine,
) -> Result<(), ExternalRealizationError> {
    let Some(kind) = realized_external_completion(module, machine) else {
        return Ok(());
    };
    let fault = |fault| ExternalRealizationError {
        machine: machine.id,
        fault,
    };
    // Only scalar arguments have value IDs to compare; reject structural parameters.
    if !machine.contract.structural_parameters.is_empty() {
        return Err(fault(ExternalRealizationFault::Unfollowed {
            block: machine.entry,
        }));
    }
    let passed_on = |arguments: &[ValueId]| {
        arguments.len() == machine.contract.parameters.len()
            && arguments
                .iter()
                .zip(&machine.contract.parameters)
                .all(|(argument, formal)| {
                    received_value(machine, *argument, machine.blocks.len()) == Some(formal.id)
                })
    };
    for block in &machine.blocks {
        match &block.terminator {
            Terminator::ExternalCompletion {
                edge,
                kind: completed,
                arguments,
                structural_arguments,
                ..
            } => {
                if *completed != kind {
                    return Err(fault(ExternalRealizationFault::OtherKind { edge: *edge }));
                }
                if !structural_arguments.is_empty() || !passed_on(arguments) {
                    return Err(fault(ExternalRealizationFault::ChangedArguments {
                        edge: *edge,
                    }));
                }
            }
            // Internal control flow and crashes (checked separately by crash refinement).
            Terminator::Jump { .. }
            | Terminator::Conditional { .. }
            | Terminator::StructuralCase { .. }
            | Terminator::EliminateEmpty { .. }
            | Terminator::Crash { .. } => {}
            Terminator::Return { .. }
            | Terminator::ReturnUnit { .. }
            | Terminator::ReturnStructural { .. } => {
                return Err(fault(ExternalRealizationFault::Returns { block: block.id }));
            }
            Terminator::InvokeNoNormal { .. } | Terminator::PrivilegeExit { .. } => {
                return Err(fault(ExternalRealizationFault::Unfollowed {
                    block: block.id,
                }));
            }
        }
    }
    Ok(())
}

/// Traces `value` back to a machine parameter if every incoming block edge
/// forwards it unchanged; returns `None` for computed values or cycles.
fn received_value(machine: &TerminalMachine, value: ValueId, budget: usize) -> Option<ValueId> {
    if machine
        .contract
        .parameters
        .iter()
        .any(|formal| formal.id == value)
    {
        return Some(value);
    }
    let (block, position) = machine.blocks.iter().find_map(|block| {
        block
            .parameters
            .iter()
            .position(|parameter| parameter.id == value)
            .map(|position| (block, position))
    })?;
    // Cap traversal at the block count to break cycles.
    let budget = budget.checked_sub(1)?;
    let mut origin = None;
    let mut check_arrival = |arguments: &[ValueId]| -> bool {
        let Some(&incoming) = arguments.get(position) else {
            return false;
        };
        let Some(arrived) = received_value(machine, incoming, budget) else {
            return false;
        };
        if origin.is_some_and(|known| known != arrived) {
            return false;
        }
        origin = Some(arrived);
        true
    };
    for source in &machine.blocks {
        match &source.terminator {
            Terminator::Jump {
                target, arguments, ..
            } if *target == block.id => {
                if !check_arrival(arguments) {
                    return None;
                }
            }
            Terminator::Conditional {
                when_true,
                when_false,
                ..
            } => {
                if when_true.target == block.id && !check_arrival(&when_true.arguments) {
                    return None;
                }
                if when_false.target == block.id && !check_arrival(&when_false.arguments) {
                    return None;
                }
            }
            // Case edges bind payload fields, not forwarded parameters.
            Terminator::StructuralCase { cases, .. }
                if cases.iter().any(|case| case.target == block.id) =>
            {
                return None;
            }
            _ => {}
        }
    }
    origin
}

/// Checks every machine in a module during artifact validation.
pub fn validate(module: &TerminalModule) -> Result<(), ExternalRealizationError> {
    if module.interfaces.provider_candidates.is_empty() {
        return Ok(());
    }
    let mut external_candidates = arena::IdSet::<MachineId>::new();
    let mut any_external = false;
    for candidate in &module.interfaces.provider_candidates {
        if let Some(boundary) = module.boundary_machine(candidate.boundary)
            && matches!(boundary.completion, BoundaryCompletion::External(_))
        {
            external_candidates.insert(candidate.candidate);
            any_external = true;
        }
    }
    if !any_external {
        return Ok(());
    }
    for machine in &module.machines {
        if external_candidates.contains(machine.id) {
            validate_machine(module, machine)?;
        }
    }
    Ok(())
}
