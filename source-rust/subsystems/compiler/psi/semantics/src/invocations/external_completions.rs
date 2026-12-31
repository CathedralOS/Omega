// Verifies that machines implementing a non-returning external-completion requirement (such as `ProcessExit`) forward their scalar parameters unchanged to the matching `ExternalCompletion` terminator.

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

/// Returns the unique external completion kind of the requirements `machine`
/// implements via provider candidate rows, or fails closed if competing kinds
/// disagree.
pub(crate) fn realized_external_completion(
    module: &TerminalModule,
    machine: &TerminalMachine,
) -> Result<Option<ExternalCompletionKind>, ExternalRealizationError> {
    let mut selected = None;
    for candidate in module
        .interfaces
        .provider_candidates
        .iter()
        .filter(|candidate| candidate.candidate == machine.id)
    {
        let Some(boundary) = module.boundary_machine(candidate.boundary) else {
            continue;
        };
        let BoundaryCompletion::External(kind) = boundary.completion else {
            continue;
        };
        if let Some(existing) = selected
            && existing != kind
        {
            return Err(ExternalRealizationError {
                machine: machine.id,
                fault: ExternalRealizationFault::Unfollowed {
                    block: machine.entry,
                },
            });
        }
        selected = Some(kind);
    }
    Ok(selected)
}

/// Checks one machine; passes if it implements no external-completion requirement.
pub fn validate_machine(
    module: &TerminalModule,
    machine: &TerminalMachine,
) -> Result<(), ExternalRealizationError> {
    let Some(kind) = realized_external_completion(module, machine)? else {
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
/// forwards it unchanged; returns `None` for computed values, ambiguous
/// parameter IDs, entry block parameters, or cycles.
fn received_value(machine: &TerminalMachine, value: ValueId, budget: usize) -> Option<ValueId> {
    let contract_matches = machine
        .contract
        .parameters
        .iter()
        .filter(|formal| formal.id == value)
        .count();
    if contract_matches > 1 {
        return None;
    }
    let mut block_matches = machine.blocks.iter().flat_map(|block| {
        block
            .parameters
            .iter()
            .enumerate()
            .filter(move |(_, parameter)| parameter.id == value)
            .map(move |(position, _)| (block, position))
    });
    let first_block_match = block_matches.next();
    let duplicate_block_match = block_matches.next().is_some();
    if contract_matches == 1 {
        return first_block_match.is_none().then_some(value);
    }
    if duplicate_block_match {
        return None;
    }
    let (block, position) = first_block_match?;
    // Entry block parameters have an unforwarded initial arrival and cannot be
    // authenticated solely from back-edges.
    if block.id == machine.entry {
        return None;
    }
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
            Terminator::EliminateEmpty { .. }
            | Terminator::InvokeNoNormal { .. }
            | Terminator::ExternalCompletion { .. }
            | Terminator::Jump { .. }
            | Terminator::StructuralCase { .. }
            | Terminator::Return { .. }
            | Terminator::ReturnUnit { .. }
            | Terminator::ReturnStructural { .. }
            | Terminator::Crash { .. }
            | Terminator::PrivilegeExit { .. } => {}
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

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{BoundaryMachineId, ScalarQualificationSetId, ScalarType};
    use terminal_psi::{Block, ValueDeclaration};

    fn scalar_decl(id: u64) -> ValueDeclaration {
        ValueDeclaration {
            id: ValueId::new(id).unwrap(),
            scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            qualifications: ScalarQualificationSetId::ZERO,
            secrecy: Default::default(),
        }
    }

    #[test]
    fn received_value_rejects_entry_block_params_and_duplicate_parameter_ids() {
        let formal = ValueId::new(1).unwrap();
        let forwarded = ValueId::new(2).unwrap();
        let entry_id = BlockId::new(1).unwrap();
        let target_id = BlockId::new(2).unwrap();
        let edge_1 = EdgeId::new(1).unwrap();
        let edge_2 = EdgeId::new(2).unwrap();

        // Valid forwarding from entry to target block succeeds.
        let mut machine = crate::module_analyses::tests::machine(1, Vec::new());
        machine.contract.parameters = vec![scalar_decl(1)];
        machine.blocks = vec![
            Block::plain(
                entry_id,
                Vec::new(),
                Terminator::Jump {
                    edge: edge_1,
                    target: target_id,
                    arguments: vec![formal].into(),
                    erased_arguments: Vec::new().into(),
                    erased_proof_arguments: Vec::new().into(),
                    structural_arguments: Vec::new().into(),
                    cleanup_actions: Vec::new().into(),
                },
            ),
            Block::plain(
                target_id,
                vec![scalar_decl(2)],
                Terminator::ExternalCompletion {
                    edge: edge_2,
                    boundary: BoundaryMachineId::new(1).unwrap(),
                    kind: ExternalCompletionKind::ProcessExit,
                    arguments: vec![forwarded].into(),
                    structural_arguments: Vec::new().into(),
                    requirement_obligations: Vec::new().into(),
                    frontier_lower_bound: Vec::new().into(),
                },
            ),
        ]
        .into();
        assert_eq!(received_value(&machine, forwarded, 2), Some(formal));

        // Duplicate block parameter ValueId across blocks fails closed.
        let mut dup_block = machine.clone();
        dup_block.blocks.push(Block::plain(
            BlockId::new(3).unwrap(),
            vec![scalar_decl(2)],
            Terminator::ReturnUnit {
                edge: EdgeId::new(3).unwrap(),
                cleanup_actions: Vec::new().into(),
            },
        ));
        assert_eq!(received_value(&dup_block, forwarded, 3), None);

        // Duplicate ValueId in machine.contract.parameters fails closed.
        let mut dup_formal = machine.clone();
        dup_formal.contract.parameters.push(scalar_decl(1));
        assert_eq!(received_value(&dup_formal, formal, 2), None);

        // Entry block parameter backed only by a self back-edge fails closed.
        let mut entry_param_machine = machine;
        entry_param_machine.blocks = vec![Block::plain(
            entry_id,
            vec![scalar_decl(2)],
            Terminator::Jump {
                edge: edge_1,
                target: entry_id,
                arguments: vec![formal].into(),
                erased_arguments: Vec::new().into(),
                erased_proof_arguments: Vec::new().into(),
                structural_arguments: Vec::new().into(),
                cleanup_actions: Vec::new().into(),
            },
        )]
        .into();
        assert_eq!(received_value(&entry_param_machine, forwarded, 2), None);
    }
}
