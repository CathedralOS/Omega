use crate::{FunctionFragmentObjectArtifactError as Error, ObjectArtifact};
use installation_conditions::InstalledBodyFaultPremises;
use selected_instructions::MachineEncodedTrapBehavior as Trap;

pub(super) fn derive(body: &ObjectArtifact) -> Result<Option<InstalledBodyFaultPremises>, Error> {
    let execution = body.installed_entry_execution().ok_or(Error::Mismatch(
        "installed body stack demand has no exact execution domain",
    ))?;
    if execution.scope().fatal_entries().is_empty() {
        return Ok(None);
    }
    if execution.scope().interrupt_delivery_assumption().is_none() {
        return Err(Error::Mismatch(
            "installed fatal closure lacks its delivery condition",
        ));
    }
    if !body.foreign_calls.is_empty() || !body.private_functions.is_empty() {
        return Err(Error::Mismatch(
            "installed quiet closure has an unresolved foreign or private execution dependency",
        ));
    }
    let current = body.emission_input.readback();
    let origins = body
        .emission_input
        .emission_facts()
        .physical
        .faults
        .as_ref()
        .map_err(|detail| Error::PhysicalSourceObservation(detail.clone()))?;
    if origins.psi != body.psi()
        || origins.entry != body.compiled_root_entry()
        || origins.target != body.target()
    {
        return Err(Error::Mismatch(
            "installed fault analysis changed its body or target",
        ));
    }
    let mut machines: Vec<_> = origins
        .functions
        .iter()
        .map(|function| function.machine)
        .collect();
    if !machines.is_sorted() {
        machines.sort_unstable();
    }
    if machines.windows(2).any(|pair| pair[0] == pair[1]) {
        return Err(Error::Mismatch(
            "installed fault analysis changed its exact function roster",
        ));
    }
    installation_admission::ram::validate(
        &body.emission_facts().program,
        body.call_origins(),
        body.emission_input
            .installation_authority()
            .installed_interrupts(),
        execution,
        &machines,
    )?;
    crate::observe_native_body_cpu_state(
        body,
        execution.entry().entry().inbound().state.preemption,
    )?
    .require_without_floating_state()?;
    let mut placed_order: Vec<(semantic_vocabulary::MachineId, usize)> = body
        .functions()
        .iter()
        .enumerate()
        .map(|(placed_index, placed)| (placed.machine, placed_index))
        .collect();
    if !placed_order.is_sorted() {
        placed_order.sort_unstable();
    }
    let mut layout_order: Vec<(semantic_vocabulary::MachineId, usize)> = current
        .layout
        .functions
        .iter()
        .enumerate()
        .map(|(layout_index, laid_out)| (laid_out.machine, layout_index))
        .collect();
    if !layout_order.is_sorted() {
        layout_order.sort_unstable();
    }
    let mut encoded = current.instruction_effects.iter();
    let mut layout_rows = Vec::new();
    for function in &origins.functions {
        let placed_pos = placed_order.partition_point(|&(machine, _)| machine < function.machine);
        let placed = match placed_order.get(placed_pos) {
            Some(&(machine, placed_index)) if machine == function.machine => {
                if placed_order
                    .get(placed_pos + 1)
                    .is_some_and(|&(next_machine, _)| next_machine == function.machine)
                {
                    return Err(Error::Mismatch(
                        "installed function has multiple object placements",
                    ));
                }
                &body.functions()[placed_index]
            }
            _ => {
                return Err(Error::Mismatch(
                    "installed fault analysis has no exact placed function",
                ));
            }
        };
        let function_bytes = placed
            .text_offset
            .checked_add(placed.byte_count)
            .and_then(|end| body.text_bytes().get(placed.text_offset..end))
            .ok_or(Error::Mismatch(
                "installed function bytes exceed the object text",
            ))?;
        let relative_branches = body
            .emission_input
            .publication()
            .body()
            .check_installed_branches(function.machine, function_bytes)
            .map_err(|source| Error::InstalledRelativeBranches {
                machine: function.machine,
                source,
            })?;
        let layout_pos = layout_order.partition_point(|&(machine, _)| machine < function.machine);
        let layout_function = match layout_order.get(layout_pos) {
            Some(&(machine, layout_index)) if machine == function.machine => {
                if layout_order
                    .get(layout_pos + 1)
                    .is_some_and(|&(next_machine, _)| next_machine == function.machine)
                {
                    return Err(Error::Mismatch(
                        "installed function has multiple layout placements",
                    ));
                }
                &current.layout.functions[layout_index]
            }
            _ => {
                return Err(Error::Mismatch(
                    "installed fault analysis has no exact laid-out function",
                ));
            }
        };
        layout_rows.clear();
        layout_rows.extend(
            layout_function
                .blocks
                .iter()
                .flat_map(|block| &block.instructions),
        );
        if !layout_rows.is_sorted_by_key(|row| row.instruction) {
            layout_rows.sort_unstable_by_key(|row| row.instruction);
        }
        if layout_rows
            .windows(2)
            .any(|pair| pair[0].instruction == pair[1].instruction)
        {
            return Err(Error::Mismatch(
                "installed layout repeats a physical instruction identity",
            ));
        }
        if layout_rows.len() != function.instructions.len() {
            return Err(Error::Mismatch(
                "installed physical closure differs from laid-out instruction count",
            ));
        }
        for instruction in &function.instructions {
            let machine = function.machine;
            let row = encoded
                .next()
                .filter(|row| row.machine == machine && row.instruction == instruction.instruction)
                .ok_or(Error::Mismatch(
                    "installed encoding differs from physical instruction order",
                ))?;
            let layout_row = layout_rows
                .binary_search_by_key(&instruction.instruction, |row| row.instruction)
                .ok()
                .map(|index| layout_rows[index])
                .ok_or(Error::Mismatch(
                    "installed layout lacks a physical instruction",
                ))?;
            let effects = resolve_instruction_effects(row.effects(), layout_row.branch.as_deref())?;
            let fail = |reason: &str| Error::InstalledFaultSurface {
                machine,
                instruction: instruction.instruction,
                detail: format!(
                    "{reason}; selected={}, encoded={effects:?}",
                    instruction.description
                ),
            };
            if let machine_code::fault_origins::FaultOperation::Call(target) = instruction.operation
            {
                let Some(target) = target.machine() else {
                    return Err(fail("dynamic call has no closed fault analysis"));
                };
                if machines.binary_search(&target).is_err() {
                    return Err(fail("callee is outside the exact retained body closure"));
                }
            }
            match effects.trap {
                Trap::NeverV1 => {}
                Trap::MayArchitecturalFaultV1 => {
                    use machine_code::fault_origins::FaultOperation;
                    let memory = instruction.operation == FaultOperation::MemoryOrStack;
                    let privileged = instruction.operation == FaultOperation::Privileged;
                    let relative = relative_branches.contains(instruction.instruction);
                    if !memory
                        && !privileged
                        && !relative
                        && !matches!(instruction.operation, FaultOperation::Call(_))
                    {
                        return Err(fail(
                            "architectural fault source is not discharged by checked RAM/stack or CPL0",
                        ));
                    }
                }
                _ => {
                    return Err(fail(
                        "instruction retains an architectural trap or hosted failure route",
                    ));
                }
            }
        }
    }
    if encoded.next().is_some() {
        return Err(Error::Mismatch(
            "installed physical closure omits a selected instruction",
        ));
    }
    Ok(Some(InstalledBodyFaultPremises {
        physical_program_identity: origins.physical_identity,
    }))
}

fn resolve_instruction_effects<'a>(
    encoded: Option<&'a selected_instructions::MachineEncodedEffects>,
    branch: Option<&'a machine_code::ResolvedBranchEvidence>,
) -> Result<&'a selected_instructions::MachineEncodedEffects, Error> {
    match (encoded, branch) {
        (Some(effects), None) => Ok(effects),
        (None, Some(machine_code::ResolvedBranchEvidence::Conditional(branch))) => {
            Ok(&branch.decoded_effects)
        }
        (None, Some(machine_code::ResolvedBranchEvidence::Jump(branch))) => {
            Ok(&branch.decoded_effects)
        }
        (Some(_), Some(_)) => Err(Error::Mismatch(
            "installed instruction has competing encoded and branch effects",
        )),
        (None, None) => Err(Error::Mismatch(
            "installed instruction lacks encoded effects",
        )),
    }
}

#[cfg(test)]
mod tests {
    use super::resolve_instruction_effects;
    use crate::FunctionFragmentObjectArtifactError as Error;
    use machine_code::{
        ResolvedBranchEvidence, ResolvedConditionalBranchEvidence,
        ResolvedConditionalBranchPredicate, ResolvedJumpEvidence,
    };
    use selected_instructions::{
        MachineEncodedControlEffect, MachineEncodedEffects, MachineEncodedMemoryEffect,
        MachineEncodedStackEffect, MachineEncodedTrapBehavior, SelectedBlockId,
    };

    fn effects(control: MachineEncodedControlEffect) -> MachineEncodedEffects {
        MachineEncodedEffects {
            external_operand_reads: Vec::new(),
            external_operand_writes: Vec::new(),
            implicit_unit_uses: Vec::new(),
            implicit_unit_defs: Vec::new(),
            implicit_unit_clobbers: Vec::new(),
            memory: MachineEncodedMemoryEffect::NoneV1,
            control,
            stack: MachineEncodedStackEffect::UnchangedV1,
            trap: MachineEncodedTrapBehavior::NeverV1,
        }
    }

    #[test]
    fn resolves_encoded_and_deferred_branch_effects_and_refuses_missing_or_competing() {
        let block = SelectedBlockId(1);
        let ordinary = effects(MachineEncodedControlEffect::FallThroughV1);
        let conditional_effects = effects(MachineEncodedControlEffect::ConditionalRelativeBranchV1);
        let jump_effects = effects(MachineEncodedControlEffect::UnconditionalRelativeBranchV1);
        let conditional = ResolvedBranchEvidence::Conditional(ResolvedConditionalBranchEvidence {
            predicate: ResolvedConditionalBranchPredicate::NonZeroV1,
            source_block: block,
            when_taken_edge: None,
            when_taken_block: block,
            when_taken_offset: 0,
            when_fallthrough_edge: None,
            when_fallthrough_block: block,
            when_fallthrough_offset: 0,
            byte_displacement: 0,
            decoded_register_reads: Vec::new(),
            decoded_effects: conditional_effects.clone(),
        });
        let jump = ResolvedBranchEvidence::Jump(ResolvedJumpEvidence {
            source_block: block,
            target_edge: None,
            target_block: block,
            target_offset: 0,
            byte_displacement: 0,
            decoded_effects: jump_effects.clone(),
        });

        assert_eq!(
            resolve_instruction_effects(Some(&ordinary), None).expect("ordinary effects"),
            &ordinary
        );
        assert_eq!(
            resolve_instruction_effects(None, Some(&conditional)).expect("conditional effects"),
            &conditional_effects
        );
        assert_eq!(
            resolve_instruction_effects(None, Some(&jump)).expect("jump effects"),
            &jump_effects
        );
        assert!(matches!(
            resolve_instruction_effects(None, None),
            Err(Error::Mismatch(
                "installed instruction lacks encoded effects"
            ))
        ));
        assert!(matches!(
            resolve_instruction_effects(Some(&ordinary), Some(&jump)),
            Err(Error::Mismatch(
                "installed instruction has competing encoded and branch effects"
            ))
        ));
    }
}
