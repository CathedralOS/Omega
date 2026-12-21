// Support module for `frame planning` that walks a framed body's closed call
// graph to measure its architectural register and machine-state footprint.
use crate::SelectedInstructionRoster;
use calling_conventions::{
    MachineState, MachineStateSet, Preemption, RegisterSet, StateEffectsEvidence,
};
use installation_admission::cpu::{
    BodyCpuEffects, Error, Footprint, callable_cpu_targets, check_mask_operation, is_call,
    record_register_family_state_effects,
};
use register_model::RegisterUnitKind;
use selected_instructions::MachineAlternativeFamily;
use semantic_vocabulary::MachineId;

// Architectural side effects of a direct `call`/`bl` instruction itself:
// x86-64 pushes the return address on `rsp` and updates `rip`; AArch64 writes
// `x30` (LR) and `pc`.
fn planned_call_effects(architecture: target::Architecture) -> StateEffectsEvidence {
    use calling_conventions::MachineRegister as R;
    use calling_conventions::MachineState as S;
    match architecture {
        target::Architecture::X86_64 => StateEffectsEvidence::new(
            RegisterSet::new([R::X86Rsp]),
            RegisterSet::new([R::X86Rsp]),
            MachineStateSet::new([S::StackPointer]),
            MachineStateSet::new([S::StackPointer, S::InstructionPointer]),
        ),
        target::Architecture::Aarch64 => StateEffectsEvidence::new(
            RegisterSet::default(),
            RegisterSet::new([R::Aarch64X(30)]),
            MachineStateSet::empty(),
            MachineStateSet::new([S::InstructionPointer]),
        ),
        target::Architecture::Alpha
        | target::Architecture::Riscv64
        | target::Architecture::Wasm32
        | target::Architecture::Wasm64 => StateEffectsEvidence::new(
            RegisterSet::default(),
            RegisterSet::default(),
            MachineStateSet::empty(),
            MachineStateSet::empty(),
        ),
    }
}

pub fn measure(
    source: &post_allocation_machine::PostAllocationMachineProgram,
    layout: &machine_code::TargetFrameLayoutPlan,
    protocols: &crate::frame_protocol::PlannedTargetFrameProtocols,
    entry: MachineId,
) -> installation_admission::cpu::EntryCpu {
    let mut masked_refusal = None;
    let effects = collect(source, layout, protocols, entry, &mut masked_refusal)
        .map_err(|error| error.to_string());
    installation_admission::cpu::EntryCpu {
        entry,
        effects,
        masked_refusal,
    }
}

fn collect(
    source: &post_allocation_machine::PostAllocationMachineProgram,
    layout: &machine_code::TargetFrameLayoutPlan,
    protocols: &crate::frame_protocol::PlannedTargetFrameProtocols,
    entry: MachineId,
    masked_refusal: &mut Option<&'static str>,
) -> Result<BodyCpuEffects, Error> {
    let target = source.machine.target;
    let callable_invocations = source
        .contracts
        .execution()
        .and_then(|facts| facts.callable_invocations_from(entry))
        .ok_or(Error::Mismatch(
            "entry has no exact prepared callable invocation summary",
        ))?;
    let model = source.physical().model();
    let call_effects = planned_call_effects(target.architecture);
    let mut footprint = Footprint::default();
    let mut generated_effects = StateEffectsEvidence::new(
        RegisterSet::default(),
        RegisterSet::default(),
        MachineStateSet::empty(),
        MachineStateSet::empty(),
    );
    // Post-allocation validation keeps the selected and allocated function
    // rosters in one order, and frame layout derives its rows in that order.
    // Binary-search the roster directly when already sorted, and only build
    // an index table when unsorted.
    let sorted_function_positions = if source
        .machine
        .functions
        .is_sorted_by_key(|function| function.machine)
    {
        None
    } else {
        let mut positions = source
            .machine
            .functions
            .iter()
            .enumerate()
            .map(|(function_index, function)| (function.machine, function_index))
            .collect::<Vec<_>>();
        positions.sort_unstable_by_key(|(machine, _)| *machine);
        Some(positions)
    };
    let frame_layouts = &layout.functions;
    let mut visited = arena::IdSet::<MachineId>::default();
    let mut pending = vec![entry];
    pending.extend(callable_invocations.roots.iter().copied());
    let mut frame_floating_control = false;
    let mut opaque_control = false;
    while let Some(machine) = pending.pop() {
        if !visited.insert(machine) {
            continue;
        }
        let function_index = match &sorted_function_positions {
            None => {
                let first = source
                    .machine
                    .functions
                    .partition_point(|candidate| candidate.machine < machine);
                source
                    .machine
                    .functions
                    .get(first)
                    .filter(|candidate| candidate.machine == machine)
                    .map(|_| first)
            }
            Some(positions) => {
                let first = positions.partition_point(|(candidate, _)| *candidate < machine);
                positions
                    .get(first)
                    .filter(|(candidate, _)| *candidate == machine)
                    .map(|(_, position)| *position)
            }
        };
        let function = function_index
            .and_then(|position| source.machine.functions.get(position))
            .ok_or(Error::Mismatch("interrupt callee lacks final native body"))?;
        let selected = function_index
            .and_then(|position| source.functions.get(position))
            .filter(|selected| selected.machine == machine)
            .ok_or(Error::Mismatch("interrupt callee lacks selected contract"))?;
        let frame_layout = function_index
            .and_then(|position| frame_layouts.get(position))
            .filter(|frame| frame.machine == machine)
            .ok_or(Error::Mismatch(
                "entry callee lacks its actual frame layout",
            ))?;
        let roster = SelectedInstructionRoster::new(selected.blocks.iter());
        for restore in &frame_layout.unwind.restores {
            let view = model
                .view(restore.view)
                .ok_or(Error::Mismatch("entry frame names unknown register view"))?;
            for unit in view.units.iter().chain(&view.write_units) {
                let unit = model
                    .unit(*unit)
                    .ok_or(Error::Mismatch("entry frame names unknown register unit"))?;
                frame_floating_control |= unit.kind == RegisterUnitKind::FloatingControl;
            }
        }
        generated_effects = generated_effects.compose(protocols.function_effects(machine).ok_or(
            Error::Mismatch("entry callee lacks its planned frame effects"),
        )?);
        for instruction in selected.instructions_and_terminators() {
            if let selected_instructions::SelectedInstructionKind::RegisterAccess { operation } =
                instruction.kind
            {
                match check_mask_operation(Preemption::Masked, operation) {
                    Ok(()) => (),
                    Err(Error::Unsupported(reason)) => {
                        masked_refusal.get_or_insert(reason);
                    }
                    Err(error) => return Err(error),
                }
            }
        }
        for row in function.instructions() {
            let instruction =
                roster
                    .instruction_or_terminator(row.instruction)
                    .ok_or(Error::Mismatch(
                        "physical instruction has no exact selected contract",
                    ))?;
            if let Some(callee) = instruction
                .kind
                .call_target()
                .and_then(|target| target.machine())
            {
                generated_effects = generated_effects.compose(&call_effects);
                pending.push(callee);
                continue;
            }
            let effects = &row.alternative.encoded;
            for ordinal in &effects.external_operand_reads {
                if row.operand_footprint(*ordinal).is_none() {
                    return Err(Error::Mismatch("physical effect has no exact operand"));
                }
            }
            for ordinal in &effects.external_operand_writes {
                if row.operand_footprint(*ordinal).is_none() {
                    return Err(Error::Mismatch("physical effect has no exact operand"));
                }
            }
            let record_row_effects = |footprint: &mut Footprint| -> Result<(), Error> {
                for ordinal in &effects.external_operand_reads {
                    let operand = row
                        .operand_footprint(*ordinal)
                        .ok_or(Error::Mismatch("physical effect has no exact operand"))?;
                    footprint.read_view(model, operand.view)?;
                }
                for ordinal in &effects.external_operand_writes {
                    let operand = row
                        .operand_footprint(*ordinal)
                        .ok_or(Error::Mismatch("physical effect has no exact operand"))?;
                    footprint.view(model, operand.view)?;
                }
                footprint.effects(model, effects)
            };
            if is_call(effects.control) {
                if matches!(
                    instruction.kind.call_target(),
                    Some(selected_instructions::SelectedCallTarget::Callable { .. })
                ) {
                    let call =
                        selected_instructions::calls::dynamic::call_record(selected, instruction)
                            .ok_or(Error::Mismatch(
                            "callable CPU footprint lost its selected call contract",
                        ))?;
                    if let Some(callees) = callable_cpu_targets(
                        &source.contracts,
                        callable_invocations,
                        machine,
                        call.owner,
                        call.call.target,
                    )? {
                        pending.extend(callees.iter().copied());
                    }
                    record_row_effects(&mut footprint)?;
                    continue;
                }
                let call = selected
                    .normalized_foreign_calls
                    .iter()
                    .find(|call| call.instruction == row.instruction)
                    .ok_or(Error::Unsupported(
                        "interrupt indirect call lacks admitted provider state",
                    ))?;
                if !call.call.callbacks.is_empty() {
                    return Err(Error::Unsupported(
                        "interrupt provider callback closure has no retained state footprint",
                    ));
                }
                if call.call.binding.boundary_entry_plan.state.preemption != Preemption::Masked {
                    masked_refusal
                        .get_or_insert("opaque interrupt callee does not promise masked execution");
                }
                let ceiling = call
                    .call
                    .binding
                    .boundary_entry_plan
                    .state
                    .permitted_transitive_use;
                opaque_control |= !ceiling
                    .intersection(MachineStateSet::new([
                        MachineState::ControlState,
                        MachineState::ExtendedState,
                    ]))
                    .is_empty();
                footprint.add_states(ceiling, ceiling);
            }
            record_row_effects(&mut footprint)?;
            record_register_family_state_effects(
                &mut footprint,
                row.alternative.key.family,
                target.architecture == target::Architecture::Aarch64,
            );
            if matches!(
                row.alternative.key.family,
                MachineAlternativeFamily::ModelSpecificRead
                    | MachineAlternativeFamily::ModelSpecificWrite
            ) {
                if target.architecture != target::Architecture::X86_64 {
                    return Err(Error::Unsupported(
                        "MSR architectural state requires x86-64",
                    ));
                }
                let instruction =
                    roster
                        .body_instruction(row.instruction)
                        .ok_or(Error::Mismatch(
                            "MSR row has no function-local selected instruction",
                        ))?;
                let expected =
                    if row.alternative.key.family == MachineAlternativeFamily::ModelSpecificRead {
                        selected_instructions::RegisterOperation::ModelSpecificRead
                    } else {
                        selected_instructions::RegisterOperation::ModelSpecificWrite
                    };
                if instruction.kind
                    != (selected_instructions::SelectedInstructionKind::RegisterAccess {
                        operation: expected,
                    })
                {
                    return Err(Error::Mismatch("MSR row and selected operation disagree"));
                }
                let selector = installation_admission::selected::selected_constant_operand(
                    selected,
                    row.instruction,
                    0,
                )?
                .and_then(|value| u32::try_from(value).ok());
                let architectural =
                    target_x86_64::x86_64_model_specific_register_state(expected, selector)
                        .map_err(Error::Unsupported)?;
                footprint.add_states(
                    architectural.machine_state(),
                    architectural.clobbered_state(),
                );
            }
        }
    }
    let effects = footprint.finish(model)?.with_generated_effects(
        generated_effects,
        frame_floating_control,
        opaque_control,
    );
    Ok(effects)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn riscv64_and_alpha_planned_call_effects_are_empty() {
        let expected = StateEffectsEvidence::new(
            RegisterSet::default(),
            RegisterSet::default(),
            MachineStateSet::empty(),
            MachineStateSet::empty(),
        );
        for arch in [target::Architecture::Riscv64, target::Architecture::Alpha] {
            assert_eq!(planned_call_effects(arch), expected);
        }
    }
}
