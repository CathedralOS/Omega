// Support module for `entry-planning` that walks a framed body's closed call
// graph to measure its architectural register and machine-state footprint.
use calling_conventions::{
    MachineState, MachineStateSet, Preemption, RegisterSet, StateEffectsEvidence,
};
use frame_planning::SelectedInstructionRoster;
use installation_admission::cpu::{
    BodyCpuEffects, Error, Footprint, callable_cpu_targets, check_mask_operation, is_call,
};
use register_model::RegisterUnitKind;
use selected_instructions::MachineAlternativeFamily;
use semantic_vocabulary::MachineId;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PlannedBodyCpuState {
    effects: BodyCpuEffects, // Aggregated register, machine-state, and frame-protocol effects.
    physical: [u8; 32],      // Post-allocation program identity verified in `require_body`.
    frame: std::sync::Arc<machine_code::TargetFrameLayoutPlan>, // Exact frame layout plan this measurement was derived from.
    entry: MachineId,       // Entry machine whose call closure was walked.
    preemption: Preemption, // Preemption regime (e.g. Masked) checked against register-access ops and callees.
}
impl PlannedBodyCpuState {
    pub fn observations(&self) -> &BodyCpuEffects {
        &self.effects
    }
    pub fn into_effects(self) -> StateEffectsEvidence {
        self.effects.into_effects()
    }
    pub fn require_body(
        &self,
        frame: &frame_planning::PhysicalFrameProgram,
        entry: MachineId,
        preemption: Preemption,
    ) -> Result<(), Error> {
        if self.physical != frame.instructions.identity
            || !frame.frame.has_plan(&self.frame)
            || self.entry != entry
            || self.preemption != preemption
        {
            return Err(Error::Mismatch(
                "installed CPU-state measurement names another physical body or entry contract",
            ));
        }
        Ok(())
    }
}
impl std::ops::Deref for PlannedBodyCpuState {
    type Target = BodyCpuEffects;
    fn deref(&self) -> &Self::Target {
        &self.effects
    }
}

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

pub fn plan(
    frame_program: &frame_planning::PhysicalFrameProgram,
    entry: MachineId,
    preemption: Preemption,
) -> Result<PlannedBodyCpuState, Error> {
    let source = &frame_program.instructions;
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
    let frame_layouts = &frame_program.frame.plan().functions;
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
        generated_effects =
            generated_effects.compose(frame_program.protocols.function_effects(machine).ok_or(
                Error::Mismatch("entry callee lacks its planned frame effects"),
            )?);
        for instruction in selected.instructions() {
            if let selected_instructions::SelectedInstructionKind::RegisterAccess { operation } =
                instruction.kind
            {
                check_mask_operation(preemption, operation)?;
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
                let instruction =
                    roster
                        .body_instruction(row.instruction)
                        .ok_or(Error::Mismatch(
                            "native call has no exact selected instruction",
                        ))?;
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
                if preemption == Preemption::Masked
                    && call.call.binding.boundary_entry_plan.state.preemption != Preemption::Masked
                {
                    return Err(Error::Unsupported(
                        "opaque interrupt callee does not promise masked execution",
                    ));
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
            // Subset dispatch over the 600+ variant ISA `MachineAlternativeFamily` catalog for
            // control/segment/FX/MSR families whose architectural state extends beyond `record_row_effects`.
            #[allow(clippy::wildcard_enum_match_arm)]
            match row.alternative.key.family {
                MachineAlternativeFamily::CodeSegmentReload
                | MachineAlternativeFamily::DataSegmentReload => {
                    footprint.state(MachineState::ControlState);
                    footprint.state(MachineState::SegmentState);
                    footprint.clobber(MachineState::SegmentState);
                }
                MachineAlternativeFamily::FxStateSave => {
                    footprint.state(MachineState::VectorRegisters);
                    footprint.state(MachineState::ExtendedState);
                    footprint.state(MachineState::ControlState);
                }
                MachineAlternativeFamily::FxStateRestore => {
                    footprint.state(MachineState::VectorRegisters);
                    footprint.clobber(MachineState::VectorRegisters);
                    footprint.state(MachineState::ExtendedState);
                    footprint.clobber(MachineState::ExtendedState);
                    footprint.state(MachineState::ControlState);
                    footprint.clobber(MachineState::ControlState);
                }
                MachineAlternativeFamily::PrivilegeInterruptReturn
                | MachineAlternativeFamily::PrivilegeInterruptReturnFullContext
                | MachineAlternativeFamily::PrivilegeSystemReturn
                | MachineAlternativeFamily::PrivilegeSystemReturnFullContext => {
                    for state in [
                        MachineState::ControlState,
                        MachineState::SegmentState,
                        MachineState::Flags,
                        MachineState::InstructionPointer,
                        MachineState::StackPointer,
                    ] {
                        footprint.state(state);
                        footprint.clobber(state);
                    }
                }
                MachineAlternativeFamily::SegmentSelectorRead => {
                    footprint.state(MachineState::SegmentState);
                }
                MachineAlternativeFamily::ControlRegisterRead
                | MachineAlternativeFamily::GlobalDescriptorTableLoad
                | MachineAlternativeFamily::GlobalDescriptorTableStore
                | MachineAlternativeFamily::TaskRegisterActivate
                | MachineAlternativeFamily::InstalledInterruptCpuCheck
                | MachineAlternativeFamily::InstalledInterruptTaskCommit
                | MachineAlternativeFamily::InstalledInterruptTablePublication
                | MachineAlternativeFamily::TaskRegisterRead
                | MachineAlternativeFamily::ControlRegisterWrite => {
                    footprint.state(MachineState::ControlState);
                    if matches!(
                        row.alternative.key.family,
                        MachineAlternativeFamily::GlobalDescriptorTableLoad
                            | MachineAlternativeFamily::TaskRegisterActivate
                            | MachineAlternativeFamily::InstalledInterruptTaskCommit
                            | MachineAlternativeFamily::InstalledInterruptTablePublication
                            | MachineAlternativeFamily::ControlRegisterWrite
                    ) {
                        footprint.clobber(MachineState::ControlState);
                    }
                }
                MachineAlternativeFamily::ModelSpecificRead
                | MachineAlternativeFamily::ModelSpecificWrite => {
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
                    let expected = if row.alternative.key.family
                        == MachineAlternativeFamily::ModelSpecificRead
                    {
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
                _ => {}
            }
        }
    }
    let effects = footprint.finish(model)?.with_generated_effects(
        generated_effects,
        frame_floating_control,
        opaque_control,
    );
    Ok(PlannedBodyCpuState {
        effects,
        physical: source.identity,
        frame: frame_program.frame.shared_plan(),
        entry,
        preemption,
    })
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
