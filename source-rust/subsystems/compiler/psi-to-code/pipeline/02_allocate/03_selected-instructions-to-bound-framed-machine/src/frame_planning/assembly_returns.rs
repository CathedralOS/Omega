// Validates that allocated physical instructions and frame recipes satisfy
// checked assembly scalar-return and exact-control hardware-entry contracts.

use operation_operands::values::{AssemblyRegisterMaterialization, AssemblyRegisterVersion};
use selected_instructions::{
    MachineEncodedControlEffect, MachineEncodedEffects, SelectedInstruction,
    SelectedInstructionKind,
};
use semantic_vocabulary::IntegerValue;

// Probe the 1-based `MachineId` slot directly first, then binary-search if the
// slice is sorted by machine ID, falling back to a linear scan.
fn find_by_machine<T>(
    rows: &[T],
    machine: semantic_vocabulary::MachineId,
    key: impl Fn(&T) -> semantic_vocabulary::MachineId,
) -> Option<&T> {
    if let Some(index) = (machine.get() as usize).checked_sub(1)
        && let Some(row) = rows.get(index)
        && key(row) == machine
    {
        return Some(row);
    }
    let slot = rows.partition_point(|row| key(row) < machine);
    if let Some(row) = rows.get(slot)
        && key(row) == machine
    {
        return Some(row);
    }
    rows.iter().find(|row| key(row) == machine)
}

pub(crate) fn validate_function(
    target: target::NativeTarget,
    contracts: &selected_instructions::SelectedProgramContracts,
    physical: &register_model::ValidatedPhysicalRegisterModel,
    selected_function: &selected_instructions::SelectedFunction,
    machine_function: post_allocation_machine::PostAllocationMachineFunction<'_>,
    layout: &machine_code::FunctionTargetFrameLayout,
    protocol: &physical_recipes::frame_protocol::PlannedFrameFunction,
) -> Result<(), &'static str> {
    let Some(obligation) = contracts.function_abi(selected_function.machine) else {
        return Ok(());
    };
    if obligation.assembly_return.is_some() && obligation.assembly_hardware_entry.is_some() {
        return Err(
            "an assembly function cannot combine a scalar register return with a hardware-entry contract",
        );
    }
    if obligation.assembly_hardware_entry.is_some() {
        return validate_hardware_entry_function(target, machine_function, layout, protocol);
    }
    let Some(view) = obligation.assembly_return else {
        return Ok(());
    };
    let mut plain_write = None;
    validate_scalar_return_function(
        obligation,
        view,
        physical,
        selected_function,
        machine_function,
        protocol,
        &mut plain_write,
    )
}

pub(super) fn validate(frame: &crate::PhysicalFrameProgram) -> Result<(), &'static str> {
    let program = &frame.instructions;
    let mut plain_write: Option<MachineEncodedEffects> = None;
    for obligation in program.contracts.function_abis().iter() {
        if obligation.assembly_return.is_some() && obligation.assembly_hardware_entry.is_some() {
            return Err(
                "an assembly function cannot combine a scalar register return with a hardware-entry contract",
            );
        }
        if obligation.assembly_hardware_entry.is_some() {
            validate_hardware_entry(frame, obligation.machine)?;
            continue;
        }
        let Some(view) = obligation.assembly_return else {
            continue;
        };
        let protocol = find_by_machine(frame.protocols.functions(), obligation.machine, |row| {
            row.machine
        })
        .ok_or("checked assembly return has no physical frame recipe")?;
        let machine_function = program
            .machine
            .function(obligation.machine)
            .ok_or("missing checked assembly body in physical program")?;
        let selected_function = program
            .function(obligation.machine)
            .ok_or("missing selected definitions for checked assembly body")?;
        validate_scalar_return_function(
            obligation,
            view,
            program.physical(),
            selected_function,
            machine_function,
            protocol,
            &mut plain_write,
        )?;
    }
    Ok(())
}

fn validate_scalar_return_function(
    obligation: &target_vocabulary::function_abi::LegalizedFunctionAbi,
    view: terminal_psi::AsmRegisterView,
    physical: &register_model::ValidatedPhysicalRegisterModel,
    selected_function: &selected_instructions::SelectedFunction,
    function: post_allocation_machine::PostAllocationMachineFunction<'_>,
    protocol: &physical_recipes::frame_protocol::PlannedFrameFunction,
    plain_write: &mut Option<MachineEncodedEffects>,
) -> Result<(), &'static str> {
    let permit = physical
        .model()
        .view_named(view.name())
        .ok_or("checked assembly result register is missing from the physical model")?;
    use physical_recipes::frame_protocol::FrameRecipe;
    let bytes = match protocol.recipe() {
        FrameRecipe::X86(recipe) => recipe.frame_size_bytes(),
        FrameRecipe::Aarch64(recipe) => recipe.frame_size_bytes(),
    };
    if bytes != 0 {
        return Err("this checked assembly return cannot introduce a physical stack frame");
    }
    let (Some(block), 1) = (function.blocks.first(), function.blocks.len()) else {
        return Err(
            "checked assembly local transfers must realize one contiguous instruction sequence",
        );
    };
    let mut writes = block.instructions.iter();
    let terminal = writes
        .next_back()
        .ok_or("checked assembly return has no physical instructions")?;
    if !matches!(
        terminal.alternative.encoded.control,
        MachineEncodedControlEffect::ReturnFromActivationStackV1
            | MachineEncodedControlEffect::ReturnIndirectRegisterV1 { .. }
    ) || !matches!(terminal.operands, [result] if result.read_units == permit.write_units)
    {
        return Err("physical return does not consume the checked assembly result register");
    }
    let selected = selected_function
        .block(block.block)
        .ok_or("missing selected definitions for checked assembly body")?;
    let final_version = obligation
        .assembly_register_versions
        .last()
        .ok_or("checked assembly return has no reaching definition")?;
    if obligation
        .assembly_register_versions
        .iter()
        .any(|version| version.view != view)
    {
        return Err("checked assembly physical body requires a single register view");
    }
    let mut selected = selected.instructions.iter();
    // Several labels can observe the same uninterrupted SSA version.
    let mut expected = obligation
        .assembly_register_versions
        .chunk_by(|left, right| {
            left.operation == right.operation
                && left.value == right.value
                && left.materialization == right.materialization
        })
        .map(|edges| &edges[0])
        .peekable();
    let mut holds_result = false;
    let expected_write = if writes.len() == 0 {
        None
    } else {
        Some(
            plain_write
                .get_or_insert_with(|| MachineEncodedEffects::fallthrough_v1(Vec::new(), vec![0])),
        )
    };
    for instruction in writes {
        let definition = selected
            .find(|source| source.id == instruction.instruction)
            .ok_or("physical assembly write has no ordered selected definition")?;
        if matches!(
            definition.kind,
            SelectedInstructionKind::RegisterAccess {
                operation: terminal_psi::RegisterOperation::CpuNop
                    | terminal_psi::RegisterOperation::CpuPause,
            }
        ) {
            if instruction.alternative.encoded
                != MachineEncodedEffects::fallthrough_v1(Vec::new(), Vec::new())
                || !instruction.unit_defs.is_empty()
                || !instruction.unit_clobbers.is_empty()
                || !instruction.unit_uses.is_empty()
            {
                return Err(
                    "physical assembly nop changes its required register or flag footprint",
                );
            }
            continue;
        }
        // The chosen alternative must preserve flags. A materialization of zero
        // implemented by XOR is a different footprint from an immediate move.
        if Some(&instruction.alternative.encoded) != expected_write.as_deref()
            || instruction.unit_defs != permit.write_units
            || !instruction.unit_clobbers.is_empty()
            || !instruction.unit_uses.is_empty()
        {
            return Err("physical assembly write changes its required register or flag footprint");
        }
        let SelectedInstructionKind::MaterializeI64 { value } = definition.kind else {
            return Err("physical assembly write is not an immediate register definition");
        };
        // Both eax and w0 clear the upper half. A scalar signed -1 materialized
        // into the full return register would produce different upper bits.
        let zero_extended = match value.into_integer_value() {
            IntegerValue::Signed(number) => u32::try_from(number).is_ok(),
            IntegerValue::Unsigned(number) => u32::try_from(number).is_ok(),
        };
        if !zero_extended {
            return Err("physical assembly write does not zero-extend the 32-bit register");
        }
        holds_result = establishes(definition, value.into_integer_value(), final_version);
        let _ = expected.next_if(|row| establishes(definition, value.into_integer_value(), row));
    }
    if expected.next().is_some() || !holds_result {
        return Err(
            "allocated assembly instructions do not establish each register version in edge order through ret",
        );
    }
    Ok(())
}

fn establishes(
    instruction: &SelectedInstruction,
    literal: IntegerValue,
    version: &AssemblyRegisterVersion,
) -> bool {
    version.materialization == AssemblyRegisterMaterialization::IntegerImmediate(literal)
        && instruction
            .provenance
            .operations_slice()
            .contains(&version.operation)
        && instruction
            .provenance
            .values_slice()
            .contains(&version.value)
}

fn validate_hardware_entry(
    frame: &crate::PhysicalFrameProgram,
    machine: semantic_vocabulary::MachineId,
) -> Result<(), &'static str> {
    let layout_plan = frame.frame.plan();
    let layout = find_by_machine(&layout_plan.functions, machine, |row| row.machine)
        .ok_or("exact-control hardware-entry assembly has no frame layout")?;
    let protocol = find_by_machine(frame.protocols.functions(), machine, |row| row.machine)
        .ok_or("exact-control hardware-entry assembly has no physical frame recipe")?;
    let function = frame
        .instructions
        .machine
        .function(machine)
        .ok_or("missing exact-control hardware-entry body in physical program")?;
    validate_hardware_entry_function(layout_plan.target, function, layout, protocol)
}

fn validate_hardware_entry_function(
    target: target::NativeTarget,
    function: post_allocation_machine::PostAllocationMachineFunction<'_>,
    layout: &machine_code::FunctionTargetFrameLayout,
    protocol: &physical_recipes::frame_protocol::PlannedFrameFunction,
) -> Result<(), &'static str> {
    if target.architecture != target::Architecture::X86_64 {
        return Err("exact-control hardware-entry assembly requires an x86-64 target");
    }
    if layout.frame_size_bytes != 0
        || layout.red_zone_resident_bytes != 0
        || !layout.callee_save_slots.is_empty()
        || !layout.local_storage_slots.is_empty()
        || layout.outgoing_abi_area.byte_size != 0
    {
        return Err(
            "exact-control hardware-entry assembly cannot introduce a compiler-allocated stack frame or callee-save slots",
        );
    }
    use physical_recipes::frame_protocol::FrameRecipe;
    let FrameRecipe::X86(recipe) = protocol.recipe() else {
        return Err("exact-control hardware-entry assembly requires an x86-64 frame recipe");
    };
    if recipe.frame_size_bytes() != 0 || !recipe.slots().is_empty() || recipe.probe().touches != 0 {
        return Err(
            "exact-control hardware-entry assembly requires zero prologue and epilogue bytes",
        );
    }
    let mut saw_privileged_stop = false;
    for block in &function.blocks {
        for instruction in &block.instructions {
            match instruction.alternative.encoded.control {
                MachineEncodedControlEffect::ReturnFromActivationStackV1
                | MachineEncodedControlEffect::ReturnIndirectRegisterV1 { .. } => {
                    return Err(
                        "exact-control hardware-entry assembly cannot emit an ordinary return",
                    );
                }
                MachineEncodedControlEffect::PrivilegedStopV1 => {
                    saw_privileged_stop = true;
                }
                MachineEncodedControlEffect::CrashV1
                | MachineEncodedControlEffect::FallThroughOrTrapV1
                | MachineEncodedControlEffect::FallThroughOrStopV1
                | MachineEncodedControlEffect::HostedExitOrTrapV1
                | MachineEncodedControlEffect::HostedWriteReturnOrTrapV1
                | MachineEncodedControlEffect::FallThroughV1
                | MachineEncodedControlEffect::AtomicRetryUntilCommitV1
                | MachineEncodedControlEffect::ConditionalRelativeBranchV1
                | MachineEncodedControlEffect::DirectRelativeCallV1
                | MachineEncodedControlEffect::DirectRelativeTailCallV1
                | MachineEncodedControlEffect::IndirectExternalCallV1
                | MachineEncodedControlEffect::IndirectTableCallOrTrapV1
                | MachineEncodedControlEffect::SupervisorCallV1
                | MachineEncodedControlEffect::UnconditionalRelativeBranchV1 => {}
            }
        }
    }
    if !saw_privileged_stop {
        return Err(
            "exact-control hardware-entry assembly must exit through a modeled privilege-exit instruction",
        );
    }
    Ok(())
}
