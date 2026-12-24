// Per-instruction exit-contract validators (preservation writes, internal/foreign calls, traps, process exits, and returns) for `exit_contract`.

use super::*;

pub(super) fn frame_permissions(
    physical: &ValidatedPhysicalRegisterModel,
    frame: Option<&FunctionTargetFrameLayout>,
) -> Result<(UnitSet, bool), WholeFunctionExitContractError> {
    let Some(frame) = frame else {
        return Ok((UnitSet::default(), false));
    };
    let mut units = UnitSet::default();
    for slot in &frame.callee_save_slots {
        let view = physical
            .model()
            .view(slot.storage_view)
            .ok_or(WholeFunctionExitContractError::InvalidConvention)?;
        for &unit in &view.units {
            units.insert(unit);
        }
    }
    Ok((
        units,
        matches!(
            frame.return_address,
            ReturnAddressFrameCustody::SavedLinkRegister { .. }
        ),
    ))
}

#[allow(clippy::too_many_arguments)]
pub(super) fn validate_preservation_writes(
    machine: &ExitRowRequirements,
    unit_pool: &[RegisterUnitId],
    encoding: &ExitInstructionEncoding,
    callee_saved: &UnitSet,
    link_units: &UnitSet,
    allowed_callee_saved: &UnitSet,
    allow_link_write: bool,
    instruction: SelectedInstructionId,
    modified_callee_saved: &mut UnitSet,
    encoded: &machine_code::SelectedFormEncodedRowStore,
) -> Result<(), WholeFunctionExitContractError> {
    let empty_stack = UnitSet::default();
    let mut unused_addrs = [0usize; 0];
    validate_writes_and_check_stack(
        machine,
        unit_pool,
        encoding,
        callee_saved,
        link_units,
        &empty_stack,
        allowed_callee_saved,
        allow_link_write,
        instruction,
        modified_callee_saved,
        encoded,
        None,
        &mut unused_addrs,
        false,
    )?;
    Ok(())
}

/// Combined single-pass preservation + stack-unit check using `clean_footprint_addrs`
/// (which holds only footprints whose implicit defs/clobbers are all `< 128` and
/// disjoint from `callee_saved | link_units | stack_units`).
#[allow(clippy::too_many_arguments)]
pub(super) fn validate_writes_and_check_stack(
    machine: &ExitRowRequirements,
    unit_pool: &[RegisterUnitId],
    encoding: &ExitInstructionEncoding,
    callee_saved: &UnitSet,
    link_units: &UnitSet,
    stack_units: &UnitSet,
    allowed_callee_saved: &UnitSet,
    allow_link_write: bool,
    instruction: SelectedInstructionId,
    modified_callee_saved: &mut UnitSet,
    encoded: &machine_code::SelectedFormEncodedRowStore,
    fast_restricted_low: Option<u128>,
    clean_footprint_addrs: &mut [usize],
    check_stack_writes: bool,
) -> Result<bool, WholeFunctionExitContractError> {
    let mut touches_stack = false;
    let mut validate = |unit: &RegisterUnitId| {
        if check_stack_writes && stack_units.contains(unit) {
            touches_stack = true;
        }
        if callee_saved.contains(unit) {
            if !allowed_callee_saved.contains(unit) {
                return Err(WholeFunctionExitContractError::CalleeSavedWrite {
                    instruction,
                    unit: *unit,
                });
            }
            modified_callee_saved.insert(*unit);
        }
        if link_units.contains(unit) && !allow_link_write {
            return Err(WholeFunctionExitContractError::LinkRegisterWrite(
                instruction,
            ));
        }
        Ok(())
    };
    if machine.unit_defs.len != 0 {
        let defs_start = machine.unit_defs.start as usize;
        let defs_end = defs_start + machine.unit_defs.len as usize;
        for unit in &unit_pool[defs_start..defs_end] {
            validate(unit)?;
        }
    }
    if machine.unit_clobbers.len != 0 {
        let clobbers_start = machine.unit_clobbers.start as usize;
        let clobbers_end = clobbers_start + machine.unit_clobbers.len as usize;
        for unit in &unit_pool[clobbers_start..clobbers_end] {
            validate(unit)?;
        }
    }
    if let Some(footprint) = encoded.footprint(encoding.footprint) {
        if footprint.implicit_defs.is_empty() && footprint.implicit_clobbers.is_empty() {
            return Ok(touches_stack);
        }
        if let Some(restricted_low) = fast_restricted_low
            && !clean_footprint_addrs.is_empty()
        {
            let addr = std::ptr::from_ref(footprint) as usize;
            let slot = (addr >> 4) & (clean_footprint_addrs.len() - 1);
            if clean_footprint_addrs[slot] == addr {
                return Ok(touches_stack);
            }
            let mut all_clean_low = true;
            for unit in footprint
                .implicit_defs
                .iter()
                .chain(&footprint.implicit_clobbers)
            {
                if (unit.0 as usize) >= 128 || (restricted_low & (1u128 << unit.0)) != 0 {
                    all_clean_low = false;
                }
                validate(unit)?;
            }
            if all_clean_low {
                clean_footprint_addrs[slot] = addr;
            }
            return Ok(touches_stack);
        }
        for unit in footprint
            .implicit_defs
            .iter()
            .chain(&footprint.implicit_clobbers)
        {
            validate(unit)?;
        }
    }
    Ok(touches_stack)
}

pub(super) fn validate_internal_call(
    target: NativeTarget,
    physical: &ValidatedPhysicalRegisterModel,
    stack_pointer: RegisterViewId,
    instruction: SelectedInstructionId,
    call_target: SelectedCallTarget,
    encoding: &ExitInstructionEncoding,
    layout: &ResolvedSelectedFormRow,
    encoded: &machine_code::SelectedFormEncodedRowStore,
) -> Result<(), WholeFunctionExitContractError> {
    use WholeFunctionExitContractError::{NonReturnControlEffect, NonReturnStackEffect};
    let Some((bytes, footprint)) = encoding.decoded(encoded) else {
        return Err(NonReturnControlEffect(instruction));
    };
    let control_matches = match (call_target, &encoding.form) {
        (SelectedCallTarget::Machine(callee), ExitInstructionForm::InternalCall(fixup)) => {
            fixup.callee == callee
                && layout.internal_machine_fixup() == Some(**fixup)
                && matches!(
                    footprint.encoded.control,
                    MachineEncodedControlEffect::DirectRelativeCallV1
                        | MachineEncodedControlEffect::DirectRelativeTailCallV1
                )
        }
        (SelectedCallTarget::Callable { .. }, ExitInstructionForm::Encoded) => {
            layout.internal_machine_fixup.is_none()
                && footprint.encoded.control
                    == MachineEncodedControlEffect::IndirectTableCallOrTrapV1
        }
        _ => false,
    };
    if encoding.disposition != ExitInstructionDisposition::Retained
        || bytes != layout.bytes
        || layout.branch.is_some()
        || layout.normalized_foreign_call_fixup.is_some()
        || !control_matches
        || footprint.encoded.trap != MachineEncodedTrapBehavior::MayArchitecturalFaultV1
    {
        return Err(NonReturnControlEffect(instruction));
    }
    let selector = selected_instructions::calls::dynamic::selector(physical).map(|reg| reg.id);
    let effects_match =
        call_memory_stack_effects_match(target, stack_pointer, footprint, &[], selector);
    if !effects_match {
        return Err(NonReturnStackEffect(instruction));
    }
    Ok(())
}

pub(super) fn validate_normalized_foreign_call(
    abi: &TargetExitAbi,
    stack_pointer: RegisterViewId,
    instruction: SelectedInstructionId,
    constraint: register_model::RegisterConstraintKey,
    encoding: &ExitInstructionEncoding,
    layout: &ResolvedSelectedFormRow,
    encoded: &machine_code::SelectedFormEncodedRowStore,
) -> Result<(), WholeFunctionExitContractError> {
    use WholeFunctionExitContractError::{NonReturnControlEffect, NonReturnStackEffect};
    let target = abi.target();
    if constraint.family == register_model::RegisterConstraintFamily::SystemCall {
        if !matches!(encoding.form, ExitInstructionForm::Encoded) {
            return Err(NonReturnControlEffect(instruction));
        }
        let Some((bytes, footprint)) = encoding.decoded(encoded) else {
            return Err(NonReturnControlEffect(instruction));
        };
        if !abi.allows_system_call(constraint)
            || encoding.disposition != ExitInstructionDisposition::Retained
            || encoding.address.is_some()
            || bytes != layout.bytes
            || layout.branch.is_some()
            || layout.internal_machine_fixup.is_some()
            || layout.normalized_foreign_call_fixup.is_some()
            || footprint.encoded.control != MachineEncodedControlEffect::SupervisorCallV1
            || footprint.encoded.trap != MachineEncodedTrapBehavior::MayArchitecturalFaultV1
        {
            return Err(NonReturnControlEffect(instruction));
        }
        if footprint.encoded.memory != MachineEncodedMemoryEffect::NoneV1
            || footprint.encoded.stack != MachineEncodedStackEffect::UnchangedV1
        {
            return Err(NonReturnStackEffect(instruction));
        }
        return Ok(());
    }
    let Some((bytes, footprint)) = encoding.decoded(encoded) else {
        return Err(NonReturnControlEffect(instruction));
    };
    let control_matches = match &encoding.form {
        ExitInstructionForm::ForeignCall(fixup) => {
            layout.normalized_foreign_call_fixup.as_ref() == Some(fixup)
                && footprint.encoded.control == MachineEncodedControlEffect::DirectRelativeCallV1
        }
        ExitInstructionForm::Encoded => {
            layout.normalized_foreign_call_fixup.is_none()
                && footprint.encoded.control == MachineEncodedControlEffect::IndirectExternalCallV1
        }
        ExitInstructionForm::InternalCall(_)
        | ExitInstructionForm::DeferredControl
        | ExitInstructionForm::ImageAddress => false,
    };
    if encoding.disposition != ExitInstructionDisposition::Retained
        || bytes != layout.bytes
        || layout.branch.is_some()
        || layout.internal_machine_fixup.is_some()
        || !control_matches
        || footprint.encoded.trap != MachineEncodedTrapBehavior::MayArchitecturalFaultV1
    {
        return Err(NonReturnControlEffect(instruction));
    }
    let callbacks = match &encoding.form {
        ExitInstructionForm::ForeignCall(fixup) => fixup.callbacks.as_slice(),
        ExitInstructionForm::Encoded
        | ExitInstructionForm::InternalCall(_)
        | ExitInstructionForm::DeferredControl
        | ExitInstructionForm::ImageAddress => &[],
    };
    let effects_match =
        call_memory_stack_effects_match(target, stack_pointer, footprint, callbacks, None);
    if !effects_match {
        return Err(NonReturnStackEffect(instruction));
    }
    Ok(())
}

// On x86-64, a direct `call` pushes an 8-byte return address below `rsp`, while
// AArch64 `bl` writes `x30` with no stack or memory write. Tail calls leave both
// stack and memory unchanged; callback materializations write to record fields or
// the outgoing stack area.
pub(super) fn call_memory_stack_effects_match(
    target: NativeTarget,
    stack_pointer: RegisterViewId,
    footprint: &machine_code::SelectedFormDecodedFootprint,
    callbacks: &[machine_code::SelectedFormCallbackMaterialization],
    selector: Option<RegisterViewId>,
) -> bool {
    let stack_matches =
        if footprint.encoded.control == MachineEncodedControlEffect::DirectRelativeTailCallV1 {
            footprint.encoded.stack == MachineEncodedStackEffect::UnchangedV1
        } else {
            match target.architecture {
                Architecture::X86_64 => {
                    footprint.encoded.stack
                        == MachineEncodedStackEffect::CallReturnAddressLifecycleV1 {
                            stack_pointer,
                            return_address_byte_count: 8,
                        }
                }
                Architecture::Aarch64 => {
                    footprint.encoded.stack == MachineEncodedStackEffect::UnchangedV1
                }
                Architecture::Riscv64
                | Architecture::Alpha
                | Architecture::Wasm32
                | Architecture::Wasm64 => false,
            }
        };
    let memory_matches = match footprint.encoded.control {
        MachineEncodedControlEffect::IndirectExternalCallV1 => {
            matches!(footprint.encoded.memory,
                MachineEncodedMemoryEffect::ReadTableFieldV1 { pointer_operand, .. }
                    if footprint.encoded.external_operand_reads.contains(&pointer_operand))
        }
        MachineEncodedControlEffect::IndirectTableCallOrTrapV1 => {
            matches!(footprint.encoded.memory,
            MachineEncodedMemoryEffect::ReadPointerV1 { pointer_operand, byte_count: 8 }
                if selector.is_some_and(|selector| reads_selector(
                    &footprint.encoded.external_operand_reads,
                    &footprint.register_reads,
                    pointer_operand,
                    selector,
                )))
        }
        MachineEncodedControlEffect::DirectRelativeCallV1
            if callbacks.iter().any(|callback| {
                matches!(
                    callback.destination,
                    machine_code::CallbackAddressDestination::RecordField { .. }
                        | machine_code::CallbackAddressDestination::OutgoingStack { .. }
                )
            }) =>
        {
            footprint.encoded.memory == MachineEncodedMemoryEffect::PrivateCallbackMaterializationV1
        }
        MachineEncodedControlEffect::DirectRelativeTailCallV1 => {
            footprint.encoded.memory == MachineEncodedMemoryEffect::NoneV1
        }
        MachineEncodedControlEffect::DirectRelativeCallV1 => match target.architecture {
            Architecture::X86_64 => {
                footprint.encoded.memory
                    == MachineEncodedMemoryEffect::WriteReturnAddressBelowStackPointerV1 {
                        stack_pointer,
                        byte_count: 8,
                    }
            }
            Architecture::Aarch64 => footprint.encoded.memory == MachineEncodedMemoryEffect::NoneV1,
            Architecture::Riscv64
            | Architecture::Alpha
            | Architecture::Wasm32
            | Architecture::Wasm64 => false,
        },
        MachineEncodedControlEffect::CrashV1
        | MachineEncodedControlEffect::FallThroughOrTrapV1
        | MachineEncodedControlEffect::FallThroughOrStopV1
        | MachineEncodedControlEffect::PrivilegedStopV1
        | MachineEncodedControlEffect::HostedExitOrTrapV1
        | MachineEncodedControlEffect::HostedWriteReturnOrTrapV1
        | MachineEncodedControlEffect::FallThroughV1
        | MachineEncodedControlEffect::AtomicRetryUntilCommitV1
        | MachineEncodedControlEffect::ConditionalRelativeBranchV1
        | MachineEncodedControlEffect::ReturnFromActivationStackV1
        | MachineEncodedControlEffect::ReturnIndirectRegisterV1 { .. }
        | MachineEncodedControlEffect::SupervisorCallV1
        | MachineEncodedControlEffect::UnconditionalRelativeBranchV1 => false,
    };
    stack_matches && memory_matches
}

pub(super) fn reads_selector(
    inputs: &[u16],
    registers: &[RegisterViewId],
    pointer: u16,
    selector: RegisterViewId,
) -> bool {
    if inputs.len() != registers.len() {
        return false;
    }
    let mut reads = inputs
        .iter()
        .zip(registers)
        .filter(|(input, _)| **input == pointer);
    reads.next().is_some_and(|(_, view)| *view == selector) && reads.next().is_none()
}

pub(super) fn validate_process_exit(
    _physical: &ValidatedPhysicalRegisterModel,
    instruction: &ExitSourceRequirements,
    _machine: &ExitRowRequirements,
    encoding: &ExitInstructionEncoding,
    layout: &ResolvedSelectedFormRow,
    block_end: u64,
    encoded: &machine_code::SelectedFormEncodedRowStore,
) -> Result<(), WholeFunctionExitContractError> {
    use WholeFunctionExitContractError as Error;
    if let ProcessExitRequirements::Trap(trap) = instruction.process_exit()? {
        return validate_trap_bytes(instruction.id, trap, encoding, layout, block_end, encoded);
    }
    if !matches!(encoding.form, ExitInstructionForm::Encoded) {
        return Err(Error::InstructionRosterMismatch(instruction.id));
    }
    let Some((bytes, footprint)) = encoding.decoded(encoded) else {
        return Err(Error::InstructionRosterMismatch(instruction.id));
    };
    if encoding.disposition != ExitInstructionDisposition::Retained
        || bytes.is_empty()
        || bytes != layout.bytes
        || layout.branch.is_some()
        || encoding.address.is_some()
        || layout.offset.checked_add(bytes.len() as u64) != Some(block_end)
        || footprint.encoded.control != MachineEncodedControlEffect::HostedExitOrTrapV1
        || footprint.encoded.trap != MachineEncodedTrapBehavior::HostedExitReturnedV1
        || footprint.encoded.stack != MachineEncodedStackEffect::UnchangedV1
        || footprint.encoded.memory != MachineEncodedMemoryEffect::NoneV1
        || footprint.encoded.external_operand_reads != [0]
        || !footprint.encoded.external_operand_writes.is_empty()
    {
        return Err(Error::NonReturnControlEffect(instruction.id));
    }
    Ok(())
}

pub(super) fn validate_trap(
    _physical: &ValidatedPhysicalRegisterModel,
    instruction: &ExitSourceRequirements,
    _machine: &ExitRowRequirements,
    encoding: &ExitInstructionEncoding,
    layout: &ResolvedSelectedFormRow,
    block_end: u64,
    encoded: &machine_code::SelectedFormEncodedRowStore,
) -> Result<(), WholeFunctionExitContractError> {
    let requirement = instruction.trap()?;
    validate_trap_bytes(
        instruction.id,
        requirement,
        encoding,
        layout,
        block_end,
        encoded,
    )
}
pub(super) fn validate_trap_bytes(
    instruction: SelectedInstructionId,
    requirement: &TrapRequirements,
    encoding: &ExitInstructionEncoding,
    layout: &ResolvedSelectedFormRow,
    block_end: u64,
    encoded: &machine_code::SelectedFormEncodedRowStore,
) -> Result<(), WholeFunctionExitContractError> {
    use WholeFunctionExitContractError as Error;
    if !matches!(encoding.form, ExitInstructionForm::Encoded) {
        return Err(Error::InstructionRosterMismatch(instruction));
    }
    let Some((bytes, footprint)) = encoding.decoded(encoded) else {
        return Err(Error::InstructionRosterMismatch(instruction));
    };
    let effects = &footprint.encoded;
    let TrapRequirements {
        control,
        trap,
        counter_units,
        clobbers,
    } = requirement;
    if encoding.disposition != ExitInstructionDisposition::Retained
        || bytes.is_empty()
        || bytes != layout.bytes
        || layout.branch.is_some()
        || encoding.address.is_some()
        || layout.offset.checked_add(bytes.len() as u64) != Some(block_end)
        || effects.control != *control
        || effects.trap != *trap
        || effects.stack != MachineEncodedStackEffect::UnchangedV1
        || effects.memory != MachineEncodedMemoryEffect::NoneV1
        || !effects.external_operand_reads.is_empty()
        || !effects.external_operand_writes.is_empty()
        || effects.implicit_unit_uses != *counter_units
        || effects.implicit_unit_defs != *counter_units
        || effects.implicit_unit_clobbers != *clobbers
    {
        return Err(Error::NonReturnControlEffect(instruction));
    }
    Ok(())
}

pub(super) fn target_contract_inputs<'a>(
    physical: &'a ValidatedPhysicalRegisterModel,
    target: NativeTarget,
    abi: &TargetExitAbi,
) -> Result<
    (
        WholeFunctionExitPolicy,
        &'a PreservationConvention,
        &'static str,
        Option<&'static str>,
        EntryAssumptionKind,
    ),
    WholeFunctionExitContractError,
> {
    if abi.target() != target || abi.model() != physical.identity() {
        return Err(WholeFunctionExitContractError::RootMismatch);
    }
    let selected = abi
        .preservation(physical)
        .ok_or(WholeFunctionExitContractError::UnsupportedTargetPolicy)?;
    let convention = selected.convention;
    match selected.kind {
        FrameAbiPreservationConvention::SystemVAMD64 => Ok((
            WholeFunctionExitPolicy::SystemVAMD64FramelessLeafV1,
            convention,
            "rsp",
            None,
            EntryAssumptionKind::ActivationStack,
        )),
        FrameAbiPreservationConvention::MicrosoftX64 => Ok((
            WholeFunctionExitPolicy::MicrosoftX64FramelessLeafV1,
            convention,
            "rsp",
            None,
            EntryAssumptionKind::ActivationStack,
        )),
        FrameAbiPreservationConvention::Aapcs64 => Ok((
            WholeFunctionExitPolicy::Aapcs64FramelessLeafV1,
            convention,
            "sp",
            Some("x30"),
            EntryAssumptionKind::LinkRegister,
        )),
        FrameAbiPreservationConvention::DarwinAapcs64 => Ok((
            WholeFunctionExitPolicy::DarwinAapcs64FramelessLeafV1,
            convention,
            "sp",
            Some("x30"),
            EntryAssumptionKind::LinkRegister,
        )),
    }
}

pub(super) fn view<'model>(
    physical: &'model ValidatedPhysicalRegisterModel,
    name: &'static str,
) -> Result<&'model register_model::RegisterView, WholeFunctionExitContractError> {
    physical.model().view_named(name).ok_or(
        WholeFunctionExitContractError::MissingArchitecturalView(name),
    )
}

pub(super) type UniqueLayoutRows<'a> = Vec<(
    (MachineId, SelectedInstructionId),
    (
        &'a machine_code::ResolvedSelectedBlockLayout,
        &'a ResolvedSelectedFormRow,
    ),
)>;

// Reordering two blocks can break instruction order without introducing
// any duplicate identities. Prove uniqueness within each function before
// falling back to sorting every row in the program. Never size scratch by a
// sparse ID: a function whose IDs exceed its row count sorts its own IDs.
pub(super) fn layout_rows_proven_unique(layout: &ResolvedMachineLayout) -> bool {
    let functions = layout.functions();
    if !functions
        .windows(2)
        .all(|pair| pair[0].machine < pair[1].machine)
    {
        return false;
    }
    let unique = |function: &machine_code::ResolvedSelectedFunctionLayout| {
        let identities = || {
            function
                .blocks
                .iter()
                .flat_map(|block| block.instructions.iter().map(|row| row.instruction))
        };
        if identities().is_sorted_by(|left, right| left < right) {
            return true;
        }
        let count: usize = function
            .blocks
            .iter()
            .map(|block| block.instructions.len())
            .sum();
        if identities().any(|identity| identity.0 as usize >= count) {
            let mut sorted: Vec<_> = identities().collect();
            sorted.sort_unstable();
            return sorted.is_sorted_by(|left, right| left < right);
        }
        let mut seen = vec![false; count];
        identities().all(|identity| !std::mem::replace(&mut seen[identity.0 as usize], true))
    };
    functions.iter().all(unique)
}

pub(super) fn unique_layout_rows(
    layout: &ResolvedMachineLayout,
) -> Result<UniqueLayoutRows<'_>, WholeFunctionExitContractError> {
    use WholeFunctionExitContractError::DuplicateInstruction;
    let total: usize = layout
        .functions()
        .iter()
        .flat_map(|f| &f.blocks)
        .map(|b| b.instructions.len())
        .sum();
    let mut rows = Vec::with_capacity(total);
    for function in layout.functions() {
        for block in &function.blocks {
            for row in &block.instructions {
                rows.push(((function.machine, row.instruction), (block, row)));
            }
        }
    }
    if rows.len() > 1 {
        if !rows.is_sorted_by_key(|&(key, _)| key) {
            rows.sort_unstable_by_key(|&(key, _)| key);
        }
        if let Some(dup) = rows.windows(2).find(|pair| pair[0].0 == pair[1].0) {
            return Err(DuplicateInstruction(dup[0].0.1));
        }
    }
    Ok(rows)
}

pub(super) fn transformed_implicit_writes_any(
    encoding: &ExitInstructionEncoding,
    units: &UnitSet,
    encoded: &machine_code::SelectedFormEncodedRowStore,
) -> bool {
    encoded
        .footprint(encoding.footprint)
        .is_some_and(|footprint| {
            footprint
                .implicit_defs
                .iter()
                .chain(&footprint.implicit_clobbers)
                .any(|unit| units.contains(unit))
        })
}

pub(super) fn validate_current_non_return(
    instruction: SelectedInstructionId,
    obligation: &Result<NonReturnRequirements, WholeFunctionExitContractError>,
    encoding: &ExitInstructionEncoding,
    layout: &ResolvedSelectedFormRow,
    encoded: &machine_code::SelectedFormEncodedRowStore,
) -> Result<(), WholeFunctionExitContractError> {
    use WholeFunctionExitContractError::{
        InstructionRosterMismatch, NonReturnControlEffect, NonReturnMemoryEffect,
        NonReturnStackEffect,
    };
    let expected = obligation.as_ref().map_err(Clone::clone)?;
    let expected_effects = expected
        .effects
        .encoded(encoded)
        .ok_or(InstructionRosterMismatch(instruction))?;
    let expected_control = expected_effects.control;
    let branch_terminator = matches!(
        expected_control,
        MachineEncodedControlEffect::ConditionalRelativeBranchV1
            | MachineEncodedControlEffect::UnconditionalRelativeBranchV1
    );
    let effects = match encoding.decoded(encoded) {
        Some((bytes, footprint)) => {
            let disposition_matches = match encoding.disposition {
                ExitInstructionDisposition::Retained => bytes == layout.bytes,
                ExitInstructionDisposition::Elided => layout.bytes.is_empty(),
                ExitInstructionDisposition::FusedBranch => false,
            };
            if branch_terminator || !disposition_matches || layout.branch.is_some() {
                return Err(InstructionRosterMismatch(instruction));
            }
            &footprint.encoded
        }
        None => {
            if !branch_terminator {
                return Err(InstructionRosterMismatch(instruction));
            }
            layout
                .branch
                .as_ref()
                .map(|branch| match branch.as_ref() {
                    machine_code::ResolvedBranchEvidence::Conditional(branch) => {
                        &branch.decoded_effects
                    }
                    machine_code::ResolvedBranchEvidence::Jump(branch) => &branch.decoded_effects,
                })
                .ok_or(InstructionRosterMismatch(instruction))?
        }
    };
    if !std::ptr::eq(effects, expected_effects) {
        if effects.stack != expected_effects.stack {
            return Err(NonReturnStackEffect(instruction));
        }
        if effects.memory != expected_effects.memory {
            return Err(NonReturnMemoryEffect(instruction));
        }
        if effects.control != expected_control {
            return Err(NonReturnControlEffect(instruction));
        }
        if effects != expected_effects {
            return Err(InstructionRosterMismatch(instruction));
        }
    }
    if encoding.address != expected.address
        && encoded.address(encoding.address) != encoded.address(expected.address)
    {
        return Err(NonReturnMemoryEffect(instruction));
    }
    Ok(())
}

pub(super) fn validate_return(
    target: NativeTarget,
    stack_pointer: RegisterViewId,
    link_register: Option<RegisterViewId>,
    block: SelectedBlockId,
    psi_return_edge: EdgeId,
    selected: &ExitSourceRequirements,
    machine: &ExitRowRequirements,
    encoding: &ExitInstructionEncoding,
    layout: &ResolvedSelectedFormRow,
    layout_block_end: u64,
    encoded: &machine_code::SelectedFormEncodedRowStore,
) -> Result<WholeFunctionReturnEvidence, WholeFunctionExitContractError> {
    use WholeFunctionExitContractError::{
        OffsetOverflow, ReturnEffectsMismatch, ReturnEncodingMismatch, ReturnPlacementMismatch,
    };
    let value = selected.returned()?.clone();
    let (bytes, effects): (&[u8], &MachineEncodedEffects) =
        match (&encoding.form, encoding.decoded(encoded)) {
            (ExitInstructionForm::Encoded, Some((bytes, footprint))) => (bytes, &footprint.encoded),
            _ => {
                return Err(ReturnEncodingMismatch(selected.id));
            }
        };
    if bytes != layout.bytes || layout.branch.is_some() || effects != &machine.alternative.encoded {
        return Err(ReturnEncodingMismatch(selected.id));
    }
    let end = layout
        .offset
        .checked_add(u64::try_from(layout.bytes.len()).map_err(|_| OffsetOverflow)?)
        .ok_or(OffsetOverflow)?;
    if end != layout_block_end {
        return Err(ReturnPlacementMismatch(selected.id));
    }
    let mechanism = match target.architecture {
        Architecture::X86_64 => {
            // `0xc3` is x86-64 near `ret`, which pops the 8-byte return address from `rsp`.
            if effects.memory
                != (MachineEncodedMemoryEffect::ReadActivationStackV1 {
                    stack_pointer,
                    byte_count: 8,
                })
                || effects.stack
                    != (MachineEncodedStackEffect::PopBytesV1 {
                        stack_pointer,
                        byte_count: 8,
                    })
                || effects.control != MachineEncodedControlEffect::ReturnFromActivationStackV1
                || bytes != [0xc3]
            {
                return Err(ReturnEffectsMismatch(selected.id));
            }
            WholeFunctionReturnMechanism::X86ActivationStackReturnV1 {
                stack_pointer,
                read_bytes: 8,
                pop_bytes: 8,
            }
        }
        Architecture::Aarch64 => {
            let link_register = link_register.ok_or(ReturnEffectsMismatch(selected.id))?;
            // `0xd65f03c0` (`[0xc0, 0x03, 0x5f, 0xd6]` LE) is AArch64 `ret x30`.
            if effects.memory != MachineEncodedMemoryEffect::NoneV1
                || effects.stack != MachineEncodedStackEffect::UnchangedV1
                || effects.control
                    != (MachineEncodedControlEffect::ReturnIndirectRegisterV1 {
                        target: link_register,
                    })
                || bytes != [0xc0, 0x03, 0x5f, 0xd6]
            {
                return Err(ReturnEffectsMismatch(selected.id));
            }
            WholeFunctionReturnMechanism::Aarch64LinkRegisterReturnV1 {
                stack_pointer,
                link_register,
            }
        }
        Architecture::Riscv64
        | Architecture::Alpha
        | Architecture::Wasm32
        | Architecture::Wasm64 => {
            return Err(ReturnEffectsMismatch(selected.id));
        }
    };
    if effects.trap != MachineEncodedTrapBehavior::MayArchitecturalFaultV1 {
        return Err(ReturnEffectsMismatch(selected.id));
    }
    Ok(WholeFunctionReturnEvidence {
        block,
        psi_return_edge,
        instruction: selected.id,
        offset: layout.offset,
        bytes: layout.bytes.to_vec(),
        value,
        trap: effects.trap,
        mechanism,
    })
}
