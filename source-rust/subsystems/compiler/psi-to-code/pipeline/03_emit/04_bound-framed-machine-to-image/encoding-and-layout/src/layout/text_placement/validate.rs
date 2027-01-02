// Independently verifies placed text-section spans, patched internal calls, foreign/image-address relocations, NOP padding, and unchanged bytes for `text_placement`.

use super::*;

pub(super) fn check_placed_section(
    fragments: &FunctionFragmentEmissionPlan,
    section: &RelocationFreeTextSectionPlacement,
    tail_call_trampoline_bypass: bool,
) -> Result<(), RelocationFreeTextSectionPlacementError> {
    let count = fragments.functions.len();
    let (section_alignment, insn_alignment) = match fragments.target.architecture {
        Architecture::X86_64 => (X86_64_FUNCTION_ALIGNMENT, 1_u64),
        Architecture::Aarch64 => (4_u64, 4_u64),
        Architecture::Riscv64
        | Architecture::Alpha
        | Architecture::Wasm32
        | Architecture::Wasm64 => {
            return Err(RelocationFreeTextSectionPlacementError::ArtifactMismatch);
        }
    };
    if section.psi != fragments.psi
        || section.work_schedule != fragments.work_schedule
        || section.selected != fragments.selected
        || section.target != fragments.target
        || section.semantic_entry != fragments.entry
        || section.functions.len() != count
        || section.policy != TextSectionPlacementPolicy::DenseValidatedFragmentOrderNoPaddingV1
        || section.relocation_requirements != expected_requirements(fragments)
        || section.section_alignment != section_alignment
        || section.byte_count != section.bytes.len() as u64
    {
        return Err(RelocationFreeTextSectionPlacementError::ArtifactMismatch);
    }
    let mut offsets = MachineOffsetTable::new(fragments.functions.len())?;
    let mut extent = 0;
    for function in &fragments.functions {
        record_source_function(
            &mut offsets,
            &mut extent,
            function.machine,
            function.byte_count,
            &function.bytes,
            fragments.target.architecture,
            section_alignment,
            insn_alignment,
        )?;
    }

    let entry = offsets
        .get(fragments.entry)
        .ok_or(RelocationFreeTextSectionPlacementError::MissingSemanticEntry(fragments.entry))?;
    if section.semantic_entry_offset != entry || section.byte_count != extent {
        return Err(RelocationFreeTextSectionPlacementError::ArtifactMismatch);
    }
    check_placed_functions(
        fragments,
        section,
        &offsets,
        insn_alignment,
        tail_call_trampoline_bypass,
    )
}

pub(super) fn placed_call_state(
    state: FunctionFragmentNormalizedForeignCallFixupState,
) -> NormalizedForeignCallResolutionState {
    match state {
        FunctionFragmentNormalizedForeignCallFixupState::UnresolvedImportFieldV1 => {
            NormalizedForeignCallResolutionState::UnresolvedImportFieldV1
        }
        FunctionFragmentNormalizedForeignCallFixupState::UnresolvedFixedActivationFieldV1 => {
            NormalizedForeignCallResolutionState::UnresolvedFixedActivationFieldV1
        }
    }
}

fn expected_requirements(
    fragments: &FunctionFragmentEmissionPlan,
) -> TextSectionRelocationRequirements {
    let mut has_foreign = false;
    for row in fragments.instructions() {
        if row.image_address_fixup.is_some() {
            return TextSectionRelocationRequirements::UnresolvedObjectSymbolFieldsV1;
        }
        if let Some(fixup) = &row.normalized_foreign_call_fixup {
            if fixup.state
                == FunctionFragmentNormalizedForeignCallFixupState::UnresolvedFixedActivationFieldV1
            {
                return TextSectionRelocationRequirements::UnresolvedObjectSymbolFieldsV1;
            }
            has_foreign = true;
        }
    }
    if has_foreign {
        TextSectionRelocationRequirements::UnresolvedNormalizedForeignImportFieldsV1
    } else {
        TextSectionRelocationRequirements::ProvenNoneForFullyResolvedInternalControlV1
    }
}

fn record_source_function(
    offsets: &mut MachineOffsetTable,
    extent: &mut u64,
    machine: MachineId,
    count: u64,
    bytes: &[u8],
    architecture: Architecture,
    section_alignment: u64,
    insn_alignment: u64,
) -> Result<(), RelocationFreeTextSectionPlacementError> {
    if !offsets.insert(machine, *extent) {
        return Err(RelocationFreeTextSectionPlacementError::DuplicateFunction(
            machine,
        ));
    }
    if count != bytes.len() as u64 {
        return Err(RelocationFreeTextSectionPlacementError::SourceShapeMismatch);
    }
    if !extent.is_multiple_of(section_alignment) || !count.is_multiple_of(insn_alignment) {
        return Err(RelocationFreeTextSectionPlacementError::MisalignedAarch64Span);
    }
    let padded_count = padded_function_byte_count(architecture, count)?;
    *extent = checked_add(*extent, padded_count)?;
    Ok(())
}

fn check_placed_functions(
    fragments: &FunctionFragmentEmissionPlan,
    section: &RelocationFreeTextSectionPlacement,
    offsets: &MachineOffsetTable,
    alignment: u64,
    tail_call_trampoline_bypass: bool,
) -> Result<(), RelocationFreeTextSectionPlacementError> {
    let mut resolutions = section.resolved_internal_machine_calls.iter();
    let mut foreign = section.unresolved_normalized_foreign_calls.iter();
    let mut addresses = section.unresolved_image_addresses.iter();
    let trampolines = if tail_call_trampoline_bypass {
        direct_tail_call_trampolines(fragments, offsets)
    } else {
        Vec::new()
    };
    let mut patches = Vec::new();
    for (index, (source, placed)) in fragments
        .functions
        .iter()
        .zip(&section.functions)
        .enumerate()
    {
        let offset = offsets
            .get(source.machine)
            .ok_or(RelocationFreeTextSectionPlacementError::ArtifactMismatch)?;
        let padded_byte_count =
            padded_function_byte_count(fragments.target.architecture, source.byte_count)?;
        check_function_span(placed, index, source.machine, offset, padded_byte_count)?;
        if placed.blocks.len() != source.blocks.len() {
            return Err(RelocationFreeTextSectionPlacementError::ArtifactMismatch);
        }
        let candidate_bytes = slice_bytes(&section.bytes, offset, source.byte_count)?;
        patches.clear();
        for (source_block, placed_block) in source.blocks.iter().zip(&placed.blocks) {
            check_block_span(
                placed_block,
                source_block.block,
                source_block.offset,
                offset,
                source_block.byte_count,
                source.byte_count,
                alignment,
            )?;
            if placed_block.instructions.len() != source_block.instructions.len() {
                return Err(RelocationFreeTextSectionPlacementError::ArtifactMismatch);
            }
            for (source_row, access_row) in source_block
                .instructions
                .iter()
                .zip(&placed_block.instructions)
            {
                check_instruction_span(
                    access_row,
                    source_row.instruction,
                    source_row.alternative,
                    source_row.offset,
                    offset,
                    source_row.bytes.len() as u64,
                    source.byte_count,
                    alignment,
                )?;
                if let Some(fixup) = source_row.internal_machine_fixup() {
                    if fixup.opcode_function_offset != source_row.offset
                        || slice_bytes(
                            &source.bytes,
                            source_row.offset,
                            source_row.bytes.len() as u64,
                        )? != source_row.bytes
                        || (fragments.target.architecture == Architecture::X86_64
                            && source_row.bytes != [0xe8, 0, 0, 0, 0]
                            && source_row.bytes != [0xe9, 0, 0, 0, 0])
                    {
                        return Err(RelocationFreeTextSectionPlacementError::SourceShapeMismatch);
                    }
                    let (callee, owner) = match source_row.control {
                        FunctionFragmentControlProvenance::InternalCall {
                            target: selected_instructions::SelectedCallTarget::Machine(callee),
                            owner,
                        }
                        | FunctionFragmentControlProvenance::TailCall {
                            target: selected_instructions::SelectedCallTarget::Machine(callee),
                            owner,
                            ..
                        } => (callee, owner),
                        FunctionFragmentControlProvenance::EliminateEmpty { .. }
                        | FunctionFragmentControlProvenance::OperationTrap { .. }
                        | FunctionFragmentControlProvenance::Crash { .. }
                        | FunctionFragmentControlProvenance::PrivilegeExit { .. }
                        | FunctionFragmentControlProvenance::HostedExitProcess { .. }
                        | FunctionFragmentControlProvenance::None
                        | FunctionFragmentControlProvenance::Jump { .. }
                        | FunctionFragmentControlProvenance::InternalCall { .. }
                        | FunctionFragmentControlProvenance::TailCall { .. }
                        | FunctionFragmentControlProvenance::NormalizedForeignCall { .. }
                        | FunctionFragmentControlProvenance::ConditionalBranch { .. }
                        | FunctionFragmentControlProvenance::Return { .. } => {
                            return Err(
                                RelocationFreeTextSectionPlacementError::SourceShapeMismatch,
                            );
                        }
                    };
                    if source_row.bytes.is_empty()
                        && (!matches!(
                            source_row.control,
                            FunctionFragmentControlProvenance::TailCall { .. }
                        ) || fragments.functions.get(index + 1).map(|next| next.machine)
                            != Some(callee))
                    {
                        return Err(RelocationFreeTextSectionPlacementError::SourceShapeMismatch);
                    }
                    match owner {
                        target_vocabulary::CallSiteOwner::Operation(operation)
                            if source_row
                                .provenance
                                .operations_slice()
                                .contains(&operation) => {}
                        target_vocabulary::CallSiteOwner::InvokeNoNormal(edge) => {
                            validate_invocation_site(
                                semantic_vocabulary::InvocationSite::InvokeNoNormal(edge),
                                source_row.provenance.operations_slice(),
                                source_row.provenance.edges_slice(),
                            )?;
                        }
                        target_vocabulary::CallSiteOwner::ExternalCompletion(edge) => {
                            validate_invocation_site(
                                semantic_vocabulary::InvocationSite::ExternalCompletion(edge),
                                source_row.provenance.operations_slice(),
                                source_row.provenance.edges_slice(),
                            )?;
                        }
                        target_vocabulary::CallSiteOwner::Installation { operation, .. }
                            if source_row
                                .provenance
                                .operations_slice()
                                .contains(&operation) => {}
                        target_vocabulary::CallSiteOwner::CleanupAction { edge, .. }
                            if source_row.provenance.edges_slice().contains(&edge) => {}
                        target_vocabulary::CallSiteOwner::Operation(_)
                        | target_vocabulary::CallSiteOwner::CleanupAction { .. }
                        | target_vocabulary::CallSiteOwner::Installation { .. } => {
                            return Err(
                                RelocationFreeTextSectionPlacementError::SourceShapeMismatch,
                            );
                        }
                    }
                    let candidate = resolutions
                        .next()
                        .ok_or(RelocationFreeTextSectionPlacementError::ArtifactMismatch)?;
                    patches.push(check_internal_call(
                        Call {
                            caller: source.machine,
                            block: source_block.block,
                            instruction: source_row.instruction,
                            owner,
                            callee,
                            offset: source_row.offset,
                            bytes: &source_row.bytes,
                            fixup,
                        },
                        fragments.target.architecture,
                        offset,
                        offsets,
                        &trampolines,
                        candidate_bytes,
                        candidate,
                    )?);
                }
                if let Some(fixup) = source_row.normalized_foreign_call_fixup() {
                    let opcode_relative = fixup
                        .opcode_function_offset
                        .checked_sub(source_row.offset)
                        .ok_or(RelocationFreeTextSectionPlacementError::SourceShapeMismatch)?;
                    let mut group_cursor = source_row.offset;
                    for callback in &fixup.callbacks {
                        if callback.code_function_offset != group_cursor {
                            return Err(
                                RelocationFreeTextSectionPlacementError::SourceShapeMismatch,
                            );
                        }
                        group_cursor = checked_add(group_cursor, callback.code_byte_count)?;
                    }
                    if fragments.target.architecture == Architecture::Aarch64 {
                        let callback_end = group_cursor
                            .checked_sub(source_row.offset)
                            .ok_or(RelocationFreeTextSectionPlacementError::SourceShapeMismatch)?;
                        let bl_bytes = 0x9400_0000_u32.to_le_bytes();
                        let valid_unwrapped = group_cursor == fixup.opcode_function_offset
                            && opcode_relative.checked_add(4)
                                == Some(source_row.bytes.len() as u64)
                            && slice_bytes(&source_row.bytes, opcode_relative, 4)? == bl_bytes;
                        let valid_dit_wrapped =
                            if !valid_unwrapped && fixup.opcode_function_offset > group_cursor {
                                let cb_end = usize::try_from(callback_end).map_err(|_| {
                                    RelocationFreeTextSectionPlacementError::OffsetOverflow
                                })?;
                                let bl_start = usize::try_from(opcode_relative).map_err(|_| {
                                    RelocationFreeTextSectionPlacementError::OffsetOverflow
                                })?;
                                let bl_end = bl_start.checked_add(4).ok_or(
                                    RelocationFreeTextSectionPlacementError::OffsetOverflow,
                                )?;
                                source_row.bytes.get(bl_start..bl_end) == Some(&bl_bytes[..])
                                && source_row
                                    .bytes
                                    .get(cb_end..bl_start)
                                    .zip(source_row.bytes.get(bl_end..))
                                    .is_some_and(|(restore, reenter)| {
                                        target_aarch64::inspection::timing_control_call_wrap_slot(
                                            restore, reenter,
                                        )
                                        .is_some()
                                    })
                            } else {
                                false
                            };
                        if slice_bytes(
                            &source.bytes,
                            source_row.offset,
                            source_row.bytes.len() as u64,
                        )? != source_row.bytes
                            || (!valid_unwrapped && !valid_dit_wrapped)
                        {
                            return Err(
                                RelocationFreeTextSectionPlacementError::SourceShapeMismatch,
                            );
                        }
                    } else {
                        if group_cursor != fixup.opcode_function_offset {
                            return Err(
                                RelocationFreeTextSectionPlacementError::SourceShapeMismatch,
                            );
                        }
                        let call_byte_count = source_row
                            .bytes
                            .len()
                            .checked_sub(opcode_relative as usize)
                            .map(|count| count as u64)
                            .ok_or(RelocationFreeTextSectionPlacementError::SourceShapeMismatch)?;
                        if slice_bytes(
                            &source.bytes,
                            source_row.offset,
                            source_row.bytes.len() as u64,
                        )? != source_row.bytes
                            || (fragments.target.architecture == Architecture::X86_64
                                && (call_byte_count != 5
                                    || slice_bytes(&source_row.bytes, opcode_relative, 5)?
                                        != [0xe8, 0, 0, 0, 0]))
                        {
                            return Err(
                                RelocationFreeTextSectionPlacementError::SourceShapeMismatch,
                            );
                        }
                    }
                    let FunctionFragmentControlProvenance::NormalizedForeignCall {
                        invocation_site,
                        boundary,
                        ordinal,
                    } = source_row.control
                    else {
                        return Err(RelocationFreeTextSectionPlacementError::SourceShapeMismatch);
                    };
                    if boundary != fixup.boundary || ordinal != fixup.ordinal {
                        return Err(RelocationFreeTextSectionPlacementError::SourceShapeMismatch);
                    }
                    validate_invocation_site(
                        invocation_site,
                        source_row.provenance.operations_slice(),
                        source_row.provenance.edges_slice(),
                    )?;
                    let candidate = foreign
                        .next()
                        .ok_or(RelocationFreeTextSectionPlacementError::ArtifactMismatch)?;
                    check_foreign_call(
                        ForeignCall {
                            caller: source.machine,
                            block: source_block.block,
                            instruction: source_row.instruction,
                            invocation_site,
                            offset: source_row.offset,
                            bytes: &source_row.bytes,
                            fixup,
                        },
                        fragments.target.architecture,
                        offset,
                        candidate_bytes,
                        candidate,
                    )?;
                }
                if let Some(fixup) = source_row.image_address_fixup() {
                    let candidate = addresses
                        .next()
                        .ok_or(RelocationFreeTextSectionPlacementError::ArtifactMismatch)?;
                    let expected = machine_code::PlacedImageAddress {
                        machine: source.machine,
                        block: source_block.block,
                        instruction: source_row.instruction,
                        reference: fixup.reference,
                        operation: image_address_operation(
                            fixup.reference,
                            source_row.provenance.operations_slice(),
                        )
                        .ok_or(RelocationFreeTextSectionPlacementError::ArtifactMismatch)?,
                        instruction_function_offset: source_row.offset,
                        instruction_section_offset: checked_add(offset, source_row.offset)?,
                        instruction_byte_count: source_row.bytes.len() as u64,
                        fields: fixup
                            .fields
                            .shifted(offset)
                            .ok_or(RelocationFreeTextSectionPlacementError::OffsetOverflow)?,
                    };
                    if *candidate != expected {
                        return Err(RelocationFreeTextSectionPlacementError::ArtifactMismatch);
                    }
                }
            }
        }
        unchanged_bytes(&source.bytes, candidate_bytes, &mut patches)?;
        if padded_byte_count > source.byte_count {
            let pad_len = usize::try_from(padded_byte_count - source.byte_count)
                .map_err(|_| RelocationFreeTextSectionPlacementError::OffsetOverflow)?;
            let pad_offset = checked_add(offset, source.byte_count)?;
            let actual_pad = slice_bytes(&section.bytes, pad_offset, pad_len as u64)?;
            if !matches_x86_64_nop_padding(actual_pad) {
                return Err(RelocationFreeTextSectionPlacementError::ArtifactMismatch);
            }
        }
    }

    if resolutions.next().is_some() || foreign.next().is_some() || addresses.next().is_some() {
        return Err(RelocationFreeTextSectionPlacementError::ArtifactMismatch);
    }
    Ok(())
}

struct Call<'a> {
    pub(super) caller: MachineId,
    pub(super) block: SelectedBlockId,
    pub(super) instruction: SelectedInstructionId,
    owner: target_vocabulary::CallSiteOwner,
    callee: MachineId,
    offset: u64,
    bytes: &'a [u8],
    fixup: FunctionFragmentInternalMachineFixup,
}

fn check_internal_call(
    call: Call<'_>,
    architecture: Architecture,
    section_offset: u64,
    offsets: &MachineOffsetTable,
    trampolines: &[(MachineId, MachineId)],
    candidate_bytes: &[u8],
    row: &PlacedInternalMachineCallResolution,
) -> Result<(u64, u64), RelocationFreeTextSectionPlacementError> {
    let fixup = call.fixup;
    let callee_offset = if trampolines.is_empty() || call.bytes.is_empty() {
        offsets.get(call.callee).ok_or(
            RelocationFreeTextSectionPlacementError::MissingInternalMachineTarget(call.callee),
        )?
    } else {
        if !offsets.contains(call.callee) {
            return Err(
                RelocationFreeTextSectionPlacementError::MissingInternalMachineTarget(call.callee),
            );
        }
        let effective_callee = resolve_trampoline_target(trampolines, call.callee);
        offsets.get(effective_callee).ok_or(
            RelocationFreeTextSectionPlacementError::MissingInternalMachineTarget(effective_callee),
        )?
    };
    let field_width = if call.bytes.is_empty() { 0 } else { 4 };
    if fixup.state != FunctionFragmentInternalMachineFixupState::UnresolvedZeroFieldV1
        || fixup.addend != 0
        || fixup.callee != call.callee
        || fixup.patch_byte_width != field_width
    {
        return Err(RelocationFreeTextSectionPlacementError::SourceShapeMismatch);
    }
    let opcode_relative = fixup
        .opcode_function_offset
        .checked_sub(call.offset)
        .ok_or(RelocationFreeTextSectionPlacementError::SourceShapeMismatch)?;
    let patch_relative = fixup
        .patch_function_offset
        .checked_sub(call.offset)
        .ok_or(RelocationFreeTextSectionPlacementError::SourceShapeMismatch)?;
    let field = || {
        slice_bytes(candidate_bytes, fixup.patch_function_offset, 4)?
            .try_into()
            .map_err(|_| RelocationFreeTextSectionPlacementError::ArtifactMismatch)
    };
    let (kind, displacement) = match (architecture, fixup.kind) {
        (
            Architecture::X86_64,
            kind @ (SelectedFormInternalMachineFixupKind::X86Relative32FromNextInstructionToInternalMachineV1
            | SelectedFormInternalMachineFixupKind::X86JumpRelative32FromNextInstructionToInternalMachineV1),
        ) => {
            let expected_opcode = match kind {
                SelectedFormInternalMachineFixupKind::X86Relative32FromNextInstructionToInternalMachineV1 => 0xe8,
                SelectedFormInternalMachineFixupKind::X86JumpRelative32FromNextInstructionToInternalMachineV1 => 0xe9,
                SelectedFormInternalMachineFixupKind::Aarch64BranchLinkImmediate26FromInstructionToInternalMachineV1 | SelectedFormInternalMachineFixupKind::Aarch64BranchImmediate26FromInstructionToInternalMachineV1 => unreachable!(),
            };
            if fixup.patch_function_offset != checked_add(fixup.opcode_function_offset, 1)?
                || fixup.reference_function_offset != checked_add(fixup.opcode_function_offset, 5)?
                || slice_bytes(call.bytes, opcode_relative, 1)? != [expected_opcode]
                || slice_bytes(call.bytes, patch_relative, 4)? != [0, 0, 0, 0]
            {
                return Err(RelocationFreeTextSectionPlacementError::SourceShapeMismatch);
            }
            if slice_bytes(candidate_bytes, fixup.opcode_function_offset, 1)? != [expected_opcode] {
                return Err(RelocationFreeTextSectionPlacementError::ArtifactMismatch);
            }
            (kind, i32::from_le_bytes(field()?))
        }
        (
            Architecture::Aarch64,
            kind @ SelectedFormInternalMachineFixupKind::Aarch64BranchImmediate26FromInstructionToInternalMachineV1,
        ) if call.bytes.is_empty() => {
            // No field exists to decode. Verify the actual fallthrough address
            // against the resolved callee, including the final function extent.
            if call.offset == 0
                || call.offset != candidate_bytes.len() as u64
                || opcode_relative != 0
                || patch_relative != 0
                || fixup.reference_function_offset != call.offset
                || checked_add(section_offset, call.offset)? != callee_offset
            {
                return Err(RelocationFreeTextSectionPlacementError::ArtifactMismatch);
            }
            (kind, 0)
        }
        (
            Architecture::Aarch64,
            kind @ (SelectedFormInternalMachineFixupKind::Aarch64BranchLinkImmediate26FromInstructionToInternalMachineV1
            | SelectedFormInternalMachineFixupKind::Aarch64BranchImmediate26FromInstructionToInternalMachineV1),
        ) => {
            let opcode_word = match kind {
                SelectedFormInternalMachineFixupKind::Aarch64BranchLinkImmediate26FromInstructionToInternalMachineV1 => 0x9400_0000_u32,
                SelectedFormInternalMachineFixupKind::Aarch64BranchImmediate26FromInstructionToInternalMachineV1 => 0x1400_0000_u32,
                SelectedFormInternalMachineFixupKind::X86Relative32FromNextInstructionToInternalMachineV1 | SelectedFormInternalMachineFixupKind::X86JumpRelative32FromNextInstructionToInternalMachineV1 => unreachable!(),
            };
            if fixup.opcode_function_offset != call.offset
                || fixup.patch_function_offset != call.offset
                || fixup.reference_function_offset != call.offset
                || call.bytes != opcode_word.to_le_bytes()
            {
                return Err(RelocationFreeTextSectionPlacementError::SourceShapeMismatch);
            }
            let instruction = u32::from_le_bytes(field()?);
            if instruction & 0xfc00_0000 != opcode_word {
                return Err(RelocationFreeTextSectionPlacementError::ArtifactMismatch);
            }
            let signed_words = ((instruction & 0x03ff_ffff) << 6) as i32 >> 6;
            (kind, signed_words * 4)
        }
        _ => return Err(RelocationFreeTextSectionPlacementError::SourceShapeMismatch),
    };
    let reference = checked_add(section_offset, fixup.reference_function_offset)?;
    if i128::from(reference) + i128::from(displacement) != i128::from(callee_offset)
        || row.kind != kind
        || row.state != InternalMachineCallResolutionState::ResolvedInSectionV1
        || row.caller != call.caller
        || row.block != call.block
        || row.instruction != call.instruction
        || row.owner != call.owner
        || row.callee != call.callee
        || row.call_function_offset != call.offset
        || row.call_section_offset != checked_add(section_offset, call.offset)?
        || row.call_byte_count != call.bytes.len() as u64
        || row.opcode_function_offset != fixup.opcode_function_offset
        || row.opcode_section_offset != checked_add(section_offset, fixup.opcode_function_offset)?
        || row.field_function_offset != fixup.patch_function_offset
        || row.field_section_offset != checked_add(section_offset, fixup.patch_function_offset)?
        || row.next_instruction_function_offset != fixup.reference_function_offset
        || row.next_instruction_section_offset != reference
        || row.callee_section_offset != callee_offset
        || row.field_byte_width != field_width
        || row.addend != 0
        || row.displacement != displacement
    {
        return Err(RelocationFreeTextSectionPlacementError::ArtifactMismatch);
    }
    Ok((
        fixup.patch_function_offset,
        checked_add(fixup.patch_function_offset, u64::from(field_width))?,
    ))
}

pub(super) struct ForeignCall<'a> {
    pub(super) caller: MachineId,
    pub(super) block: SelectedBlockId,
    pub(super) instruction: SelectedInstructionId,
    pub(super) invocation_site: semantic_vocabulary::InvocationSite,
    pub(super) offset: u64,
    pub(super) bytes: &'a [u8],
    pub(super) fixup: &'a FunctionFragmentNormalizedForeignCallFixup,
}

fn callback_matches_fragment(
    source: &machine_code::FunctionFragmentCallbackMaterialization,
    placed: &machine_code::PlacedCallbackAddressMaterialization,
    section_start: u64,
) -> bool {
    use machine_code::{
        FunctionFragmentCallbackMaterializationEncoding as Fragment,
        PlacedCallbackAddressEncoding as Placed,
    };
    let matches_offset = |expected: u64, function: u64, section: u64| {
        function == expected && section.checked_sub(section_start) == Some(expected)
    };
    if placed.destination != source.destination
        || placed.code_byte_count != source.code_byte_count
        || !matches_offset(
            source.code_function_offset,
            placed.code_function_offset,
            placed.code_section_offset,
        )
    {
        return false;
    }
    match (source.encoding, placed.encoding) {
        (
            Fragment::X86_64Relative32 {
                patch_function_offset,
            },
            Placed::X86_64Relative32 {
                relocation_function_offset,
                relocation_section_offset,
            },
        ) => matches_offset(
            patch_function_offset,
            relocation_function_offset,
            relocation_section_offset,
        ),
        (
            Fragment::Aarch64PageAddress {
                page_patch_function_offset,
                page_offset_patch_function_offset,
            },
            Placed::Aarch64PageAddress {
                page_relocation_function_offset,
                page_relocation_section_offset,
                page_offset_relocation_function_offset,
                page_offset_relocation_section_offset,
            },
        ) => {
            matches_offset(
                page_patch_function_offset,
                page_relocation_function_offset,
                page_relocation_section_offset,
            ) && matches_offset(
                page_offset_patch_function_offset,
                page_offset_relocation_function_offset,
                page_offset_relocation_section_offset,
            )
        }
        _ => false,
    }
}

pub(super) fn check_foreign_call(
    call: ForeignCall<'_>,
    architecture: Architecture,
    section_offset: u64,
    candidate_bytes: &[u8],
    row: &PlacedNormalizedForeignCallResolution,
) -> Result<(), RelocationFreeTextSectionPlacementError> {
    let fixup = call.fixup;
    if (call.invocation_site.operation().is_none() && !fixup.callbacks.is_empty())
        || (fixup.state
            == FunctionFragmentNormalizedForeignCallFixupState::UnresolvedFixedActivationFieldV1
            && !fixup.callbacks.is_empty())
        || fixup.addend != 0
        || fixup.patch_byte_width != 4
    {
        return Err(RelocationFreeTextSectionPlacementError::SourceShapeMismatch);
    }
    let opcode_relative = fixup
        .opcode_function_offset
        .checked_sub(call.offset)
        .ok_or(RelocationFreeTextSectionPlacementError::SourceShapeMismatch)?;
    let patch_relative = fixup
        .patch_function_offset
        .checked_sub(call.offset)
        .ok_or(RelocationFreeTextSectionPlacementError::SourceShapeMismatch)?;
    let field = slice_bytes(candidate_bytes, fixup.patch_function_offset, 4)?;
    let kind = match (architecture, fixup.kind) {
        (
            Architecture::X86_64,
            SelectedFormNormalizedForeignCallFixupKind::X86Relative32FromNextInstructionToNormalizedForeignImportV1,
        ) => {
            if fixup.patch_function_offset != checked_add(fixup.opcode_function_offset, 1)?
                || fixup.reference_function_offset != checked_add(fixup.opcode_function_offset, 5)?
                || opcode_relative.checked_add(5) != Some(call.bytes.len() as u64)
                || slice_bytes(call.bytes, opcode_relative, 1)? != [0xe8]
                || slice_bytes(call.bytes, patch_relative, 4)? != [0, 0, 0, 0]
            {
                return Err(RelocationFreeTextSectionPlacementError::SourceShapeMismatch);
            }
            if slice_bytes(candidate_bytes, fixup.opcode_function_offset, 1)? != [0xe8]
                || field != [0, 0, 0, 0]
            {
                return Err(RelocationFreeTextSectionPlacementError::ArtifactMismatch);
            }
            SelectedFormNormalizedForeignCallFixupKind::X86Relative32FromNextInstructionToNormalizedForeignImportV1
        }
        (
            Architecture::Aarch64,
            SelectedFormNormalizedForeignCallFixupKind::Aarch64BranchLinkImmediate26FromInstructionToNormalizedForeignImportV1,
        ) => {
            let bl_bytes = 0x9400_0000_u32.to_le_bytes();
            let valid_unwrapped = opcode_relative.checked_add(4) == Some(call.bytes.len() as u64)
                && slice_bytes(call.bytes, opcode_relative, 4)? == bl_bytes;
            let valid_dit_wrapped = if !valid_unwrapped {
                let cb_end = fixup.callbacks.iter().try_fold(0usize, |acc, callback| {
                    acc.checked_add(
                        usize::try_from(callback.code_byte_count)
                            .map_err(|_| RelocationFreeTextSectionPlacementError::OffsetOverflow)?,
                    )
                    .ok_or(RelocationFreeTextSectionPlacementError::OffsetOverflow)
                })?;
                let bl_start = usize::try_from(opcode_relative)
                    .map_err(|_| RelocationFreeTextSectionPlacementError::OffsetOverflow)?;
                let bl_end = bl_start
                    .checked_add(4)
                    .ok_or(RelocationFreeTextSectionPlacementError::OffsetOverflow)?;
                bl_start > cb_end
                    && call.bytes.get(bl_start..bl_end) == Some(&bl_bytes[..])
                    && call
                        .bytes
                        .get(cb_end..bl_start)
                        .zip(call.bytes.get(bl_end..))
                        .is_some_and(|(restore, reenter)| {
                            target_aarch64::inspection::timing_control_call_wrap_slot(
                                restore, reenter,
                            )
                            .is_some()
                        })
            } else {
                false
            };
            if fixup.patch_function_offset != fixup.opcode_function_offset
                || fixup.reference_function_offset != fixup.opcode_function_offset
                || (!valid_unwrapped && !valid_dit_wrapped)
            {
                return Err(RelocationFreeTextSectionPlacementError::SourceShapeMismatch);
            }
            if field != bl_bytes {
                return Err(RelocationFreeTextSectionPlacementError::ArtifactMismatch);
            }
            SelectedFormNormalizedForeignCallFixupKind::Aarch64BranchLinkImmediate26FromInstructionToNormalizedForeignImportV1
        }
        _ => return Err(RelocationFreeTextSectionPlacementError::SourceShapeMismatch),
    };
    let reference = checked_add(section_offset, fixup.reference_function_offset)?;
    if row.kind != kind
        || row.state != placed_call_state(fixup.state)
        || row.caller != call.caller
        || row.block != call.block
        || row.instruction != call.instruction
        || row.invocation_site != call.invocation_site
        || row.boundary != fixup.boundary
        || row.ordinal != fixup.ordinal
        || row.call_function_offset != call.offset
        || row.call_section_offset != checked_add(section_offset, call.offset)?
        || row.call_byte_count != call.bytes.len() as u64
        || row.opcode_function_offset != fixup.opcode_function_offset
        || row.opcode_section_offset != checked_add(section_offset, fixup.opcode_function_offset)?
        || row.field_function_offset != fixup.patch_function_offset
        || row.field_section_offset != checked_add(section_offset, fixup.patch_function_offset)?
        || row.next_instruction_function_offset != fixup.reference_function_offset
        || row.next_instruction_section_offset != reference
        || row.field_byte_width != 4
        || row.addend != 0
        || row.callback_materializations.len() != fixup.callbacks.len()
        || !fixup
            .callbacks
            .iter()
            .zip(&row.callback_materializations)
            .all(|(source, placed)| callback_matches_fragment(source, placed, section_offset))
    {
        return Err(RelocationFreeTextSectionPlacementError::ArtifactMismatch);
    }
    Ok(())
}

fn matches_x86_64_nop_padding(mut bytes: &[u8]) -> bool {
    const NOPS: [&[u8]; 9] = [
        &[0x90],
        &[0x66, 0x90],
        &[0x0f, 0x1f, 0x00],
        &[0x0f, 0x1f, 0x40, 0x00],
        &[0x0f, 0x1f, 0x44, 0x00, 0x00],
        &[0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00],
        &[0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00],
        &[0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00],
        &[0x66, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00],
    ];
    while !bytes.is_empty() {
        let step = bytes.len().min(NOPS.len());
        let (chunk, rest) = bytes.split_at(step);
        if chunk != NOPS[step - 1] {
            return false;
        }
        bytes = rest;
    }
    true
}

// Verifies every byte outside the patched internal-call ranges is identical to `source`.
fn unchanged_bytes(
    source: &[u8],
    candidate: &[u8],
    patches: &mut [(u64, u64)],
) -> Result<(), RelocationFreeTextSectionPlacementError> {
    if source.len() != candidate.len() {
        return Err(RelocationFreeTextSectionPlacementError::ArtifactMismatch);
    }
    if patches.is_empty() {
        return if source == candidate {
            Ok(())
        } else {
            Err(RelocationFreeTextSectionPlacementError::ArtifactMismatch)
        };
    }
    if patches.len() > 1 && !patches.is_sorted() {
        patches.sort_unstable();
    }
    let mut cursor = 0;
    for &(start, end) in patches.iter() {
        if start < cursor || end < start || end > source.len() as u64 {
            return Err(RelocationFreeTextSectionPlacementError::ArtifactMismatch);
        }
        if slice_bytes(source, cursor, start - cursor)?
            != slice_bytes(candidate, cursor, start - cursor)?
        {
            return Err(RelocationFreeTextSectionPlacementError::ArtifactMismatch);
        }
        cursor = end;
    }
    if slice_bytes(source, cursor, source.len() as u64 - cursor)?
        != slice_bytes(candidate, cursor, candidate.len() as u64 - cursor)?
    {
        return Err(RelocationFreeTextSectionPlacementError::ArtifactMismatch);
    }
    Ok(())
}

fn slice_bytes(
    source: &[u8],
    start: u64,
    count: u64,
) -> Result<&[u8], RelocationFreeTextSectionPlacementError> {
    let end = checked_add(start, count)?;
    let start = usize::try_from(start)
        .map_err(|_| RelocationFreeTextSectionPlacementError::OffsetOverflow)?;
    let end = usize::try_from(end)
        .map_err(|_| RelocationFreeTextSectionPlacementError::OffsetOverflow)?;
    source
        .get(start..end)
        .ok_or(RelocationFreeTextSectionPlacementError::ArtifactMismatch)
}

fn checked_add(left: u64, right: u64) -> Result<u64, RelocationFreeTextSectionPlacementError> {
    left.checked_add(right)
        .ok_or(RelocationFreeTextSectionPlacementError::OffsetOverflow)
}

fn check_function_span(
    candidate: &PlacedFunctionFragment,
    index: usize,
    machine: MachineId,
    offset: u64,
    count: u64,
) -> Result<(), RelocationFreeTextSectionPlacementError> {
    if candidate.source_function_index != index as u64
        || candidate.machine != machine
        || candidate.section_offset != offset
        || candidate.byte_count != count
    {
        return Err(RelocationFreeTextSectionPlacementError::ArtifactMismatch);
    }
    Ok(())
}

fn check_block_span(
    candidate: &PlacedBlockSpan,
    block: SelectedBlockId,
    offset: u64,
    section: u64,
    count: u64,
    extent: u64,
    alignment: u64,
) -> Result<(), RelocationFreeTextSectionPlacementError> {
    if !offset.is_multiple_of(alignment) || !count.is_multiple_of(alignment) {
        return Err(RelocationFreeTextSectionPlacementError::MisalignedAarch64Span);
    }
    if checked_add(offset, count)? > extent {
        return Err(RelocationFreeTextSectionPlacementError::SourceShapeMismatch);
    }
    if candidate.block != block
        || candidate.function_offset != offset
        || candidate.section_offset != checked_add(section, offset)?
        || candidate.byte_count != count
    {
        return Err(RelocationFreeTextSectionPlacementError::ArtifactMismatch);
    }
    Ok(())
}

fn check_instruction_span(
    candidate: &PlacedInstructionSpan,
    instruction: SelectedInstructionId,
    alternative: MachineAlternativeKey,
    offset: u64,
    section: u64,
    count: u64,
    extent: u64,
    alignment: u64,
) -> Result<(), RelocationFreeTextSectionPlacementError> {
    if !offset.is_multiple_of(alignment) || !count.is_multiple_of(alignment) {
        return Err(RelocationFreeTextSectionPlacementError::MisalignedAarch64Span);
    }
    if checked_add(offset, count)? > extent {
        return Err(RelocationFreeTextSectionPlacementError::SourceShapeMismatch);
    }
    if candidate.instruction != instruction
        || candidate.alternative != alternative
        || candidate.function_offset != offset
        || candidate.section_offset != checked_add(section, offset)?
        || candidate.byte_count != count
    {
        return Err(RelocationFreeTextSectionPlacementError::ArtifactMismatch);
    }
    Ok(())
}
