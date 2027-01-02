// Concatenates framed function fragments into a placed text section, patching internal calls and recording foreign/image-address fixups for `text_placement`.

use super::*;

pub(crate) fn place_fixed_frame(
    fragments: &FunctionFragmentEmissionPlan,
    tail_call_trampoline_bypass: bool,
) -> Result<RelocationFreeTextSectionPlacement, RelocationFreeTextSectionPlacementError> {
    let section_alignment = match fragments.target.architecture {
        Architecture::Aarch64 => 4,
        Architecture::X86_64 => X86_64_FUNCTION_ALIGNMENT,
        Architecture::Riscv64
        | Architecture::Alpha
        | Architecture::Wasm32
        | Architecture::Wasm64 => {
            return Err(RelocationFreeTextSectionPlacementError::SourceShapeMismatch);
        }
    };
    let mut offsets = MachineOffsetTable::new(fragments.functions.len())?;
    let mut next_offset = 0_u64;
    let mut internal_count = 0;
    let mut foreign_count = 0;
    let mut address_count = 0;
    for function in &fragments.functions {
        if !offsets.insert(function.machine, next_offset) {
            return Err(RelocationFreeTextSectionPlacementError::DuplicateFunction(
                function.machine,
            ));
        }
        validate_alignment(
            fragments.target.architecture,
            next_offset,
            function.byte_count,
        )?;
        if usize_to_u64(function.bytes.len())? != function.byte_count {
            return Err(RelocationFreeTextSectionPlacementError::SourceShapeMismatch);
        }
        for instruction in function.instructions() {
            internal_count += usize::from(instruction.internal_machine_fixup().is_some());
            foreign_count += usize::from(instruction.normalized_foreign_call_fixup().is_some());
            address_count += usize::from(instruction.image_address_fixup().is_some());
        }
        let padded_byte_count =
            padded_function_byte_count(fragments.target.architecture, function.byte_count)?;
        next_offset = next_offset
            .checked_add(padded_byte_count)
            .ok_or(RelocationFreeTextSectionPlacementError::OffsetOverflow)?;
    }

    let semantic_entry_offset = offsets
        .get(fragments.entry)
        .ok_or(RelocationFreeTextSectionPlacementError::MissingSemanticEntry(fragments.entry))?;
    let trampolines = if tail_call_trampoline_bypass {
        direct_tail_call_trampolines(fragments, &offsets)
    } else {
        Vec::new()
    };
    let total_bytes = usize::try_from(next_offset)
        .map_err(|_| RelocationFreeTextSectionPlacementError::OffsetOverflow)?;
    let mut bytes = Vec::with_capacity(total_bytes);
    let mut functions = Vec::with_capacity(fragments.functions.len());
    let mut resolved = Vec::with_capacity(internal_count);
    let mut unresolved_foreign = Vec::with_capacity(foreign_count);
    let mut unresolved_addresses = Vec::with_capacity(address_count);
    for (source_function_index, function) in fragments.functions.iter().enumerate() {
        // Restrict patching to this function. Its instruction and field offsets
        // start at zero regardless of the section cursor or preceding padding.
        let start = bytes.len();
        let section_offset = usize_to_u64(start)?;
        bytes.extend_from_slice(&function.bytes);
        let function_bytes = &mut bytes[start..];
        let mut blocks = Vec::with_capacity(function.blocks.len());
        let architecture = fragments.target.architecture;
        for block in &function.blocks {
            validate_alignment(architecture, block.offset, block.byte_count)?;
            let block_section_offset = section_offset
                .checked_add(block.offset)
                .ok_or(RelocationFreeTextSectionPlacementError::OffsetOverflow)?;
            if block
                .offset
                .checked_add(block.byte_count)
                .is_none_or(|end| end > function.byte_count)
            {
                return Err(RelocationFreeTextSectionPlacementError::SourceShapeMismatch);
            }
            let mut instructions = Vec::with_capacity(block.instructions.len());
            for instruction in &block.instructions {
                if let Some(fixup) = instruction.internal_machine_fixup() {
                    let (callee, owner) = match instruction.control {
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
                    if callee != fixup.callee {
                        return Err(RelocationFreeTextSectionPlacementError::SourceShapeMismatch);
                    }
                    if instruction.bytes.is_empty()
                        && (!matches!(
                            instruction.control,
                            FunctionFragmentControlProvenance::TailCall { .. }
                        ) || fragments
                            .functions
                            .get(source_function_index + 1)
                            .map(|next| next.machine)
                            != Some(callee))
                    {
                        return Err(RelocationFreeTextSectionPlacementError::SourceShapeMismatch);
                    }
                    match owner {
                        target_vocabulary::CallSiteOwner::Operation(operation)
                            if instruction
                                .provenance
                                .operations_slice()
                                .contains(&operation) => {}
                        target_vocabulary::CallSiteOwner::InvokeNoNormal(edge) => {
                            validate_invocation_site(
                                semantic_vocabulary::InvocationSite::InvokeNoNormal(edge),
                                instruction.provenance.operations_slice(),
                                instruction.provenance.edges_slice(),
                            )?;
                        }
                        target_vocabulary::CallSiteOwner::ExternalCompletion(edge) => {
                            validate_invocation_site(
                                semantic_vocabulary::InvocationSite::ExternalCompletion(edge),
                                instruction.provenance.operations_slice(),
                                instruction.provenance.edges_slice(),
                            )?;
                        }
                        target_vocabulary::CallSiteOwner::Installation { operation, .. }
                            if instruction
                                .provenance
                                .operations_slice()
                                .contains(&operation) => {}
                        target_vocabulary::CallSiteOwner::CleanupAction { edge, .. }
                            if instruction.provenance.edges_slice().contains(&edge) => {}
                        target_vocabulary::CallSiteOwner::Operation(_)
                        | target_vocabulary::CallSiteOwner::CleanupAction { .. }
                        | target_vocabulary::CallSiteOwner::Installation { .. } => {
                            return Err(
                                RelocationFreeTextSectionPlacementError::SourceShapeMismatch,
                            );
                        }
                    }
                    let callee_section_offset = if trampolines.is_empty()
                        || instruction.bytes.is_empty()
                    {
                        offsets.get(callee).ok_or(
                            RelocationFreeTextSectionPlacementError::MissingInternalMachineTarget(
                                callee,
                            ),
                        )?
                    } else {
                        if !offsets.contains(callee) {
                            return Err(
                                RelocationFreeTextSectionPlacementError::MissingInternalMachineTarget(
                                    callee,
                                ),
                            );
                        }
                        let effective_callee = resolve_trampoline_target(&trampolines, callee);
                        offsets.get(effective_callee).ok_or(
                            RelocationFreeTextSectionPlacementError::MissingInternalMachineTarget(
                                effective_callee,
                            ),
                        )?
                    };
                    resolved.push(resolve(
                        architecture,
                        function.machine,
                        block.block,
                        instruction.instruction,
                        owner,
                        instruction.offset,
                        &instruction.bytes,
                        section_offset,
                        callee_section_offset,
                        fixup,
                        function_bytes,
                    )?);
                }
                if let Some(fixup) = instruction.normalized_foreign_call_fixup() {
                    let FunctionFragmentControlProvenance::NormalizedForeignCall {
                        invocation_site,
                        boundary,
                        ordinal,
                    } = instruction.control
                    else {
                        return Err(RelocationFreeTextSectionPlacementError::SourceShapeMismatch);
                    };
                    if boundary != fixup.boundary || ordinal != fixup.ordinal {
                        return Err(RelocationFreeTextSectionPlacementError::SourceShapeMismatch);
                    }
                    validate_invocation_site(
                        invocation_site,
                        instruction.provenance.operations_slice(),
                        instruction.provenance.edges_slice(),
                    )?;
                    unresolved_foreign.push(resolve_foreign(
                        architecture,
                        function.machine,
                        block.block,
                        instruction.instruction,
                        invocation_site,
                        instruction.offset,
                        &instruction.bytes,
                        section_offset,
                        fixup,
                        function_bytes,
                    )?);
                }
                if let Some(fixup) = instruction.image_address_fixup() {
                    unresolved_addresses.push(place_image_address(
                        function.machine,
                        block.block,
                        instruction,
                        section_offset,
                        fixup,
                        function_bytes,
                    )?);
                }
                let byte_count = usize_to_u64(instruction.bytes.len())?;
                validate_alignment(architecture, instruction.offset, byte_count)?;
                let row_section_offset = section_offset
                    .checked_add(instruction.offset)
                    .ok_or(RelocationFreeTextSectionPlacementError::OffsetOverflow)?;
                if instruction
                    .offset
                    .checked_add(byte_count)
                    .is_none_or(|end| end > function.byte_count)
                {
                    return Err(RelocationFreeTextSectionPlacementError::SourceShapeMismatch);
                }
                instructions.push(PlacedInstructionSpan {
                    instruction: instruction.instruction,
                    alternative: instruction.alternative,
                    function_offset: instruction.offset,
                    section_offset: row_section_offset,
                    byte_count,
                });
            }
            blocks.push(PlacedBlockSpan {
                block: block.block,
                function_offset: block.offset,
                section_offset: block_section_offset,
                byte_count: block.byte_count,
                instructions,
            });
        }
        let padded_byte_count = padded_function_byte_count(architecture, function.byte_count)?;
        let padding = (padded_byte_count - function.byte_count) as usize;
        if padding != 0 {
            append_x86_64_nop_padding(&mut bytes, padding);
        }
        functions.push(PlacedFunctionFragment {
            source_function_index: usize_to_u64(source_function_index)?,
            machine: function.machine,
            section_offset,
            byte_count: padded_byte_count,
            blocks,
        });
    }

    if usize_to_u64(bytes.len())? != next_offset {
        return Err(RelocationFreeTextSectionPlacementError::UnresolvedInternalMachineFixups);
    }

    Ok(RelocationFreeTextSectionPlacement {
        psi: fragments.psi,
        work_schedule: fragments.work_schedule,
        selected: fragments.selected.clone(),
        target: fragments.target,
        semantic_entry: fragments.entry,
        semantic_entry_offset,
        policy: TextSectionPlacementPolicy::DenseValidatedFragmentOrderNoPaddingV1,
        section_alignment,
        byte_count: next_offset,
        bytes,
        functions,
        resolved_internal_machine_calls: resolved,
        relocation_requirements: if !unresolved_addresses.is_empty()
            || unresolved_foreign.iter().any(|call| {
                call.state == NormalizedForeignCallResolutionState::UnresolvedFixedActivationFieldV1
            }) {
            TextSectionRelocationRequirements::UnresolvedObjectSymbolFieldsV1
        } else if unresolved_foreign.is_empty() {
            TextSectionRelocationRequirements::ProvenNoneForFullyResolvedInternalControlV1
        } else {
            TextSectionRelocationRequirements::UnresolvedNormalizedForeignImportFieldsV1
        },
        unresolved_normalized_foreign_calls: unresolved_foreign,
        unresolved_image_addresses: unresolved_addresses,
    })
}

fn check_address_fields(
    instruction: &machine_code::FunctionFragmentInstructionSpan,
    fields: machine_code::ImageAddressFields,
    function_bytes: &[u8],
) -> Result<(), RelocationFreeTextSectionPlacementError> {
    let instruction_end = instruction
        .offset
        .checked_add(usize_to_u64(instruction.bytes.len())?)
        .ok_or(RelocationFreeTextSectionPlacementError::OffsetOverflow)?;
    let field = |offset: u64| {
        if offset < instruction.offset || offset.checked_add(4)? > instruction_end {
            return None;
        }
        let start = usize::try_from(offset).ok()?;
        function_bytes.get(start..start.checked_add(4)?)
    };
    let canonical = match fields {
        machine_code::ImageAddressFields::X86_64Relative32 { patch_offset } => {
            field(patch_offset) == Some(&[0, 0, 0, 0][..])
        }
        machine_code::ImageAddressFields::Aarch64PageAddress {
            page_patch_offset,
            page_offset_patch_offset,
        } => {
            let word = |offset| {
                field(offset)
                    .map(|field| u32::from_le_bytes([field[0], field[1], field[2], field[3]]))
            };
            // `0x9fff_ffe0 == 0x9000_0000` checks an unbound `adrp` (immlo/immhi zero);
            // `0xffff_fc00 == 0x9100_0000` checks an unbound `add` (imm12 zero).
            word(page_patch_offset).is_some_and(|word| word & 0x9fff_ffe0 == 0x9000_0000)
                && word(page_offset_patch_offset)
                    .is_some_and(|word| word & 0xffff_fc00 == 0x9100_0000)
        }
    };
    if !canonical || instruction.branch.is_some() {
        return Err(RelocationFreeTextSectionPlacementError::SourceShapeMismatch);
    }
    Ok(())
}

pub(crate) fn place_image_address(
    machine: MachineId,
    block: SelectedBlockId,
    instruction: &machine_code::FunctionFragmentInstructionSpan,
    section_offset: u64,
    fixup: machine_code::FunctionFragmentImageAddressFixup,
    function_bytes: &[u8],
) -> Result<machine_code::PlacedImageAddress, RelocationFreeTextSectionPlacementError> {
    check_address_fields(instruction, fixup.fields, function_bytes)?;
    Ok(machine_code::PlacedImageAddress {
        machine,
        block,
        instruction: instruction.instruction,
        reference: fixup.reference,
        operation: image_address_operation(
            fixup.reference,
            instruction.provenance.operations_slice(),
        )
        .ok_or(RelocationFreeTextSectionPlacementError::SourceShapeMismatch)?,
        instruction_function_offset: instruction.offset,
        instruction_section_offset: section_offset
            .checked_add(instruction.offset)
            .ok_or(RelocationFreeTextSectionPlacementError::OffsetOverflow)?,
        instruction_byte_count: usize_to_u64(instruction.bytes.len())?,
        fields: fixup
            .fields
            .shifted(section_offset)
            .ok_or(RelocationFreeTextSectionPlacementError::OffsetOverflow)?,
    })
}

fn section_coordinate(
    base: u64,
    offset: u64,
) -> Result<u64, RelocationFreeTextSectionPlacementError> {
    base.checked_add(offset)
        .ok_or(RelocationFreeTextSectionPlacementError::OffsetOverflow)
}

pub(crate) fn resolve(
    architecture: Architecture,
    caller: MachineId,
    block: SelectedBlockId,
    instruction: SelectedInstructionId,
    owner: target_vocabulary::CallSiteOwner,
    instruction_offset: u64,
    instruction_bytes: &[u8],
    function_section_offset: u64,
    callee_section_offset: u64,
    fixup: FunctionFragmentInternalMachineFixup,
    function_bytes: &mut [u8],
) -> Result<PlacedInternalMachineCallResolution, RelocationFreeTextSectionPlacementError> {
    if fixup.state != FunctionFragmentInternalMachineFixupState::UnresolvedZeroFieldV1
        || fixup.opcode_function_offset != instruction_offset
        || fixup.addend != 0
    {
        return Err(RelocationFreeTextSectionPlacementError::SourceShapeMismatch);
    }
    let section_at = |offset| section_coordinate(function_section_offset, offset);
    let call_section_offset = section_at(instruction_offset)?;
    let (kind, displacement, patch_bytes) = match (architecture, fixup.kind) {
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
            if instruction_bytes != [expected_opcode, 0, 0, 0, 0]
                || fixup.patch_function_offset != instruction_offset + 1
                || fixup.reference_function_offset != instruction_offset + 5
                || fixup.patch_byte_width != 4
            {
                return Err(RelocationFreeTextSectionPlacementError::SourceShapeMismatch);
            }
            let reference = function_section_offset
                .checked_add(fixup.reference_function_offset)
                .ok_or(RelocationFreeTextSectionPlacementError::OffsetOverflow)?;
            let displacement =
                i32::try_from(i128::from(callee_section_offset) - i128::from(reference))
                    .map_err(|_| RelocationFreeTextSectionPlacementError::InternalCallOutOfRange)?;
            (kind, displacement, displacement.to_le_bytes())
        }
        (
            Architecture::Aarch64,
            kind @ SelectedFormInternalMachineFixupKind::Aarch64BranchImmediate26FromInstructionToInternalMachineV1,
        ) if instruction_bytes.is_empty() => {
            if instruction_offset == 0
                || usize_to_u64(function_bytes.len())? != instruction_offset
                || call_section_offset != callee_section_offset
                || fixup.patch_function_offset != instruction_offset
                || fixup.reference_function_offset != instruction_offset
                || fixup.patch_byte_width != 0
            {
                return Err(RelocationFreeTextSectionPlacementError::SourceShapeMismatch);
            }
            (kind, 0, [0; 4])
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
            if instruction_bytes != opcode_word.to_le_bytes()
                || fixup.patch_function_offset != instruction_offset
                || fixup.reference_function_offset != instruction_offset
                || fixup.patch_byte_width != 4
            {
                return Err(RelocationFreeTextSectionPlacementError::SourceShapeMismatch);
            }
            // AArch64 `b`/`bl` encodes a signed 26-bit word offset (`[-2^25, 2^25)` words).
            let byte_displacement =
                i128::from(callee_section_offset) - i128::from(call_section_offset);
            if byte_displacement % 4 != 0 {
                return Err(RelocationFreeTextSectionPlacementError::InternalCallOutOfRange);
            }
            let word_displacement = byte_displacement / 4;
            if !(-(1_i128 << 25)..(1_i128 << 25)).contains(&word_displacement) {
                return Err(RelocationFreeTextSectionPlacementError::InternalCallOutOfRange);
            }
            let immediate = u32::try_from(word_displacement.rem_euclid(1_i128 << 26))
                .map_err(|_| RelocationFreeTextSectionPlacementError::InternalCallOutOfRange)?;
            let encoded = opcode_word | immediate;
            (
                kind,
                i32::try_from(byte_displacement)
                    .map_err(|_| RelocationFreeTextSectionPlacementError::InternalCallOutOfRange)?,
                encoded.to_le_bytes(),
            )
        }
        _ => return Err(RelocationFreeTextSectionPlacementError::SourceShapeMismatch),
    };

    let patch_start = usize::try_from(fixup.patch_function_offset)
        .map_err(|_| RelocationFreeTextSectionPlacementError::OffsetOverflow)?;
    let patch_end = patch_start
        .checked_add(usize::from(fixup.patch_byte_width))
        .ok_or(RelocationFreeTextSectionPlacementError::OffsetOverflow)?;
    let instruction_start = usize::try_from(instruction_offset)
        .map_err(|_| RelocationFreeTextSectionPlacementError::OffsetOverflow)?;
    let instruction_end = instruction_start
        .checked_add(instruction_bytes.len())
        .ok_or(RelocationFreeTextSectionPlacementError::OffsetOverflow)?;
    if function_bytes.get(instruction_start..instruction_end) != Some(instruction_bytes) {
        return Err(RelocationFreeTextSectionPlacementError::SourceShapeMismatch);
    }
    function_bytes
        .get_mut(patch_start..patch_end)
        .ok_or(RelocationFreeTextSectionPlacementError::SourceShapeMismatch)?
        .copy_from_slice(&patch_bytes[..usize::from(fixup.patch_byte_width)]);

    Ok(PlacedInternalMachineCallResolution {
        kind,
        state: InternalMachineCallResolutionState::ResolvedInSectionV1,
        caller,
        block,
        instruction,
        owner,
        callee: fixup.callee,
        call_function_offset: instruction_offset,
        call_section_offset,
        call_byte_count: usize_to_u64(instruction_bytes.len())?,
        opcode_function_offset: fixup.opcode_function_offset,
        opcode_section_offset: section_at(fixup.opcode_function_offset)?,
        field_function_offset: fixup.patch_function_offset,
        field_section_offset: section_at(fixup.patch_function_offset)?,
        next_instruction_function_offset: fixup.reference_function_offset,
        next_instruction_section_offset: section_at(fixup.reference_function_offset)?,
        callee_section_offset,
        field_byte_width: fixup.patch_byte_width,
        addend: fixup.addend,
        displacement,
    })
}

pub(crate) fn resolve_foreign(
    architecture: Architecture,
    caller: MachineId,
    block: SelectedBlockId,
    instruction: SelectedInstructionId,
    invocation_site: semantic_vocabulary::InvocationSite,
    instruction_offset: u64,
    instruction_bytes: &[u8],
    function_section_offset: u64,
    fixup: &FunctionFragmentNormalizedForeignCallFixup,
    function_bytes: &[u8],
) -> Result<PlacedNormalizedForeignCallResolution, RelocationFreeTextSectionPlacementError> {
    if (invocation_site.operation().is_none() && !fixup.callbacks.is_empty())
        || (fixup.state
            == FunctionFragmentNormalizedForeignCallFixupState::UnresolvedFixedActivationFieldV1
            && !fixup.callbacks.is_empty())
        || fixup.opcode_function_offset < instruction_offset
        || fixup.addend != 0
    {
        return Err(RelocationFreeTextSectionPlacementError::SourceShapeMismatch);
    }
    let section_at = |offset| section_coordinate(function_section_offset, offset);
    let mut cursor = 0_u64;
    let mut check_group = |callback: &machine_code::FunctionFragmentCallbackMaterialization,
                           patch_offsets: &[u64]|
     -> Result<(), RelocationFreeTextSectionPlacementError> {
        let group_start = instruction_offset
            .checked_add(cursor)
            .ok_or(RelocationFreeTextSectionPlacementError::OffsetOverflow)?;
        let group_end = cursor
            .checked_add(callback.code_byte_count)
            .ok_or(RelocationFreeTextSectionPlacementError::OffsetOverflow)?;
        let group = usize::try_from(group_end)
            .ok()
            .and_then(|end| instruction_bytes.get(cursor as usize..end))
            .ok_or(RelocationFreeTextSectionPlacementError::SourceShapeMismatch)?;
        if callback.code_function_offset != group_start {
            return Err(RelocationFreeTextSectionPlacementError::SourceShapeMismatch);
        }
        let (absolute_buf, absolute_len) = match callback.encoding {
            machine_code::FunctionFragmentCallbackMaterializationEncoding::X86_64Relative32 {
                patch_function_offset,
            } => ([patch_function_offset, 0], 1usize),
            machine_code::FunctionFragmentCallbackMaterializationEncoding::Aarch64PageAddress {
                page_patch_function_offset,
                page_offset_patch_function_offset,
            } => (
                [
                    page_patch_function_offset,
                    page_offset_patch_function_offset,
                ],
                2usize,
            ),
        };
        let absolute = &absolute_buf[..absolute_len];
        if absolute.len() != patch_offsets.len()
            || !absolute
                .iter()
                .zip(patch_offsets)
                .all(|(absolute, relative)| *absolute == group_start + relative)
        {
            return Err(RelocationFreeTextSectionPlacementError::SourceShapeMismatch);
        }
        // The encoded recipe is already carried by the current form.
        // Placement only needs the declared, still-unbound relocation fields.
        for (index, offset) in patch_offsets.iter().enumerate() {
            let field = usize::try_from(*offset)
                .ok()
                .and_then(|start| start.checked_add(4).and_then(|end| group.get(start..end)))
                .ok_or(RelocationFreeTextSectionPlacementError::SourceShapeMismatch)?;
            let value = u32::from_le_bytes(
                field
                    .try_into()
                    .map_err(|_| RelocationFreeTextSectionPlacementError::SourceShapeMismatch)?,
            );
            let mask = match architecture {
                Architecture::X86_64 => u32::MAX,
                Architecture::Aarch64 if index == 0 => 0x60ff_ffe0,
                Architecture::Aarch64 => 0x003f_fc00,
                Architecture::Riscv64
                | Architecture::Alpha
                | Architecture::Wasm32
                | Architecture::Wasm64 => {
                    return Err(RelocationFreeTextSectionPlacementError::SourceShapeMismatch);
                }
            };
            if value & mask != 0 {
                return Err(RelocationFreeTextSectionPlacementError::SourceShapeMismatch);
            }
        }
        cursor = group_end;
        Ok(())
    };
    let kind = match (architecture, fixup.kind) {
        (
            Architecture::X86_64,
            SelectedFormNormalizedForeignCallFixupKind::X86Relative32FromNextInstructionToNormalizedForeignImportV1,
        ) => {
            for callback in &fixup.callbacks {
                let machine_code::FunctionFragmentCallbackMaterializationEncoding::X86_64Relative32 { .. } =
                    callback.encoding
                else {
                    return Err(RelocationFreeTextSectionPlacementError::SourceShapeMismatch);
                };
                check_group(callback, &[3])?;
            }
            let call_offset = instruction_offset
                .checked_add(cursor)
                .ok_or(RelocationFreeTextSectionPlacementError::OffsetOverflow)?;
            if instruction_bytes.get(cursor as usize..) != Some(&[0xe8_u8, 0, 0, 0, 0][..])
                || fixup.opcode_function_offset != call_offset
                || fixup.patch_function_offset != call_offset + 1
                || fixup.reference_function_offset != call_offset + 5
                || fixup.patch_byte_width != 4
            {
                return Err(RelocationFreeTextSectionPlacementError::SourceShapeMismatch);
            }
            SelectedFormNormalizedForeignCallFixupKind::X86Relative32FromNextInstructionToNormalizedForeignImportV1
        }
        (
            Architecture::Aarch64,
            SelectedFormNormalizedForeignCallFixupKind::Aarch64BranchLinkImmediate26FromInstructionToNormalizedForeignImportV1,
        ) => {
            for callback in &fixup.callbacks {
                let machine_code::FunctionFragmentCallbackMaterializationEncoding::Aarch64PageAddress { .. } =
                    callback.encoding
                else {
                    return Err(RelocationFreeTextSectionPlacementError::SourceShapeMismatch);
                };
                if matches!(callback.destination, machine_code::CallbackAddressDestination::OutgoingStack { .. }) {
                    return Err(RelocationFreeTextSectionPlacementError::SourceShapeMismatch);
                }
                check_group(callback, &[0, 4])?;
            }
            let call_offset = instruction_offset
                .checked_add(cursor)
                .ok_or(RelocationFreeTextSectionPlacementError::OffsetOverflow)?;
            let opcode_relative = fixup
                .opcode_function_offset
                .checked_sub(instruction_offset)
                .ok_or(RelocationFreeTextSectionPlacementError::SourceShapeMismatch)?;
            let bl_bytes = 0x9400_0000_u32.to_le_bytes();
            let valid_unwrapped = fixup.opcode_function_offset == call_offset
                && instruction_bytes.get(cursor as usize..) == Some(&bl_bytes[..]);
            let valid_dit_wrapped = if !valid_unwrapped && fixup.opcode_function_offset > call_offset
            {
                let bl_start = usize::try_from(opcode_relative)
                    .map_err(|_| RelocationFreeTextSectionPlacementError::OffsetOverflow)?;
                let bl_end = bl_start
                    .checked_add(4)
                    .ok_or(RelocationFreeTextSectionPlacementError::OffsetOverflow)?;
                instruction_bytes.get(bl_start..bl_end) == Some(&bl_bytes[..])
                    && instruction_bytes
                        .get(cursor as usize..bl_start)
                        .zip(instruction_bytes.get(bl_end..))
                        .is_some_and(|(restore, reenter)| {
                            target_aarch64::inspection::timing_control_call_wrap_slot(
                                restore, reenter,
                            )
                            .is_some()
                        })
            } else {
                false
            };
            if (!valid_unwrapped && !valid_dit_wrapped)
                || fixup.patch_function_offset != fixup.opcode_function_offset
                || fixup.reference_function_offset != fixup.opcode_function_offset
                || fixup.patch_byte_width != 4
            {
                return Err(RelocationFreeTextSectionPlacementError::SourceShapeMismatch);
            }
            SelectedFormNormalizedForeignCallFixupKind::Aarch64BranchLinkImmediate26FromInstructionToNormalizedForeignImportV1
        }
        _ => return Err(RelocationFreeTextSectionPlacementError::SourceShapeMismatch),
    };

    let instruction_start = usize::try_from(instruction_offset)
        .map_err(|_| RelocationFreeTextSectionPlacementError::OffsetOverflow)?;
    let instruction_end = instruction_start
        .checked_add(instruction_bytes.len())
        .ok_or(RelocationFreeTextSectionPlacementError::OffsetOverflow)?;
    if function_bytes.get(instruction_start..instruction_end) != Some(instruction_bytes) {
        return Err(RelocationFreeTextSectionPlacementError::SourceShapeMismatch);
    }

    Ok(PlacedNormalizedForeignCallResolution {
        kind,
        state: placed_call_state(fixup.state),
        caller,
        block,
        instruction,
        invocation_site,
        boundary: fixup.boundary,
        ordinal: fixup.ordinal,
        call_function_offset: instruction_offset,
        call_section_offset: section_at(instruction_offset)?,
        call_byte_count: usize_to_u64(instruction_bytes.len())?,
        opcode_function_offset: fixup.opcode_function_offset,
        opcode_section_offset: section_at(fixup.opcode_function_offset)?,
        field_function_offset: fixup.patch_function_offset,
        field_section_offset: section_at(fixup.patch_function_offset)?,
        next_instruction_function_offset: fixup.reference_function_offset,
        next_instruction_section_offset: section_at(fixup.reference_function_offset)?,
        field_byte_width: fixup.patch_byte_width,
        addend: fixup.addend,
        callback_materializations: fixup
            .callbacks
            .iter()
            .map(|callback| {
                Ok(machine_code::PlacedCallbackAddressMaterialization {
                    destination: callback.destination.clone(),
                    code_function_offset: callback.code_function_offset,
                    code_section_offset: function_section_offset
                        .checked_add(callback.code_function_offset)
                        .ok_or(RelocationFreeTextSectionPlacementError::OffsetOverflow)?,
                    code_byte_count: callback.code_byte_count,
                    encoding: match callback.encoding {
                        machine_code::FunctionFragmentCallbackMaterializationEncoding::X86_64Relative32 {
                            patch_function_offset,
                        } => machine_code::PlacedCallbackAddressEncoding::X86_64Relative32 {
                            relocation_function_offset: patch_function_offset,
                            relocation_section_offset: function_section_offset
                                .checked_add(patch_function_offset)
                                .ok_or(RelocationFreeTextSectionPlacementError::OffsetOverflow)?,
                        },
                        machine_code::FunctionFragmentCallbackMaterializationEncoding::Aarch64PageAddress {
                            page_patch_function_offset,
                            page_offset_patch_function_offset,
                        } => machine_code::PlacedCallbackAddressEncoding::Aarch64PageAddress {
                            page_relocation_function_offset: page_patch_function_offset,
                            page_relocation_section_offset: function_section_offset
                                .checked_add(page_patch_function_offset)
                                .ok_or(RelocationFreeTextSectionPlacementError::OffsetOverflow)?,
                            page_offset_relocation_function_offset:
                                page_offset_patch_function_offset,
                            page_offset_relocation_section_offset: function_section_offset
                                .checked_add(page_offset_patch_function_offset)
                                .ok_or(RelocationFreeTextSectionPlacementError::OffsetOverflow)?,
                        },
                    },
                })
            })
            .collect::<Result<Vec<_>, RelocationFreeTextSectionPlacementError>>()?,
    })
}
