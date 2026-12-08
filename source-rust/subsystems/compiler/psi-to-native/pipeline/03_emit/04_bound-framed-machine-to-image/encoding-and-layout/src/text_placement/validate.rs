use super::*;

pub(super) fn check_placed_section(
    fragments: &FunctionFragmentEmissionPlan,
    section: &RelocationFreeTextSectionPlacement,
) -> Result<(), RelocationFreeTextSectionPlacementError> {
    let count = fragments.functions.len();
    let alignment = match fragments.target.architecture {
        Architecture::X86_64 => 1,
        Architecture::Aarch64 => 4,
        Architecture::Wasm32 | Architecture::Wasm64 => {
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
        || section.section_alignment != alignment
        || section.byte_count != section.bytes.len() as u64
    {
        return Err(RelocationFreeTextSectionPlacementError::ArtifactMismatch);
    }
    let mut offsets = Vec::with_capacity(fragments.functions.len());
    let mut extent = 0;
    for function in &fragments.functions {
        record_source_function(
            &mut offsets,
            &mut extent,
            function.machine,
            function.byte_count,
            &function.bytes,
            alignment,
        )?;
    }

    let entry = lookup_function_offset(&offsets, fragments.entry)
        .ok_or(RelocationFreeTextSectionPlacementError::MissingSemanticEntry(fragments.entry))?;
    if section.semantic_entry_offset != entry || section.byte_count != extent {
        return Err(RelocationFreeTextSectionPlacementError::ArtifactMismatch);
    }
    check_placed_functions(fragments, section, &offsets, alignment)
}

fn lookup_function_offset(offsets: &[(MachineId, u64)], machine: MachineId) -> Option<u64> {
    offsets
        .iter()
        .find_map(|&(candidate, offset)| (candidate == machine).then_some(offset))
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
    let rows = || fragments.instructions();
    let has_foreign = rows().any(|row| row.normalized_foreign_call_fixup.is_some());
    let has_literals = rows().any(|row| row.image_address_fixup.is_some());
    let has_fixed = rows().any(|row| row.normalized_foreign_call_fixup.as_ref().is_some_and(|fixup| fixup.state == FunctionFragmentNormalizedForeignCallFixupState::UnresolvedFixedActivationFieldV1));
    if has_literals || has_fixed {
        TextSectionRelocationRequirements::UnresolvedObjectSymbolFieldsV1
    } else if has_foreign {
        TextSectionRelocationRequirements::UnresolvedNormalizedForeignImportFieldsV1
    } else {
        TextSectionRelocationRequirements::ProvenNoneForFullyResolvedInternalControlV1
    }
}

fn record_source_function(
    offsets: &mut Vec<(MachineId, u64)>,
    extent: &mut u64,
    machine: MachineId,
    count: u64,
    bytes: &[u8],
    alignment: u64,
) -> Result<(), RelocationFreeTextSectionPlacementError> {
    if lookup_function_offset(offsets, machine).is_some() {
        return Err(RelocationFreeTextSectionPlacementError::DuplicateFunction(
            machine,
        ));
    }
    offsets.push((machine, *extent));
    if count != bytes.len() as u64 {
        return Err(RelocationFreeTextSectionPlacementError::SourceShapeMismatch);
    }
    if !extent.is_multiple_of(alignment) || !count.is_multiple_of(alignment) {
        return Err(RelocationFreeTextSectionPlacementError::MisalignedAarch64Span);
    }
    *extent = checked_add(*extent, count)?;
    Ok(())
}

fn check_placed_functions(
    fragments: &FunctionFragmentEmissionPlan,
    section: &RelocationFreeTextSectionPlacement,
    offsets: &[(MachineId, u64)],
    alignment: u64,
) -> Result<(), RelocationFreeTextSectionPlacementError> {
    let mut resolutions = section.resolved_internal_machine_calls.iter();
    let mut foreign = section.unresolved_normalized_foreign_calls.iter();
    let mut addresses = section.unresolved_image_addresses.iter();
    let trampolines = direct_tail_call_trampolines(fragments);
    for (index, (source, placed)) in fragments
        .functions
        .iter()
        .zip(&section.functions)
        .enumerate()
    {
        let offset = lookup_function_offset(offsets, source.machine)
            .ok_or(RelocationFreeTextSectionPlacementError::ArtifactMismatch)?;
        check_function_span(placed, index, source.machine, offset, source.byte_count)?;
        if placed.blocks.len() != source.blocks.len() {
            return Err(RelocationFreeTextSectionPlacementError::ArtifactMismatch);
        }
        let candidate_bytes = slice_bytes(&section.bytes, offset, source.byte_count)?;
        let mut patches = Vec::new();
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
                        _ => {
                            return Err(
                                RelocationFreeTextSectionPlacementError::SourceShapeMismatch,
                            );
                        }
                    };
                    match owner {
                        target_vocabulary::CallSiteOwner::Operation(operation)
                            if source_row.provenance.operations.last() == Some(&operation) => {}
                        target_vocabulary::CallSiteOwner::InvokeNoNormal(edge) => {
                            validate_invocation_site(
                                semantic_vocabulary::InvocationSite::InvokeNoNormal(edge),
                                &source_row.provenance.operations,
                                &source_row.provenance.edges,
                            )?;
                        }
                        target_vocabulary::CallSiteOwner::ExternalCompletion(edge) => {
                            validate_invocation_site(
                                semantic_vocabulary::InvocationSite::ExternalCompletion(edge),
                                &source_row.provenance.operations,
                                &source_row.provenance.edges,
                            )?;
                        }
                        target_vocabulary::CallSiteOwner::Installation { operation, .. }
                            if source_row.provenance.operations.as_slice() == [operation]
                                && source_row.provenance.edges.is_empty() => {}
                        target_vocabulary::CallSiteOwner::CleanupAction { edge, .. }
                            if source_row.provenance.operations.is_empty()
                                && source_row.provenance.edges.as_slice() == [edge]
                                && source_row.provenance.work.is_empty() => {}
                        _ => {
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
                    if group_cursor != fixup.opcode_function_offset {
                        return Err(RelocationFreeTextSectionPlacementError::SourceShapeMismatch);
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
                        || (fragments.target.architecture == Architecture::Aarch64
                            && (call_byte_count != 4
                                || slice_bytes(&source_row.bytes, opcode_relative, 4)?
                                    != 0x9400_0000_u32.to_le_bytes()))
                    {
                        return Err(RelocationFreeTextSectionPlacementError::SourceShapeMismatch);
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
                        &source_row.provenance.operations,
                        &source_row.provenance.edges,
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
                            fixup: fixup.clone(),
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
                        operation: *source_row
                            .provenance
                            .operations
                            .last()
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
        unchanged_bytes(&source.bytes, candidate_bytes, patches)?;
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
    offsets: &[(MachineId, u64)],
    trampolines: &[(MachineId, MachineId)],
    candidate_bytes: &[u8],
    row: &PlacedInternalMachineCallResolution,
) -> Result<(u64, u64), RelocationFreeTextSectionPlacementError> {
    let fixup = call.fixup;
    if lookup_function_offset(offsets, call.callee).is_none() {
        return Err(
            RelocationFreeTextSectionPlacementError::MissingInternalMachineTarget(call.callee),
        );
    }
    let effective_callee = resolve_trampoline_target(trampolines, call.callee);
    let callee_offset = lookup_function_offset(offsets, effective_callee).ok_or(
        RelocationFreeTextSectionPlacementError::MissingInternalMachineTarget(effective_callee),
    )?;
    if fixup.state != FunctionFragmentInternalMachineFixupState::UnresolvedZeroFieldV1
        || fixup.addend != 0
        || fixup.callee != call.callee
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
    let field: [u8; 4] = field
        .try_into()
        .map_err(|_| RelocationFreeTextSectionPlacementError::ArtifactMismatch)?;
    let (kind, displacement) = match (architecture, fixup.kind) {
        (
            Architecture::X86_64,
            kind @ (FunctionFragmentInternalMachineFixupKind::X86Relative32FromNextInstructionToInternalMachineV1
            | FunctionFragmentInternalMachineFixupKind::X86JumpRelative32FromNextInstructionToInternalMachineV1),
        ) => {
            let expected_opcode = match kind {
                FunctionFragmentInternalMachineFixupKind::X86Relative32FromNextInstructionToInternalMachineV1 => 0xe8,
                FunctionFragmentInternalMachineFixupKind::X86JumpRelative32FromNextInstructionToInternalMachineV1 => 0xe9,
                _ => unreachable!(),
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
            (kind, i32::from_le_bytes(field))
        }
        (
            Architecture::Aarch64,
            kind @ (FunctionFragmentInternalMachineFixupKind::Aarch64BranchLinkImmediate26FromInstructionToInternalMachineV1
            | FunctionFragmentInternalMachineFixupKind::Aarch64BranchImmediate26FromInstructionToInternalMachineV1),
        ) => {
            let opcode_word = match kind {
                FunctionFragmentInternalMachineFixupKind::Aarch64BranchLinkImmediate26FromInstructionToInternalMachineV1 => 0x9400_0000_u32,
                FunctionFragmentInternalMachineFixupKind::Aarch64BranchImmediate26FromInstructionToInternalMachineV1 => 0x1400_0000_u32,
                _ => unreachable!(),
            };
            if fixup.opcode_function_offset != call.offset
                || fixup.patch_function_offset != call.offset
                || fixup.reference_function_offset != call.offset
                || call.bytes != opcode_word.to_le_bytes()
            {
                return Err(RelocationFreeTextSectionPlacementError::SourceShapeMismatch);
            }
            let instruction = u32::from_le_bytes(field);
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
        || row.field_byte_width != 4
        || row.addend != 0
        || row.displacement != displacement
    {
        return Err(RelocationFreeTextSectionPlacementError::ArtifactMismatch);
    }
    Ok((
        fixup.patch_function_offset,
        checked_add(fixup.patch_function_offset, 4)?,
    ))
}

pub(super) struct ForeignCall<'a> {
    pub(super) caller: MachineId,
    pub(super) block: SelectedBlockId,
    pub(super) instruction: SelectedInstructionId,
    pub(super) invocation_site: semantic_vocabulary::InvocationSite,
    pub(super) offset: u64,
    pub(super) bytes: &'a [u8],
    pub(super) fixup: FunctionFragmentNormalizedForeignCallFixup,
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
            FunctionFragmentNormalizedForeignCallFixupKind::X86Relative32FromNextInstructionToNormalizedForeignImportV1,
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
            NormalizedForeignCallResolutionKind::X86Relative32FromNextInstructionToNormalizedForeignImportV1
        }
        (
            Architecture::Aarch64,
            FunctionFragmentNormalizedForeignCallFixupKind::Aarch64BranchLinkImmediate26FromInstructionToNormalizedForeignImportV1,
        ) => {
            if fixup.patch_function_offset != fixup.opcode_function_offset
                || fixup.reference_function_offset != fixup.opcode_function_offset
                || opcode_relative.checked_add(4) != Some(call.bytes.len() as u64)
                || slice_bytes(call.bytes, opcode_relative, 4)? != 0x9400_0000_u32.to_le_bytes()
            {
                return Err(RelocationFreeTextSectionPlacementError::SourceShapeMismatch);
            }
            if field != 0x9400_0000_u32.to_le_bytes() {
                return Err(RelocationFreeTextSectionPlacementError::ArtifactMismatch);
            }
            NormalizedForeignCallResolutionKind::Aarch64BranchLinkImmediate26FromInstructionToNormalizedForeignImportV1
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

fn unchanged_bytes(
    source: &[u8],
    candidate: &[u8],
    mut patches: Vec<(u64, u64)>,
) -> Result<(), RelocationFreeTextSectionPlacementError> {
    if source.len() != candidate.len() {
        return Err(RelocationFreeTextSectionPlacementError::ArtifactMismatch);
    }
    patches.sort_unstable();
    let mut cursor = 0;
    for (start, end) in patches {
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

#[allow(clippy::too_many_arguments)]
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

#[allow(clippy::too_many_arguments)]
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
