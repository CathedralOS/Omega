//! Project resolved instructions and their fixups directly into framed function coordinates.
use machine_code::fragment_origins::{
    FragmentFunctionOrigin, FragmentInstructionOrigin, FragmentOrigins,
};

fn fragment_call_state(
    state: SelectedFormNormalizedForeignCallFixupState,
) -> FunctionFragmentNormalizedForeignCallFixupState {
    match state {
        SelectedFormNormalizedForeignCallFixupState::UnresolvedImportFieldV1 => {
            FunctionFragmentNormalizedForeignCallFixupState::UnresolvedImportFieldV1
        }
        SelectedFormNormalizedForeignCallFixupState::UnresolvedFixedActivationFieldV1 => {
            FunctionFragmentNormalizedForeignCallFixupState::UnresolvedFixedActivationFieldV1
        }
    }
}

use machine_code::{
    FunctionFragment, FunctionFragmentBlockSpan, FunctionFragmentEmissionPlan,
    FunctionFragmentInstructionSpan, FunctionFragmentInternalMachineFixup,
    FunctionFragmentInternalMachineFixupState, FunctionFragmentNormalizedForeignCallFixup,
    FunctionFragmentNormalizedForeignCallFixupState, ResolvedMachineLayout, ResolvedMachineProgram,
    ResolvedSelectedBlockLayout, ResolvedSelectedFormRow, ResolvedSelectedFunctionLayout,
    SelectedFormInternalMachineFixupState, SelectedFormNormalizedForeignCallFixupState,
};
use std::sync::Arc;

pub(crate) use machine_code::fragment_origins::ResolvedFragmentEmissionError;

use crate::FunctionTextLayoutError;
use crate::frame_application::{FrameWriter, FunctionFragmentFrameApplicationError as FrameError};
use crate::relative_branches::FunctionFrameBranchOrigins;

impl From<ResolvedFragmentEmissionError> for FunctionTextLayoutError {
    fn from(error: ResolvedFragmentEmissionError) -> Self {
        Self::Fragment(error)
    }
}

impl From<FrameError> for FunctionTextLayoutError {
    fn from(error: FrameError) -> Self {
        Self::Frame(error)
    }
}

pub(super) struct FramedFunctions {
    pub application: machine_code::FunctionFragmentFrameApplication,
    pub unframed: Option<FunctionFragmentEmissionPlan>,
    pub branches: Vec<FunctionFrameBranchOrigins>,
}

pub(super) fn emit_functions(
    program: &ResolvedMachineProgram,
    retain_original: bool,
    check_branches: bool,
) -> Result<FramedFunctions, FunctionTextLayoutError> {
    let selected = &program.fragment_origins;
    let layout = &program.layout;
    if selected.target != layout.target
        || layout.machine.selected != selected.selected
        || selected.functions.len() != layout.functions.len()
        || program.context.publication.record().selected != selected.selected
        || program.context.machine.plan.selected != selected.selected
    {
        return Err(ResolvedFragmentEmissionError::RootMismatch.into());
    }
    let protocol = &program.protocol;
    if selected.target != protocol.target {
        return Err(FrameError::RootMismatch.into());
    }
    if selected.functions.len() != protocol.functions.len()
        || selected.functions.len() != program.control_alternatives.len()
    {
        return Err(FrameError::FunctionRosterMismatch.into());
    }
    let mut fragments = FunctionFragmentEmissionPlan {
        psi: selected.psi,
        work_schedule: selected.work_schedule,
        selected: Arc::clone(&selected.selected),
        target: selected.target,
        entry: selected.entry,
        functions: Vec::with_capacity(selected.functions.len()),
    };
    let mut unframed = retain_original.then(|| fragments.clone());
    let mut branches = Vec::new();
    let mut frames = Vec::with_capacity(selected.functions.len());
    for (function, controls) in selected
        .functions
        .iter()
        .zip(&program.control_alternatives[..])
    {
        let resolved = layout.function(function.machine).ok_or(
            ResolvedFragmentEmissionError::MissingFunction(function.machine),
        )?;
        let row = crate::frame_application::unique_protocol(protocol, function.machine)?;
        let prologue = row
            .prologue
            .bytes(&protocol.bytes)
            .ok_or(FrameError::InvalidProtocolSpan(function.machine))?;
        let epilogue = row
            .epilogue
            .bytes(&protocol.bytes)
            .ok_or(FrameError::InvalidProtocolSpan(function.machine))?;
        let writer = FrameWriter::new(function.machine, resolved.byte_count, prologue, epilogue)?;
        let (mut fragment, mut frame) = emit_function(function, resolved, writer)?;
        if check_branches {
            branches.push(crate::frame_application::branch_origins(
                &fragment, controls,
            ));
        }
        if let Some(original) = &mut unframed {
            let writer = FrameWriter::new(function.machine, resolved.byte_count, &[], &[])?;
            original
                .functions
                .push(emit_function(function, resolved, writer)?.0);
        }
        crate::frame_application::patch_branches(
            &mut fragment,
            &mut frame.epilogues,
            selected.target.architecture,
            controls,
        )?;
        fragments.functions.push(fragment);
        frames.push(frame);
    }
    if protocol.functions.iter().any(|row| {
        !selected
            .functions
            .iter()
            .any(|function| function.machine == row.machine)
    }) {
        return Err(FrameError::FunctionRosterMismatch.into());
    }
    Ok(FramedFunctions {
        application: machine_code::FunctionFragmentFrameApplication {
            fragments,
            functions: frames,
        },
        unframed,
        branches,
    })
}

pub(super) fn emit_function(
    selected: &FragmentFunctionOrigin,
    resolved: &ResolvedSelectedFunctionLayout,
    mut writer: FrameWriter<'_>,
) -> Result<(FunctionFragment, machine_code::FunctionAppliedFrameProtocol), FunctionTextLayoutError>
{
    let mut blocks = Vec::with_capacity(resolved.blocks.len());
    for block in &resolved.blocks {
        blocks.push(emit_block(selected, block, &mut writer)?);
    }
    if writer.source_offset != resolved.byte_count {
        return Err(ResolvedFragmentEmissionError::RootMismatch.into());
    }
    Ok((
        FunctionFragment {
            machine: selected.machine,
            attachment: selected.attachment,
            provenance: selected.provenance.clone(),
            byte_count: writer.bytes.len() as u64,
            bytes: writer.bytes,
            blocks,
        },
        writer.frame,
    ))
}

fn emit_block(
    selected: &FragmentFunctionOrigin,
    resolved: &ResolvedSelectedBlockLayout,
    writer: &mut FrameWriter<'_>,
) -> Result<FunctionFragmentBlockSpan, FunctionTextLayoutError> {
    if writer.source_offset != resolved.offset {
        return Err(ResolvedFragmentEmissionError::RootMismatch.into());
    }
    let block_start = writer.bytes.len() as u64;
    let selected_block = selected
        .block(resolved.block)
        .ok_or(ResolvedFragmentEmissionError::MissingBlock(resolved.block))?;
    let mut instructions = Vec::with_capacity(resolved.instructions.len());
    let mut selected_instructions = selected_block.instructions.iter();
    for (index, row) in resolved.instructions.iter().enumerate() {
        let instruction = selected_instructions.next().ok_or(
            ResolvedFragmentEmissionError::MissingInstruction(row.instruction),
        )?;
        if writer.source_offset != row.offset {
            return Err(ResolvedFragmentEmissionError::RootMismatch.into());
        }
        let control = instruction.control.as_ref().map_err(Clone::clone)?;
        let offset = writer.write(
            resolved.block,
            row.instruction,
            control,
            &row.bytes,
            index + 1 == resolved.instructions.len(),
        )?;
        instructions.push(emit_instruction(instruction, row, offset)?);
    }
    if selected_instructions.next().is_some()
        || writer.source_offset.checked_sub(resolved.offset) != Some(resolved.byte_count)
    {
        return Err(ResolvedFragmentEmissionError::RootMismatch.into());
    }
    Ok(FunctionFragmentBlockSpan {
        block: resolved.block,
        offset: block_start,
        byte_count: writer.bytes.len() as u64 - block_start,
        instructions,
    })
}

fn emit_instruction(
    instruction: &FragmentInstructionOrigin,
    row: &ResolvedSelectedFormRow,
    offset: u64,
) -> Result<FunctionFragmentInstructionSpan, ResolvedFragmentEmissionError> {
    if instruction.id != row.instruction {
        return Err(ResolvedFragmentEmissionError::MissingInstruction(
            row.instruction,
        ));
    }
    let control = instruction.control.clone()?;
    let internal_machine_fixup = translate_fixup(row, instruction, offset)?;
    let import_free = instruction.import_free.clone()?;
    let normalized_foreign_call_fixup =
        translate_foreign_fixup(row, instruction, import_free, offset)?;
    let image_address_fixup = translate_byte_literal_fixup(row, instruction, offset)?;
    Ok(FunctionFragmentInstructionSpan {
        instruction: row.instruction,
        alternative: row.alternative,
        offset,
        bytes: row.bytes.clone(),
        branch: row.branch.clone(),
        internal_machine_fixup: internal_machine_fixup.map(Box::new),
        normalized_foreign_call_fixup: normalized_foreign_call_fixup.map(Box::new),
        image_address_fixup: image_address_fixup.map(Box::new),
        provenance: instruction.provenance.clone(),
        control,
    })
}

fn translate_byte_literal_fixup(
    row: &ResolvedSelectedFormRow,
    instruction: &FragmentInstructionOrigin,
    offset: u64,
) -> Result<Option<machine_code::FunctionFragmentImageAddressFixup>, ResolvedFragmentEmissionError>
{
    let reference = instruction.image_reference;
    match (row.image_address_fixup(), reference) {
        (None, None) => Ok(None),
        (Some(fixup), Some(reference)) if fixup.reference == reference && row.branch.is_none() => {
            Ok(Some(machine_code::FunctionFragmentImageAddressFixup {
                reference,
                fields: fixup
                    .fields
                    .shifted(offset)
                    .ok_or(ResolvedFragmentEmissionError::OffsetOverflow)?,
            }))
        }
        _ => Err(ResolvedFragmentEmissionError::RootMismatch),
    }
}

fn translate_fixup(
    row: &ResolvedSelectedFormRow,
    instruction: &FragmentInstructionOrigin,
    offset: u64,
) -> Result<Option<FunctionFragmentInternalMachineFixup>, ResolvedFragmentEmissionError> {
    let Some(fixup) = row.internal_machine_fixup() else {
        if instruction.callee.is_some() {
            return Err(ResolvedFragmentEmissionError::RootMismatch);
        }
        return Ok(None);
    };
    let callee = instruction
        .callee
        .ok_or(ResolvedFragmentEmissionError::RootMismatch)?;
    if fixup.state != SelectedFormInternalMachineFixupState::UnresolvedZeroFieldV1
        || fixup.callee != callee
        || row.branch.is_some()
    {
        return Err(ResolvedFragmentEmissionError::RootMismatch);
    }
    let translate = |field: u16| {
        offset
            .checked_add(u64::from(field))
            .ok_or(ResolvedFragmentEmissionError::OffsetOverflow)
    };
    Ok(Some(FunctionFragmentInternalMachineFixup {
        kind: fixup.kind,
        state: FunctionFragmentInternalMachineFixupState::UnresolvedZeroFieldV1,
        callee,
        opcode_function_offset: translate(fixup.opcode_row_offset)?,
        patch_function_offset: translate(fixup.patch_row_offset)?,
        reference_function_offset: translate(fixup.reference_row_offset)?,
        patch_byte_width: fixup.patch_byte_width,
        addend: fixup.addend,
    }))
}

fn translate_foreign_fixup(
    row: &ResolvedSelectedFormRow,
    instruction: &FragmentInstructionOrigin,
    import_free: bool,
    offset: u64,
) -> Result<Option<FunctionFragmentNormalizedForeignCallFixup>, ResolvedFragmentEmissionError> {
    if import_free {
        if row.normalized_foreign_call_fixup.is_some()
            || row.internal_machine_fixup.is_some()
            || row.branch.is_some()
        {
            return Err(ResolvedFragmentEmissionError::RootMismatch);
        }
        return Ok(None);
    }
    let Some(fixup) = row.normalized_foreign_call_fixup.clone() else {
        if instruction.foreign.is_some() {
            return Err(ResolvedFragmentEmissionError::RootMismatch);
        }
        return Ok(None);
    };
    let Some((boundary, ordinal)) = instruction.foreign else {
        return Err(ResolvedFragmentEmissionError::RootMismatch);
    };
    if fixup.boundary != boundary
        || fixup.ordinal != ordinal
        || row.branch.is_some()
        || row.internal_machine_fixup.is_some()
    {
        return Err(ResolvedFragmentEmissionError::RootMismatch);
    }
    let translate = |field: u16| {
        offset
            .checked_add(u64::from(field))
            .ok_or(ResolvedFragmentEmissionError::OffsetOverflow)
    };
    Ok(Some(FunctionFragmentNormalizedForeignCallFixup {
        kind: fixup.kind,
        state: fragment_call_state(fixup.state),
        boundary,
        ordinal,
        opcode_function_offset: translate(fixup.opcode_row_offset)?,
        patch_function_offset: translate(fixup.patch_row_offset)?,
        reference_function_offset: translate(fixup.reference_row_offset)?,
        patch_byte_width: fixup.patch_byte_width,
        addend: fixup.addend,
        callbacks: fixup
            .callbacks
            .iter()
            .map(|callback| {
                Ok(machine_code::FunctionFragmentCallbackMaterialization {
                    destination: callback.destination.clone(),
                    code_function_offset: translate(callback.code_row_offset)?,
                    code_byte_count: u64::from(callback.code_byte_count),
                    encoding: match callback.encoding {
                        machine_code::SelectedFormCallbackMaterializationEncoding::X86_64Relative32 {
                            patch_row_offset,
                        } => machine_code::FunctionFragmentCallbackMaterializationEncoding::X86_64Relative32 {
                            patch_function_offset: translate(patch_row_offset)?,
                        },
                        machine_code::SelectedFormCallbackMaterializationEncoding::Aarch64PageAddress {
                            page_patch_row_offset,
                            page_offset_patch_row_offset,
                        } => machine_code::FunctionFragmentCallbackMaterializationEncoding::Aarch64PageAddress {
                            page_patch_function_offset: translate(page_patch_row_offset)?,
                            page_offset_patch_function_offset: translate(
                                page_offset_patch_row_offset,
                            )?,
                        },
                    },
                })
            })
            .collect::<Result<Vec<_>, _>>()?,
    }))
}

mod validate;
pub(crate) use validate::validate_resolved_function_fragments;

#[cfg(test)]
mod tests;
