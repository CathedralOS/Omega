// Projects resolved machine instructions and their fixups from unframed
// selected-form row coordinates into framed function coordinates. For each
// function (in parallel across `worker_budget` workers when there are at least
// two functions), we feed blocks through `FrameWriter` to splice prologue and
// epilogue bytes, shift instruction-relative fixups by the framed offset,
// optionally reorder blocks with `pgo_layout`, optionally run `post_alloc_opt`
// (skipped for checked-assembly functions so hand-verified sequences are never
// rewritten), and finish by patching intra-function branches via
// `frame_application::patch_branches`. When `retain_original` is set, we also
// emit an unframed copy through an empty `FrameWriter` for validator replay.
//
// Scope boundary: this module stops at per-function fragments with resolved
// intra-function branches. Placing functions into a `.text` section and
// resolving inter-function or external relocations belong to `text_placement`
// and `body_object`.
//
// Provenance: independent unframed-fragment validation lives in `validate.rs`,
// and unit tests for emission and lookup live in `tests.rs`.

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
    pub application: machine_code::FunctionFragmentFrameApplication, // Framed fragments paired with applied prologue/epilogue spans.
    pub unframed: Option<FunctionFragmentEmissionPlan>, // Present only when `retain_original` is set for validator replay.
    pub branches: Vec<FunctionFrameBranchOrigins>, // Populated only when `check_branches` is requested.
}

pub(super) fn emit_functions(
    program: &ResolvedMachineProgram,
    retain_original: bool,
    check_branches: bool,
) -> Result<FramedFunctions, FunctionTextLayoutError> {
    let selected = &program.fragment_origins;
    let layout = &program.layout;
    if selected.target != layout.target
        || layout.selected != selected.selected
        || selected.functions.len() != layout.functions.len()
        || program.context.publication.record().selected != selected.selected
        || program.context.machine.selected != selected.selected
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
    let aligned_roster = selected
        .functions
        .windows(2)
        .all(|pair| pair[0].machine < pair[1].machine)
        && selected
            .functions
            .iter()
            .zip(&layout.functions)
            .zip(&protocol.functions)
            .all(|((s, l), p)| s.machine == l.machine && s.machine == p.machine);
    let (layout_by_machine, protocol_by_machine, selected_machines) = if aligned_roster {
        (None, None, None)
    } else {
        let mut layout_by_machine: Vec<_> = layout
            .functions
            .iter()
            .map(|resolved| (resolved.machine, resolved))
            .collect();
        layout_by_machine.sort_by_key(|(machine, _)| *machine);
        layout_by_machine.dedup_by_key(|(machine, _)| *machine);
        let mut protocol_by_machine: Vec<_> = protocol
            .functions
            .iter()
            .map(|row| (row.machine, row))
            .collect();
        protocol_by_machine.sort_unstable_by_key(|(machine, _)| *machine);
        let mut selected_machines: Vec<_> = selected.functions.iter().map(|f| f.machine).collect();
        selected_machines.sort_unstable();
        selected_machines.dedup();
        (
            Some(layout_by_machine),
            Some(protocol_by_machine),
            Some(selected_machines),
        )
    };
    let frame_aligned = program.frame.functions.len() == selected.functions.len()
        && selected
            .functions
            .iter()
            .zip(&program.frame.functions)
            .all(|(s, f)| s.machine == f.machine);
    let frame_sorted =
        !frame_aligned && program.frame.functions.is_sorted_by_key(|row| row.machine);
    let frame_by_machine = (!frame_aligned && !frame_sorted).then(|| {
        let mut rows: Vec<_> = program
            .frame
            .functions
            .iter()
            .map(|row| (row.machine, row))
            .collect();
        rows.sort_unstable_by_key(|(machine, _)| *machine);
        rows
    });
    let selections = program.context.publication.selections();
    let adjacent_tails = crate::text_placement::allows_adjacent_tails(program);
    let run_pgo_layout = selections.contains(optimization_core::Optimization::PgoBlockLayout);
    let run_post_alloc_peephole =
        selections.contains(optimization_core::Optimization::PostAllocPeephole);
    let ipra_callees = if run_post_alloc_peephole
        && selected.target.architecture == target::Architecture::Aarch64
        && selected.functions.len() >= 2
        && selections.contains(optimization_core::Optimization::InterproceduralRegisterAllocation)
    {
        collect_origin_direct_callees(&selected.functions)
    } else {
        Vec::new()
    };
    let pgo_profile = if run_pgo_layout
        || worker_budget::experiment::<optimization_core::emission::Comparison>().is_some()
    {
        crate::pgo_layout::PgoProfile::from_env()
    } else {
        crate::pgo_layout::PgoProfile::empty()
    };
    let emit_one = |scratch: &mut crate::post_alloc_opt::PostAllocScratch,
                    (index, (function, controls)): (
        usize,
        (&FragmentFunctionOrigin, &machine_code::EncodedControlIndex),
    )| {
        let resolved = if aligned_roster {
            &layout.functions[index]
        } else {
            let layout_by_machine = layout_by_machine.as_deref().unwrap_or(&[]);
            layout_by_machine
                .binary_search_by_key(&function.machine, |(machine, _)| *machine)
                .map(|pos| layout_by_machine[pos].1)
                .map_err(|_| ResolvedFragmentEmissionError::MissingFunction(function.machine))?
        };
        let row = if aligned_roster {
            &protocol.functions[index]
        } else {
            let protocol_by_machine = protocol_by_machine.as_deref().unwrap_or(&[]);
            match protocol_by_machine
                .binary_search_by_key(&function.machine, |(machine, _)| *machine)
            {
                Ok(pos) => {
                    let duplicate = (pos > 0 && protocol_by_machine[pos - 1].0 == function.machine)
                        || (pos + 1 < protocol_by_machine.len()
                            && protocol_by_machine[pos + 1].0 == function.machine);
                    if duplicate {
                        return Err(FrameError::FunctionRosterMismatch.into());
                    }
                    protocol_by_machine[pos].1
                }
                Err(_) => return Err(FrameError::MissingFunction(function.machine).into()),
            }
        };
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
        let original = if retain_original {
            let writer = FrameWriter::new(function.machine, resolved.byte_count, &[], &[])?;
            Some(emit_function(function, resolved, writer)?.0)
        } else {
            None
        };
        let mut resolved_controls = if run_pgo_layout {
            crate::pgo_layout::reorder_function_fragment(
                &mut fragment,
                &mut frame.epilogues,
                selected.target.architecture,
                controls,
                &pgo_profile,
            )?
        } else {
            crate::pgo_layout::ResolvedControls::unchanged(controls)
        };
        let frame_layout = if frame_aligned {
            Some(&program.frame.functions[index])
        } else if frame_sorted {
            program
                .frame
                .functions
                .binary_search_by_key(&function.machine, |row| row.machine)
                .ok()
                .map(|pos| &program.frame.functions[pos])
        } else {
            let frame_by_machine = frame_by_machine.as_deref().unwrap_or(&[]);
            frame_by_machine
                .binary_search_by_key(&function.machine, |(machine, _)| *machine)
                .ok()
                .map(|pos| frame_by_machine[pos].1)
        };
        // Checked-assembly functions (`assembly_return` or `assembly_hardware_entry`)
        // carry exact hand-verified machine sequences that post-alloc rewrites must not alter.
        let is_checked_assembly = program
            .context
            .contracts
            .function_abi(function.machine)
            .is_some_and(|abi| {
                abi.assembly_return.is_some() || abi.assembly_hardware_entry.is_some()
            });
        if run_post_alloc_peephole && !is_checked_assembly {
            crate::post_alloc_opt::optimize_function_fragment_with_scratch(
                &mut fragment,
                &mut frame.epilogues,
                selected.target.architecture,
                Some(crate::post_alloc_opt::PlacementContext {
                    controls: &mut resolved_controls,
                    contracts: Some(&program.context.contracts),
                    next_machine: selected
                        .functions
                        .get(index + 1)
                        .filter(|_| adjacent_tails)
                        .map(|next| next.machine),
                    preserve_unwritten_volatiles: ipra_callees
                        .binary_search(&function.machine)
                        .is_ok(),
                }),
                frame_layout,
                scratch,
            )?;
        }
        let branch_origins = check_branches
            .then(|| crate::frame_application::branch_origins(&fragment, &resolved_controls));
        crate::frame_application::patch_branches(
            &mut fragment,
            &mut frame.epilogues,
            selected.target.architecture,
            &resolved_controls,
        )?;
        if let Some(state) = worker_budget::experiment::<optimization_core::emission::Comparison>()
            && state.measuring(fragment.machine.get())
        {
            state.record(
                fragment.machine.get(),
                crate::post_alloc_opt::cost::estimate(&fragment, &pgo_profile),
            );
        }
        Ok::<_, FunctionTextLayoutError>((fragment, frame, branch_origins, original))
    };
    let emitted = if worker_budget::current_workers() > 1 && selected.functions.len() >= 2 {
        use worker_budget::prelude::*;
        selected
            .functions
            .par_iter()
            .zip(program.control_alternatives.par_iter())
            .enumerate()
            .map_init(crate::post_alloc_opt::PostAllocScratch::default, emit_one)
            .collect::<Result<Vec<_>, _>>()?
    } else {
        let mut scratch = crate::post_alloc_opt::PostAllocScratch::default();
        selected
            .functions
            .iter()
            .zip(&program.control_alternatives[..])
            .enumerate()
            .map(|item| emit_one(&mut scratch, item))
            .collect::<Result<Vec<_>, _>>()?
    };
    let mut fragments = FunctionFragmentEmissionPlan {
        psi: selected.psi,
        work_schedule: selected.work_schedule,
        selected: selected.selected.clone(),
        target: selected.target,
        entry: selected.entry,
        functions: Vec::with_capacity(selected.functions.len()),
    };
    let mut unframed = retain_original.then(|| fragments.clone());
    let mut branches = Vec::with_capacity(if check_branches {
        selected.functions.len()
    } else {
        0
    });
    let mut frames = Vec::with_capacity(selected.functions.len());
    for (fragment, frame, branch_origins, original) in emitted {
        if let Some(origins) = branch_origins {
            branches.push(origins);
        }
        if let (Some(unframed_plan), Some(orig)) = (&mut unframed, original) {
            unframed_plan.functions.push(orig);
        }
        fragments.functions.push(fragment);
        frames.push(frame);
    }
    if let Some(selected_machines) = selected_machines.as_deref()
        && protocol
            .functions
            .iter()
            .any(|row| selected_machines.binary_search(&row.machine).is_err())
    {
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

fn collect_origin_direct_callees(
    functions: &[FragmentFunctionOrigin],
) -> Vec<semantic_vocabulary::MachineId> {
    let mut callees = Vec::new();
    for function in functions {
        for block in &function.blocks {
            for instruction in &block.instructions {
                if let Ok(control) = instruction.control()
                    && let Some(callee) = crate::post_alloc_opt::direct_internal_callee(control)
                    && callee != function.machine
                {
                    callees.push(callee);
                }
            }
        }
    }
    callees.sort_unstable();
    callees.dedup();
    callees
}

pub(super) enum BlockOriginLookup<'a> {
    DirectSorted(&'a [machine_code::fragment_origins::FragmentBlockOrigin]), // Sorted by `SelectedBlockId`; probes `id.0` first, then binary-searches.
    SmallLinear(&'a [machine_code::fragment_origins::FragmentBlockOrigin]), // Unsorted with <= 8 blocks; linear scan avoids index allocation.
    SortedIndex {
        blocks: &'a [machine_code::fragment_origins::FragmentBlockOrigin],
        index: Vec<(selected_instructions::SelectedBlockId, usize)>, // `(block_id, original_index)` sorted for binary search.
    },
}

impl<'a> BlockOriginLookup<'a> {
    pub(super) fn build(blocks: &'a [machine_code::fragment_origins::FragmentBlockOrigin]) -> Self {
        if blocks.is_sorted_by_key(|block| block.id) {
            return Self::DirectSorted(blocks);
        }
        if blocks.len() <= 8 {
            return Self::SmallLinear(blocks);
        }
        let mut index: Vec<(selected_instructions::SelectedBlockId, usize)> = blocks
            .iter()
            .enumerate()
            .map(|(block_index, block)| (block.id, block_index))
            .collect();
        index.sort_unstable_by_key(|&(id, block_index)| (id, block_index));
        Self::SortedIndex { blocks, index }
    }

    pub(super) fn lookup(
        &self,
        id: selected_instructions::SelectedBlockId,
    ) -> Option<&'a machine_code::fragment_origins::FragmentBlockOrigin> {
        match self {
            Self::DirectSorted(blocks) => {
                let direct = id.0 as usize;
                if let Some(block) = blocks.get(direct)
                    && block.id == id
                    && (direct == 0 || blocks[direct - 1].id != id)
                {
                    return Some(block);
                }
                let pos = blocks.partition_point(|block| block.id < id);
                blocks.get(pos).filter(|block| block.id == id)
            }
            Self::SmallLinear(blocks) => blocks.iter().find(|block| block.id == id),
            Self::SortedIndex { blocks, index } => {
                let pos = index.partition_point(|&(candidate, _)| candidate < id);
                let &(found_id, block_index) = index.get(pos)?;
                (found_id == id).then_some(&blocks[block_index])
            }
        }
    }
}

pub(super) fn find_block_origin<'a>(
    selected: &'a FragmentFunctionOrigin,
    block_index: usize,
    id: selected_instructions::SelectedBlockId,
    lookup: &mut Option<BlockOriginLookup<'a>>,
) -> Result<&'a machine_code::fragment_origins::FragmentBlockOrigin, ResolvedFragmentEmissionError>
{
    if let Some(candidate) = selected.blocks.get(block_index)
        && candidate.id == id
    {
        return Ok(candidate);
    }
    lookup
        .get_or_insert_with(|| BlockOriginLookup::build(&selected.blocks))
        .lookup(id)
        .ok_or(ResolvedFragmentEmissionError::MissingBlock(id))
}

pub(super) fn emit_function(
    selected: &FragmentFunctionOrigin,
    resolved: &ResolvedSelectedFunctionLayout,
    mut writer: FrameWriter<'_>,
) -> Result<(FunctionFragment, machine_code::FunctionAppliedFrameProtocol), FunctionTextLayoutError>
{
    let mut blocks = Vec::with_capacity(resolved.blocks.len());
    let mut block_lookup = None;
    for (block_index, block) in resolved.blocks.iter().enumerate() {
        blocks.push(emit_block(
            selected,
            block_index,
            block,
            &mut block_lookup,
            &mut writer,
        )?);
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

fn emit_block<'a>(
    selected: &'a FragmentFunctionOrigin,
    block_index: usize,
    resolved: &ResolvedSelectedBlockLayout,
    block_lookup: &mut Option<BlockOriginLookup<'a>>,
    writer: &mut FrameWriter<'_>,
) -> Result<FunctionFragmentBlockSpan, FunctionTextLayoutError> {
    if writer.source_offset != resolved.offset {
        return Err(ResolvedFragmentEmissionError::RootMismatch.into());
    }
    let block_start = writer.bytes.len() as u64;
    let selected_block = find_block_origin(selected, block_index, resolved.block, block_lookup)?;
    let mut instructions = Vec::with_capacity(resolved.instructions.len());
    let mut selected_instructions = selected_block.instructions.iter();
    for (index, row) in resolved.instructions.iter().enumerate() {
        let instruction = selected_instructions.next().ok_or(
            ResolvedFragmentEmissionError::MissingInstruction(row.instruction),
        )?;
        if writer.source_offset != row.offset {
            return Err(ResolvedFragmentEmissionError::RootMismatch.into());
        }
        let control = instruction.control()?;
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
    let control = instruction.control()?.clone();
    let internal_machine_fixup = translate_fixup(row, instruction, offset)?;
    let import_free = instruction.import_free()?;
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
        provenance: instruction.provenance_clone(),
        control,
    })
}

fn translate_byte_literal_fixup(
    row: &ResolvedSelectedFormRow,
    instruction: &FragmentInstructionOrigin,
    offset: u64,
) -> Result<Option<machine_code::FunctionFragmentImageAddressFixup>, ResolvedFragmentEmissionError>
{
    let reference = instruction.image_reference();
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
        if instruction.callee().is_some() {
            return Err(ResolvedFragmentEmissionError::RootMismatch);
        }
        return Ok(None);
    };
    let callee = instruction
        .callee()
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
    let Some(fixup) = row.normalized_foreign_call_fixup.as_ref() else {
        if instruction.foreign().is_some() {
            return Err(ResolvedFragmentEmissionError::RootMismatch);
        }
        return Ok(None);
    };
    let Some((boundary, ordinal)) = instruction.foreign() else {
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
