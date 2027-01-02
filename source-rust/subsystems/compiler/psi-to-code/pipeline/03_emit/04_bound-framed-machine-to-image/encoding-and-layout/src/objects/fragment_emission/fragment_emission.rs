// Projects resolved machine instructions and their fixups from unframed
// selected-form row coordinates into framed function coordinates. For each
// function in a contiguous worker range, we feed blocks through `FrameWriter` to splice prologue and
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

#[cfg(test)]
use machine_code::ResolvedSelectedBlockLayout;
use machine_code::{
    FunctionFragment, FunctionFragmentBlockSpan, FunctionFragmentEmissionPlan,
    FunctionFragmentInstructionSpan, FunctionFragmentInternalMachineFixup,
    FunctionFragmentInternalMachineFixupState, FunctionFragmentNormalizedForeignCallFixup,
    FunctionFragmentNormalizedForeignCallFixupState, ResolvedMachineLayout, ResolvedMachineProgram,
    ResolvedSelectedFormRow, ResolvedSelectedFunctionLayout, SelectedFormInternalMachineFixupState,
    SelectedFormNormalizedForeignCallFixupState,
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
    pub pcc_witnesses: std::sync::Arc<[crate::pcc_witness::StreamedFunctionWitness]>, // Flat POD per-function lowering witnesses captured right after post-alloc & branch patching.
}

pub(super) fn emit_functions(
    program: ResolvedMachineProgram,
    retain_original: bool,
    check_branches: bool,
) -> Result<FramedFunctions, FunctionTextLayoutError> {
    let source = &program.source;
    let selected_handle =
        selected_instructions::SelectedInstructionPlanHandle::of(&source.machine.selected);
    let layout = &program.layout;
    if source.target != layout.target
        || layout.selected != selected_handle
        || source.functions.len() != layout.functions.len()
        || program.context.publication.record().selected != selected_handle
        || program.context.machine.selected != selected_handle
    {
        return Err(ResolvedFragmentEmissionError::RootMismatch.into());
    }
    let protocol = &program.protocol;
    if source.target != protocol.target {
        return Err(FrameError::RootMismatch.into());
    }
    if source.functions.len() != protocol.functions.len()
        || source.functions.len() != program.control_alternatives.len()
    {
        return Err(FrameError::FunctionRosterMismatch.into());
    }
    let aligned_roster = source
        .functions
        .iter()
        .zip(source.functions.iter().skip(1))
        .all(|(left, right)| left.machine < right.machine)
        && source
            .functions
            .iter()
            .zip(&layout.functions)
            .zip(&protocol.functions)
            .all(
                |((selected_function, layout_function), protocol_function)| {
                    selected_function.machine == layout_function.machine
                        && selected_function.machine == protocol_function.machine
                },
            );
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
        let mut selected_machines: Vec<_> = source
            .functions
            .iter()
            .map(|function| function.machine)
            .collect();
        selected_machines.sort_unstable();
        selected_machines.dedup();
        (
            Some(layout_by_machine),
            Some(protocol_by_machine),
            Some(selected_machines),
        )
    };
    let frame_aligned = program.frame.functions.len() == source.functions.len()
        && source.functions.iter().zip(&program.frame.functions).all(
            |(selected_function, frame_function)| {
                selected_function.machine == frame_function.machine
            },
        );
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
    let adjacent_tails = crate::text_placement::allows_adjacent_tails(&program);
    let run_pgo_layout = selections.contains(optimization_core::Optimization::PgoBlockLayout);
    let run_post_alloc_peephole =
        selections.contains(optimization_core::Optimization::PostAllocPeephole);
    let ipra_callees = if run_post_alloc_peephole
        && matches!(
            source.target.architecture,
            target::Architecture::Aarch64 | target::Architecture::X86_64
        )
        && source.functions.len() >= 2
        && selections.contains(optimization_core::Optimization::InterproceduralRegisterAllocation)
    {
        collect_selected_direct_callees(&source.functions)
    } else {
        Vec::new()
    };
    let run_ipra =
        selections.contains(optimization_core::Optimization::InterproceduralRegisterAllocation);
    let pgo_profile = program.context.contracts.pgo_profile().clone();
    use worker_budget::prelude::*;
    let count = source.functions.len();
    let target = source.target;
    let mut fragments = FunctionFragmentEmissionPlan {
        psi: source.psi,
        work_schedule: source.work_schedule,
        selected: selected_handle,
        target,
        entry: source.entry,
        functions: Vec::with_capacity(count),
    };
    // Transfer individual handles to contiguous jobs. Release the physical
    // rows and both paged roster owners before building any fragment bytes.
    let width = count.div_ceil(worker_budget::current_workers()).max(1);
    let mut jobs = Vec::with_capacity(count.div_ceil(width));
    for start in (0..count).step_by(width) {
        let end = (start + width).min(count);
        let mut functions = Vec::with_capacity(end - start);
        for index in start..end {
            let function = source
                .functions
                .shared_at(index)
                .ok_or(FrameError::FunctionRosterMismatch)?;
            let next = source
                .functions
                .get(index + 1)
                .filter(|_| adjacent_tails)
                .map(|row| row.machine);
            functions.push((index, function, next));
        }
        jobs.push(functions);
    }
    let machine_plan = std::sync::Arc::clone(&program.source.machine);
    let physical_model = program.context.physical();
    drop(program.source);
    drop(program.encoding);
    let emit_one = |scratch: &mut crate::post_alloc_opt::PostAllocScratch,
                    pgo_scratch: &mut crate::pgo_layout::PgoScratch,
                    next_machine: Option<semantic_vocabulary::MachineId>,
                    (index, (function, controls)): (
        usize,
        (
            &selected_instructions::SelectedFunction,
            &machine_code::EncodedControlIndex,
        ),
    )| {
        let resolved = if aligned_roster {
            &layout.functions[index]
        } else {
            let layout_by_machine = layout_by_machine.as_deref().unwrap_or(&[]);
            layout_by_machine
                .binary_search_by_key(&function.machine, |(machine, _)| *machine)
                .map(|position| layout_by_machine[position].1)
                .map_err(|_| ResolvedFragmentEmissionError::MissingFunction(function.machine))?
        };
        let row = if aligned_roster {
            &protocol.functions[index]
        } else {
            let protocol_by_machine = protocol_by_machine.as_deref().unwrap_or(&[]);
            match protocol_by_machine
                .binary_search_by_key(&function.machine, |(machine, _)| *machine)
            {
                Ok(position) => {
                    let duplicate = (position > 0
                        && protocol_by_machine[position - 1].0 == function.machine)
                        || (position + 1 < protocol_by_machine.len()
                            && protocol_by_machine[position + 1].0 == function.machine);
                    if duplicate {
                        return Err(FrameError::FunctionRosterMismatch.into());
                    }
                    protocol_by_machine[position].1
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
        let frame_layout = if frame_aligned {
            Some(&program.frame.functions[index])
        } else if frame_sorted {
            program
                .frame
                .functions
                .binary_search_by_key(&function.machine, |row| row.machine)
                .ok()
                .map(|position| &program.frame.functions[position])
        } else {
            let frame_by_machine = frame_by_machine.as_deref().unwrap_or(&[]);
            frame_by_machine
                .binary_search_by_key(&function.machine, |(machine, _)| *machine)
                .ok()
                .map(|position| frame_by_machine[position].1)
        };
        let dit_foreign_wrap =
            crate::frame_application::Aarch64DitForeignCallWrap::for_aarch64_dit_slot(
                target.architecture,
                frame_layout.and_then(|layout| layout.aarch64_dit_save_offset_bytes),
            )?;
        let writer = FrameWriter::new(function.machine, resolved.byte_count, prologue, epilogue)?
            .with_aarch64_dit_foreign_call_wrap(dit_foreign_wrap);
        let (mut fragment, mut frame) =
            emit_function_from_selected(function, resolved, Vec::new(), writer)?;
        let original = if retain_original {
            let writer = FrameWriter::new(function.machine, resolved.byte_count, &[], &[])?;
            Some(emit_function_from_selected(function, resolved, Vec::new(), writer)?.0)
        } else {
            None
        };
        // Checked-assembly functions (`assembly_verbatim`, `assembly_return`, or
        // `assembly_hardware_entry`) carry exact hand-verified machine sequences
        // that PGO layout and post-alloc rewrites must not alter.
        let is_checked_assembly = program
            .context
            .contracts
            .function_abi(function.machine)
            .is_some_and(|abi| {
                abi.assembly_verbatim
                    || abi.assembly_return.is_some()
                    || abi.assembly_hardware_entry.is_some()
            });
        let mut resolved_controls = if run_pgo_layout && !is_checked_assembly {
            pgo_scratch.reorder_function_fragment(
                &mut fragment,
                &mut frame.epilogues,
                target.architecture,
                controls,
                &pgo_profile,
            )?
        } else {
            crate::pgo_layout::ResolvedControls::unchanged(controls)
        };
        let has_secret_registers =
            function.payloads.has_secret_registers() || function.has_explicit_aarch64_timing_ops();
        let mut peephole_rewritten: Vec<bool> = Vec::new();
        if run_post_alloc_peephole && !is_checked_assembly && !has_secret_registers {
            scratch.emit.snapshot(&fragment);
            let changed = scratch.optimize_function_fragment_tracked(
                &mut fragment,
                &mut frame.epilogues,
                target.architecture,
                Some(crate::post_alloc_opt::PlacementContext {
                    controls: &mut resolved_controls,
                    contracts: Some(&program.context.contracts),
                    value_ranges: None,
                    next_machine,
                    preserve_unwritten_volatiles: ipra_callees
                        .binary_search(&function.machine)
                        .is_ok(),
                    ipra_enabled: run_ipra,
                }),
                frame_layout,
            )?;
            if changed {
                scratch.emit.compare(&fragment, &mut peephole_rewritten);
            }
        }
        let branch_origins = check_branches
            .then(|| crate::frame_application::branch_origins(&fragment, &resolved_controls));
        crate::frame_application::patch_branches(
            &mut fragment,
            &mut frame.epilogues,
            target.architecture,
            &resolved_controls,
        )?;
        if target.architecture == target::Architecture::Aarch64 {
            crate::encoding::body::frame_protocol::verify_final_aarch64_timing_state(
                &fragment,
                &frame,
                program.context.contracts.aarch64_disabled_features(),
                frame_layout.and_then(|layout| layout.aarch64_dit_save_offset_bytes),
                function.payloads.has_secret_registers(),
            )?;
        }
        let pcc_witness = crate::pcc_witness::capture_function_witness(
            function,
            &program.context.contracts,
            machine_plan.functions().at(index),
            frame_layout,
            physical_model,
            &fragment,
            &frame,
            is_checked_assembly,
            target.architecture,
            &peephole_rewritten,
        )?;
        Ok::<_, FunctionTextLayoutError>((fragment, frame, branch_origins, original, pcc_witness))
    };
    let parts: Vec<_> = jobs
        .into_par_iter()
        .map(|functions| {
            let mut scratch = crate::post_alloc_opt::PostAllocScratch::default();
            let mut pgo_scratch = crate::pgo_layout::PgoScratch::default();
            functions
                .into_iter()
                .map(|(index, function, next)| {
                    // Only retained scratch is bounded. A giant function may
                    // grow every buffer before the next function starts.
                    if scratch.retained_bytes() + pgo_scratch.retained_bytes() > 256 * 1024 {
                        scratch = Default::default();
                        pgo_scratch = Default::default();
                    }
                    emit_one(
                        &mut scratch,
                        &mut pgo_scratch,
                        next,
                        (index, (&function, &program.control_alternatives[index])),
                    )
                })
                .collect::<Result<Vec<_>, _>>()
        })
        .collect();
    let mut unframed = retain_original.then(|| fragments.clone());
    let mut branches = Vec::with_capacity(if check_branches { count } else { 0 });
    let mut frames = Vec::with_capacity(count);
    let mut pcc_witnesses = Vec::with_capacity(count);
    for part in parts {
        for (fragment, frame, branch_origins, original, pcc_witness) in part? {
            if let Some(origins) = branch_origins {
                branches.push(origins);
            }
            if let (Some(unframed_plan), Some(orig)) = (&mut unframed, original) {
                unframed_plan.functions.push(orig);
            }
            fragments.functions.push(fragment);
            frames.push(frame);
            pcc_witnesses.push(pcc_witness);
        }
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
        pcc_witnesses: std::sync::Arc::from(pcc_witnesses),
    })
}

fn collect_selected_direct_callees(
    functions: &selected_instructions::SelectedFunctions,
) -> Vec<semantic_vocabulary::MachineId> {
    let mut callees = Vec::new();
    for summary in functions.call_summaries() {
        for &(callee, non_tail) in &summary.direct {
            if non_tail && callee != summary.machine {
                callees.push(callee);
            }
        }
    }
    callees.sort_unstable();
    callees.dedup();
    callees
}

/// Emit a framed `FunctionFragment`, moving `bytes` and `branch` out of `resolved`
/// when the caller no longer needs `resolved` (normal streaming builds with `!retain_readback`).
pub(crate) fn emit_function_from_selected_taking(
    selected: &selected_instructions::SelectedFunction,
    resolved: &mut ResolvedSelectedFunctionLayout,
    blocks: Vec<FunctionFragmentBlockSpan>,
    writer: FrameWriter<'_>,
) -> Result<(FunctionFragment, machine_code::FunctionAppliedFrameProtocol), FunctionTextLayoutError>
{
    emit_function_from_selected_impl(selected, Some(resolved), None, blocks, writer)
}

pub(crate) fn emit_function_from_selected(
    selected: &selected_instructions::SelectedFunction,
    resolved: &ResolvedSelectedFunctionLayout,
    blocks: Vec<FunctionFragmentBlockSpan>,
    writer: FrameWriter<'_>,
) -> Result<(FunctionFragment, machine_code::FunctionAppliedFrameProtocol), FunctionTextLayoutError>
{
    emit_function_from_selected_impl(selected, None, Some(resolved), blocks, writer)
}

fn emit_function_from_selected_impl(
    selected: &selected_instructions::SelectedFunction,
    mut taking: Option<&mut ResolvedSelectedFunctionLayout>,
    borrowed: Option<&ResolvedSelectedFunctionLayout>,
    mut blocks: Vec<FunctionFragmentBlockSpan>,
    mut writer: FrameWriter<'_>,
) -> Result<(FunctionFragment, machine_code::FunctionAppliedFrameProtocol), FunctionTextLayoutError>
{
    let (block_count, resolved_byte_count) = match (&taking, borrowed) {
        (Some(resolved), _) => (resolved.blocks.len(), resolved.byte_count),
        (None, Some(resolved)) => (resolved.blocks.len(), resolved.byte_count),
        (None, None) => unreachable!("either taking or borrowed layout must be supplied"),
    };
    let mut cursor = encoding_admission::fragment_origins::FunctionOriginCursor::new(selected);
    blocks.truncate(block_count);
    blocks.reserve(block_count - blocks.len());
    let mut block_position_index: Option<Vec<(selected_instructions::SelectedBlockId, usize)>> =
        None;
    for block_index in 0..block_count {
        let (resolved_block_id, resolved_block_offset, resolved_block_byte_count, row_count) =
            match (&taking, borrowed) {
                (Some(resolved), _) => {
                    let rb = &resolved.blocks[block_index];
                    (rb.block, rb.offset, rb.byte_count, rb.instructions.len())
                }
                (None, Some(resolved)) => {
                    let rb = &resolved.blocks[block_index];
                    (rb.block, rb.offset, rb.byte_count, rb.instructions.len())
                }
                (None, None) => unreachable!(),
            };
        let selected_block = if let Some(candidate) = selected
            .blocks
            .get(block_index)
            .filter(|block| block.id == resolved_block_id)
        {
            candidate
        } else {
            let index = block_position_index.get_or_insert_with(|| {
                let mut entries: Vec<_> = selected
                    .blocks
                    .iter()
                    .enumerate()
                    .map(|(position, block)| (block.id, position))
                    .collect();
                entries.sort_unstable_by_key(|&(id, _)| id);
                entries
            });
            let position = index.partition_point(|&(id, _)| id < resolved_block_id);
            match index.get(position) {
                Some(&(id, row_index)) if id == resolved_block_id => &selected.blocks[row_index],
                _ => {
                    return Err(
                        ResolvedFragmentEmissionError::MissingBlock(resolved_block_id).into(),
                    );
                }
            }
        };
        if writer.source_offset != resolved_block_offset {
            return Err(ResolvedFragmentEmissionError::RootMismatch.into());
        }
        let block_start = writer.bytes.len() as u64;
        let terminal = selected_instructions::terminator_instruction(&selected_block.terminator);
        let terminal_id = terminal.id;
        if blocks.len() == block_index {
            blocks.push(FunctionFragmentBlockSpan {
                block: resolved_block_id,
                offset: block_start,
                byte_count: 0,
                instructions: Vec::new(),
            });
        }
        let output = &mut blocks[block_index];
        output.block = resolved_block_id;
        output.offset = block_start;
        let instructions = &mut output.instructions;
        instructions.clear();
        instructions.reserve(row_count);
        let mut sel_iter = selected_block
            .instructions
            .iter()
            .chain(std::iter::once(terminal));
        for index in 0..row_count {
            let row: &ResolvedSelectedFormRow = match (&taking, borrowed) {
                (Some(resolved), _) => &resolved.blocks[block_index].instructions[index],
                (None, Some(resolved)) => &resolved.blocks[block_index].instructions[index],
                (None, None) => unreachable!(),
            };
            let instruction =
                sel_iter
                    .next()
                    .ok_or(ResolvedFragmentEmissionError::MissingInstruction(
                        row.instruction,
                    ))?;
            if instruction.id != row.instruction {
                return Err(
                    ResolvedFragmentEmissionError::MissingInstruction(row.instruction).into(),
                );
            }
            if writer.source_offset != row.offset {
                return Err(ResolvedFragmentEmissionError::RootMismatch.into());
            }
            let control = cursor.control_for(selected, selected_block, terminal_id, instruction)?;
            let mut wrapped_foreign_bytes: Option<machine_code::InstructionBytes> = None;
            let mut foreign_bl_shift = 0u64;
            let offset = if writer.dit_foreign_call_wrap().is_some()
                && matches!(
                    control,
                    machine_code::FunctionFragmentControlProvenance::NormalizedForeignCall { .. }
                )
                && let Some(fixup) = row.normalized_foreign_call_fixup.as_ref()
            {
                let (written_offset, wrapped, bl_shift) = writer.write_dit_wrapped_foreign_call(
                    &row.bytes,
                    usize::from(fixup.opcode_row_offset),
                )?;
                wrapped_foreign_bytes = Some(wrapped);
                foreign_bl_shift = bl_shift;
                written_offset
            } else {
                writer.write(
                    resolved_block_id,
                    row.instruction,
                    &control,
                    &row.bytes,
                    index + 1 == row_count,
                )?
            };
            let has_any_fixup = row.internal_machine_fixup.is_some()
                || row.normalized_foreign_call_fixup.is_some()
                || row.image_address_fixup.is_some();
            let (internal_machine_fixup, normalized_foreign_call_fixup, image_address_fixup) =
                if !has_any_fixup
                    && matches!(
                        control,
                        machine_code::FunctionFragmentControlProvenance::None
                    )
                {
                    if matches!(
                        instruction.kind,
                        selected_instructions::SelectedInstructionKind::ImageAddress { .. }
                            | selected_instructions::SelectedInstructionKind::NormalizedForeignCall { .. }
                    ) || instruction.kind.machine_callee().is_some()
                    {
                        return Err(ResolvedFragmentEmissionError::RootMismatch.into());
                    }
                    (None, None, None)
                } else {
                    let callee = instruction.kind.machine_callee();
                    let foreign = if let selected_instructions::SelectedInstructionKind::NormalizedForeignCall {
                        boundary,
                        ordinal,
                    } = instruction.kind
                    {
                        Some((boundary, ordinal))
                    } else {
                        None
                    };
                    let image_reference =
                        if let selected_instructions::SelectedInstructionKind::ImageAddress {
                            reference,
                        } = instruction.kind
                        {
                            Some(
                                selected
                                    .payloads
                                    .image(reference)
                                    .ok_or(ResolvedFragmentEmissionError::RootMismatch)?,
                            )
                        } else {
                            None
                        };
                    let import_free = if foreign.is_some() {
                        encoding_admission::fragment_origins::FunctionOriginCursor::import_free_for(
                            selected,
                            instruction,
                        )?
                    } else {
                        false
                    };
                    let internal_machine_fixup = match (row.internal_machine_fixup(), callee) {
                        (None, None) => None,
                        (Some(fixup), Some(callee))
                            if fixup.state
                                == SelectedFormInternalMachineFixupState::UnresolvedZeroFieldV1
                                && fixup.callee == callee
                                && row.branch.is_none() =>
                        {
                            let translate = |field: u16| {
                                offset
                                    .checked_add(u64::from(field))
                                    .ok_or(ResolvedFragmentEmissionError::OffsetOverflow)
                            };
                            Some(std::sync::Arc::new(FunctionFragmentInternalMachineFixup {
                                kind: fixup.kind,
                                state:
                                    FunctionFragmentInternalMachineFixupState::UnresolvedZeroFieldV1,
                                callee,
                                opcode_function_offset: translate(fixup.opcode_row_offset)?,
                                patch_function_offset: translate(fixup.patch_row_offset)?,
                                reference_function_offset: translate(fixup.reference_row_offset)?,
                                patch_byte_width: fixup.patch_byte_width,
                                addend: fixup.addend,
                            }))
                        }
                        _ => return Err(ResolvedFragmentEmissionError::RootMismatch.into()),
                    };
                    let normalized_foreign_call_fixup = if import_free {
                        if row.normalized_foreign_call_fixup.is_some()
                            || row.internal_machine_fixup.is_some()
                            || row.branch.is_some()
                        {
                            return Err(ResolvedFragmentEmissionError::RootMismatch.into());
                        }
                        None
                    } else {
                        match (row.normalized_foreign_call_fixup.as_ref(), foreign) {
                            (None, None) => None,
                            (Some(fixup), Some((boundary, ordinal)))
                                if fixup.boundary == boundary
                                    && fixup.ordinal == ordinal
                                    && row.branch.is_none() =>
                            {
                                let translate = |field: u16| {
                                    offset
                                        .checked_add(u64::from(field))
                                        .ok_or(ResolvedFragmentEmissionError::OffsetOverflow)
                                };
                                let translate_call = |field: u16| {
                                    translate(field)?
                                        .checked_add(foreign_bl_shift)
                                        .ok_or(ResolvedFragmentEmissionError::OffsetOverflow)
                                };
                                let callbacks = fixup
                                    .callbacks
                                    .iter()
                                    .map(|callback| {
                                        Ok(machine_code::FunctionFragmentCallbackMaterialization {
                                            destination: callback.destination.clone(),
                                            code_function_offset: translate(
                                                callback.code_row_offset,
                                            )?,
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
                                    .collect::<Result<Vec<_>, ResolvedFragmentEmissionError>>()?;
                                Some(std::sync::Arc::new(
                                    FunctionFragmentNormalizedForeignCallFixup {
                                        kind: fixup.kind,
                                        state: fragment_call_state(fixup.state),
                                        boundary,
                                        ordinal,
                                        opcode_function_offset: translate_call(
                                            fixup.opcode_row_offset,
                                        )?,
                                        patch_function_offset: translate_call(
                                            fixup.patch_row_offset,
                                        )?,
                                        reference_function_offset: translate_call(
                                            fixup.reference_row_offset,
                                        )?,
                                        patch_byte_width: fixup.patch_byte_width,
                                        addend: fixup.addend,
                                        callbacks,
                                    },
                                ))
                            }
                            _ => return Err(ResolvedFragmentEmissionError::RootMismatch.into()),
                        }
                    };
                    let image_address_fixup = match (row.image_address_fixup(), image_reference) {
                        (None, None) => None,
                        (Some(fixup), Some(reference))
                            if fixup.reference == reference && row.branch.is_none() =>
                        {
                            Some(std::sync::Arc::new(
                                machine_code::FunctionFragmentImageAddressFixup {
                                    reference,
                                    fields: fixup
                                        .fields
                                        .shifted(offset)
                                        .ok_or(ResolvedFragmentEmissionError::OffsetOverflow)?,
                                },
                            ))
                        }
                        _ => return Err(ResolvedFragmentEmissionError::RootMismatch.into()),
                    };
                    (
                        internal_machine_fixup,
                        normalized_foreign_call_fixup,
                        image_address_fixup,
                    )
                };
            let row_instruction = row.instruction;
            let row_alternative = row.alternative;
            let (row_bytes, row_branch) = if let Some(resolved_mut) = taking.as_deref_mut() {
                let row_mut = &mut resolved_mut.blocks[block_index].instructions[index];
                (
                    wrapped_foreign_bytes.unwrap_or_else(|| {
                        std::mem::replace(
                            &mut row_mut.bytes,
                            machine_code::InstructionBytes::empty(),
                        )
                    }),
                    row_mut.branch.take(),
                )
            } else if let Some(resolved_ref) = borrowed {
                let row_ref = &resolved_ref.blocks[block_index].instructions[index];
                (
                    wrapped_foreign_bytes.unwrap_or_else(|| row_ref.bytes.clone()),
                    row_ref.branch.clone(),
                )
            } else {
                unreachable!()
            };
            instructions.push(FunctionFragmentInstructionSpan {
                instruction: row_instruction,
                alternative: row_alternative,
                offset,
                bytes: row_bytes,
                branch: row_branch,
                internal_machine_fixup,
                normalized_foreign_call_fixup,
                image_address_fixup,
                provenance: instruction.provenance.clone(),
                control,
            });
        }
        if sel_iter.next().is_some()
            || writer.source_offset.checked_sub(resolved_block_offset)
                != Some(resolved_block_byte_count)
        {
            return Err(ResolvedFragmentEmissionError::RootMismatch.into());
        }
        output.byte_count = writer.bytes.len() as u64 - block_start;
    }
    if writer.source_offset != resolved_byte_count {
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
                let position = blocks.partition_point(|block| block.id < id);
                blocks.get(position).filter(|block| block.id == id)
            }
            Self::SmallLinear(blocks) => blocks.iter().find(|block| block.id == id),
            Self::SortedIndex { blocks, index } => {
                let position = index.partition_point(|&(candidate, _)| candidate < id);
                let &(found_id, block_index) = index.get(position)?;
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

#[cfg(test)]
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

#[cfg(test)]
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

#[cfg(test)]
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
        internal_machine_fixup: internal_machine_fixup.map(std::sync::Arc::new),
        normalized_foreign_call_fixup: normalized_foreign_call_fixup.map(std::sync::Arc::new),
        image_address_fixup: image_address_fixup.map(std::sync::Arc::new),
        provenance: instruction.provenance_clone(),
        control,
    })
}

#[cfg(test)]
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

#[cfg(test)]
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

#[cfg(test)]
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
