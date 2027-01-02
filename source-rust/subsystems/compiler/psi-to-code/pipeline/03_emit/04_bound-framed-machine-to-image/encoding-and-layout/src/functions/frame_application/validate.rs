// Replays PGO/peephole layout, fixed-point branch widths, fixup shifts, and frame bytes to validate a `FunctionFragmentFrameApplication` for `frame_application`.

use super::*;
use machine_code::{FunctionTargetFrameLayout, TargetFrameLayoutPlan};

enum ProtocolLookup<'a> {
    Aligned(&'a [FunctionTargetFrameProtocolEncoding]),
    Direct(&'a [FunctionTargetFrameProtocolEncoding]),
    Sorted(Vec<(MachineId, &'a FunctionTargetFrameProtocolEncoding)>),
}

impl<'a> ProtocolLookup<'a> {
    fn build(
        source: &[FunctionFragment],
        protocol: &'a [FunctionTargetFrameProtocolEncoding],
    ) -> Self {
        let aligned = protocol.len() == source.len()
            && protocol
                .windows(2)
                .all(|pair| pair[0].machine < pair[1].machine)
            && source
                .iter()
                .zip(protocol)
                .all(|(source, row)| source.machine == row.machine);
        if aligned {
            return Self::Aligned(protocol);
        }
        if protocol.is_sorted_by_key(|row| row.machine) {
            return Self::Direct(protocol);
        }
        let mut sorted: Vec<_> = protocol.iter().map(|row| (row.machine, row)).collect();
        sorted.sort_unstable_by_key(|&(machine, _)| machine);
        Self::Sorted(sorted)
    }

    fn lookup_unique(
        &self,
        index: usize,
        machine: MachineId,
    ) -> Result<&'a FunctionTargetFrameProtocolEncoding, FunctionFragmentFrameApplicationError>
    {
        match self {
            Self::Aligned(rows) => Ok(&rows[index]),
            Self::Direct(rows) => {
                let position = rows
                    .binary_search_by_key(&machine, |row| row.machine)
                    .map_err(|_| FunctionFragmentFrameApplicationError::MissingFunction(machine))?;
                if (position > 0 && rows[position - 1].machine == machine)
                    || (position + 1 < rows.len() && rows[position + 1].machine == machine)
                {
                    return Err(FunctionFragmentFrameApplicationError::FunctionRosterMismatch);
                }
                Ok(&rows[position])
            }
            Self::Sorted(sorted_protocols) => {
                let position = sorted_protocols
                    .binary_search_by_key(&machine, |&(candidate, _)| candidate)
                    .map_err(|_| FunctionFragmentFrameApplicationError::MissingFunction(machine))?;
                if (position > 0 && sorted_protocols[position - 1].0 == machine)
                    || (position + 1 < sorted_protocols.len()
                        && sorted_protocols[position + 1].0 == machine)
                {
                    return Err(FunctionFragmentFrameApplicationError::FunctionRosterMismatch);
                }
                Ok(sorted_protocols[position].1)
            }
        }
    }
}

enum FrameLookup<'a> {
    Empty,
    Direct(&'a [FunctionTargetFrameLayout]),
    Sorted(Vec<(MachineId, &'a FunctionTargetFrameLayout)>),
}

impl<'a> FrameLookup<'a> {
    fn build(plan: Option<&'a TargetFrameLayoutPlan>) -> Self {
        let Some(plan) = plan else {
            return Self::Empty;
        };
        if plan.functions.is_sorted_by_key(|row| row.machine) {
            return Self::Direct(&plan.functions);
        }
        let mut sorted: Vec<_> = plan
            .functions
            .iter()
            .map(|row| (row.machine, row))
            .collect();
        sorted.sort_unstable_by_key(|&(machine, _)| machine);
        Self::Sorted(sorted)
    }

    fn lookup(&self, machine: MachineId) -> Option<&'a FunctionTargetFrameLayout> {
        match self {
            Self::Empty => None,
            Self::Direct(rows) => rows
                .binary_search_by_key(&machine, |row| row.machine)
                .ok()
                .map(|index| &rows[index]),
            Self::Sorted(rows) => rows
                .binary_search_by_key(&machine, |&(candidate, _)| candidate)
                .ok()
                .map(|index| rows[index].1),
        }
    }
}

enum FragmentRef<'a> {
    Borrowed(&'a FunctionFragment),
    Owned(FunctionFragment),
}

impl std::ops::Deref for FragmentRef<'_> {
    type Target = FunctionFragment;

    fn deref(&self) -> &Self::Target {
        match self {
            Self::Borrowed(fragment) => fragment,
            Self::Owned(fragment) => fragment,
        }
    }
}

#[derive(Clone, Copy, Default)]
pub(crate) struct FrameProtocolValidationOptions<'a> {
    pub frame_plan: Option<&'a TargetFrameLayoutPlan>,
    pub contracts: Option<&'a selected_instructions::SelectedProgramContracts>,
    pub secret_machines: &'a [MachineId],
    pub run_pgo_layout: bool,
    pub run_post_alloc_peephole: bool,
    pub run_ipra: bool,
    pub adjacent_tails: bool,
}

struct FunctionValidationContext<'a> {
    architecture: Architecture,
    pgo_profile: &'a crate::pgo_layout::PgoProfile,
    options: FrameProtocolValidationOptions<'a>,
    ipra_callees: &'a [MachineId],
}

#[derive(Clone, Copy)]
struct FunctionProtocolContext<'a> {
    prologue: &'a [u8],
    epilogue: &'a [u8],
    frame_layout: Option<&'a FunctionTargetFrameLayout>,
    next_machine: Option<MachineId>,
}

pub(crate) fn validate_frame_protocol_application(
    source: &FunctionFragmentEmissionPlan,
    protocol: &TargetFrameProtocolEncodingPlan,
    controls: &[EncodedControlIndex],
    options: FrameProtocolValidationOptions<'_>,
    candidate: &FunctionFragmentFrameApplication,
) -> Result<Vec<FunctionFrameBranchOrigins>, FunctionFragmentFrameApplicationError> {
    if source.target != protocol.target {
        return Err(FunctionFragmentFrameApplicationError::RootMismatch);
    }
    if source.functions.len() != controls.len() {
        return Err(FunctionFragmentFrameApplicationError::FunctionRosterMismatch);
    }
    if candidate.functions.len() != source.functions.len()
        || !same_plan_roots(source, &candidate.fragments)
    {
        return Err(FunctionFragmentFrameApplicationError::ArtifactMismatch);
    }
    let pgo_profile = crate::pgo_layout::PgoProfile::empty();
    let frame_lookup = FrameLookup::build(options.frame_plan);
    let protocol_lookup = ProtocolLookup::build(&source.functions, &protocol.functions);
    let ipra_callees = if options.run_post_alloc_peephole
        && matches!(
            source.target.architecture,
            Architecture::Aarch64 | Architecture::X86_64
        )
        && source.functions.len() >= 2
        && options.run_ipra
    {
        collect_fragment_direct_callees(&source.functions)
    } else {
        Vec::new()
    };
    let context = FunctionValidationContext {
        architecture: source.target.architecture,
        pgo_profile: &pgo_profile,
        options,
        ipra_callees: &ipra_callees,
    };
    let mut origins = Vec::with_capacity(source.functions.len());
    for (index, (((source_function, candidate_function), application), controls)) in source
        .functions
        .iter()
        .zip(&candidate.fragments.functions)
        .zip(&candidate.functions)
        .zip(controls)
        .enumerate()
    {
        let protocol_row = protocol_lookup.lookup_unique(index, source_function.machine)?;
        let function_protocol = FunctionProtocolContext {
            prologue: protocol_row.prologue.bytes(&protocol.bytes).ok_or(
                FunctionFragmentFrameApplicationError::InvalidProtocolSpan(source_function.machine),
            )?,
            epilogue: protocol_row.epilogue.bytes(&protocol.bytes).ok_or(
                FunctionFragmentFrameApplicationError::InvalidProtocolSpan(source_function.machine),
            )?,
            frame_layout: frame_lookup.lookup(source_function.machine),
            next_machine: source
                .functions
                .get(index + 1)
                .filter(|_| options.adjacent_tails)
                .map(|next| next.machine),
        };
        origins.push(context.validate_function(
            source_function,
            candidate_function,
            application,
            function_protocol,
            controls,
        )?);
    }
    if protocol.functions.len() != source.functions.len() {
        return Err(FunctionFragmentFrameApplicationError::FunctionRosterMismatch);
    }
    Ok(origins)
}

fn same_plan_roots(
    source: &FunctionFragmentEmissionPlan,
    candidate: &FunctionFragmentEmissionPlan,
) -> bool {
    source.psi == candidate.psi
        && source.work_schedule == candidate.work_schedule
        && source.selected == candidate.selected
        && source.target == candidate.target
        && source.entry == candidate.entry
        && source.functions.len() == candidate.functions.len()
}

#[cfg(test)]
pub(crate) fn unique_protocol(
    protocol: &TargetFrameProtocolEncodingPlan,
    machine: MachineId,
) -> Result<&FunctionTargetFrameProtocolEncoding, FunctionFragmentFrameApplicationError> {
    let mut rows = protocol
        .functions
        .iter()
        .filter(|row| row.machine == machine);
    let row = rows
        .next()
        .ok_or(FunctionFragmentFrameApplicationError::MissingFunction(
            machine,
        ))?;
    if rows.next().is_some() {
        return Err(FunctionFragmentFrameApplicationError::FunctionRosterMismatch);
    }
    Ok(row)
}

fn collect_fragment_direct_callees(functions: &[FunctionFragment]) -> Vec<MachineId> {
    let mut callees = Vec::new();
    for function in functions {
        for block in &function.blocks {
            for row in &block.instructions {
                if let Some(callee) = crate::post_alloc_opt::direct_internal_callee(&row.control)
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

impl FunctionValidationContext<'_> {
    fn validate_function(
        &self,
        source: &FunctionFragment,
        candidate: &FunctionFragment,
        application: &FunctionAppliedFrameProtocol,
        protocol: FunctionProtocolContext<'_>,
        controls: &EncodedControlIndex,
    ) -> Result<FunctionFrameBranchOrigins, FunctionFragmentFrameApplicationError> {
        let FunctionProtocolContext {
            prologue,
            epilogue,
            frame_layout,
            next_machine,
        } = protocol;
        let architecture = self.architecture;
        let is_checked_assembly = self
            .options
            .contracts
            .and_then(|contracts| contracts.function_abi(source.machine))
            .is_some_and(|abi| {
                abi.assembly_verbatim
                    || abi.assembly_return.is_some()
                    || abi.assembly_hardware_entry.is_some()
            });
        let preserve_unwritten_volatiles = self.ipra_callees.binary_search(&source.machine).is_ok();
        let (reordered, mut resolved_controls) =
            if self.options.run_pgo_layout && !is_checked_assembly {
                let (reordered, resolved_controls) = crate::pgo_layout::replay_reordered_source(
                    source,
                    architecture,
                    controls,
                    self.pgo_profile,
                )?;
                (FragmentRef::Owned(reordered), resolved_controls)
            } else {
                (
                    FragmentRef::Borrowed(source),
                    crate::pgo_layout::ResolvedControls::unchanged(controls),
                )
            };
        let has_secret_registers = self
            .options
            .secret_machines
            .binary_search(&source.machine)
            .is_ok();
        let source =
            if !self.options.run_post_alloc_peephole || is_checked_assembly || has_secret_registers
            {
                reordered
            } else {
                FragmentRef::Owned(crate::post_alloc_opt::replay_optimized_source(
                    &reordered,
                    architecture,
                    Some(crate::post_alloc_opt::PlacementContext {
                        controls: &mut resolved_controls,
                        contracts: self.options.contracts,
                        value_ranges: None,
                        next_machine,
                        preserve_unwritten_volatiles,
                        ipra_enabled: self.options.run_ipra,
                    }),
                    frame_layout,
                )?)
            };
        let source = &*source;
        let controls = &resolved_controls;
        let dit_wrap = Aarch64DitForeignCallWrap::for_aarch64_dit_slot(
            architecture,
            frame_layout.and_then(|layout| layout.aarch64_dit_save_offset_bytes),
        )?;
        let loop_headers = super::branch_patching::x86_64_loop_header_blocks(source, architecture);
        validate_widths(
            source,
            candidate,
            prologue.len(),
            epilogue.len(),
            dit_wrap.as_ref(),
            controls,
            &loop_headers,
        )?;
        if prologue.is_empty() != epilogue.is_empty()
            || source.machine != candidate.machine
            || source.machine != application.machine
            || source.attachment != candidate.attachment
            || source.provenance != candidate.provenance
            || source.blocks.len() != candidate.blocks.len()
            || application.prologue_function_offset != 0
            || application.prologue_byte_count != prologue.len() as u64
            || candidate.byte_count != candidate.bytes.len() as u64
            || candidate.bytes.get(..prologue.len()) != Some(prologue)
        {
            return Err(FunctionFragmentFrameApplicationError::ArtifactMismatch);
        }
        let candidate_blocks_strictly_sorted = candidate
            .blocks
            .windows(2)
            .all(|pair| pair[0].block < pair[1].block);
        let block_offsets: Vec<(SelectedBlockId, u64)> = if candidate_blocks_strictly_sorted {
            Vec::new()
        } else {
            let mut offsets: Vec<_> = candidate
                .blocks
                .iter()
                .map(|block| (block.block, block.offset))
                .collect();
            if offsets.len() > 1 {
                offsets.sort_by_key(|&(block, _)| block);
                let mut write = 0usize;
                let offset_count = offsets.len();
                for read in 0..offset_count {
                    if read + 1 < offset_count && offsets[read].0 == offsets[read + 1].0 {
                        continue;
                    }
                    offsets[write] = offsets[read];
                    write += 1;
                }
                offsets.truncate(write);
            }
            offsets
        };
        let mut expected_epilogues = Vec::new();
        let mut expected_pad = Vec::new();
        let mut cursor = prologue.len() as u64;
        for (block_index, (source_block, candidate_block)) in
            source.blocks.iter().zip(&candidate.blocks).enumerate()
        {
            if loop_headers.contains(block_index) {
                let pad = ((16 - (cursor % 16)) % 16) as usize;
                if pad > 0 {
                    expected_pad.clear();
                    crate::text_placement::append_x86_64_nop_padding(&mut expected_pad, pad);
                    check_bytes(&candidate.bytes, cursor, &expected_pad)?;
                    cursor = advance(cursor, pad)?;
                }
            }
            if source_block.block != candidate_block.block
                || source_block.instructions.len() != candidate_block.instructions.len()
                || candidate_block.offset != cursor
            {
                return Err(FunctionFragmentFrameApplicationError::ArtifactMismatch);
            }
            let block_start = cursor;
            for (index, (source_row, candidate_row)) in source_block
                .instructions
                .iter()
                .zip(&candidate_block.instructions)
                .enumerate()
            {
                if source_row.instruction != candidate_row.instruction
                    || source_row.provenance != candidate_row.provenance
                    || source_row.control != candidate_row.control
                {
                    return Err(FunctionFragmentFrameApplicationError::ArtifactMismatch);
                }
                if matches!(
                    source_row.control,
                    FunctionFragmentControlProvenance::HostedExitProcess { .. }
                        | FunctionFragmentControlProvenance::OperationTrap { .. }
                        | FunctionFragmentControlProvenance::EliminateEmpty { .. }
                        | FunctionFragmentControlProvenance::Crash { .. }
                        | FunctionFragmentControlProvenance::PrivilegeExit { .. }
                        | FunctionFragmentControlProvenance::InternalCall {
                            owner: target_vocabulary::CallSiteOwner::InvokeNoNormal(_),
                            ..
                        }
                ) && (index + 1 != source_block.instructions.len()
                    || source_row.bytes.is_empty())
                {
                    return Err(FunctionFragmentFrameApplicationError::MissingFinalReturn(
                        source.machine,
                    ));
                }
                if let FunctionFragmentControlProvenance::Return { psi_return_edge }
                | FunctionFragmentControlProvenance::TailCall {
                    psi_return_edge, ..
                } = source_row.control
                {
                    if index + 1 != source_block.instructions.len() {
                        return Err(FunctionFragmentFrameApplicationError::MissingFinalReturn(
                            source.machine,
                        ));
                    }
                    check_bytes(&candidate.bytes, cursor, epilogue)?;
                    expected_epilogues.push(FunctionAppliedFrameEpilogue {
                        block: source_block.block,
                        return_instruction: source_row.instruction,
                        psi_return_edge,
                        function_offset: cursor,
                        byte_count: epilogue.len() as u64,
                    });
                    cursor = advance(cursor, epilogue.len())?;
                }
                if candidate_row.offset != cursor {
                    return Err(FunctionFragmentFrameApplicationError::ArtifactMismatch);
                }
                check_bytes(&candidate.bytes, cursor, &candidate_row.bytes)?;
                let wrapped_foreign_bl_shift = if let Some(wrap) = dit_wrap
                    .as_ref()
                    .filter(|_| is_dit_wrapped_foreign_row(source_row))
                {
                    let src_fixup = source_row
                        .normalized_foreign_call_fixup()
                        .ok_or(FunctionFragmentFrameApplicationError::ArtifactMismatch)?;
                    let bl_rel = src_fixup
                        .opcode_function_offset
                        .checked_sub(source_row.offset)
                        .and_then(|value| usize::try_from(value).ok())
                        .ok_or(FunctionFragmentFrameApplicationError::ArtifactMismatch)?;
                    let expected_wrapped = wrap
                        .wrap_bytes(&source_row.bytes, bl_rel)
                        .ok_or(FunctionFragmentFrameApplicationError::ArtifactMismatch)?;
                    if candidate_row.branch.is_some()
                        || candidate_row.bytes.as_slice() != expected_wrapped.as_slice()
                    {
                        return Err(FunctionFragmentFrameApplicationError::ArtifactMismatch);
                    }
                    Some(wrap.restore.len() as u64)
                } else if let Some(branch) = source_row.branch.as_deref() {
                    validate_branch_row(
                        branch,
                        source_row.bytes.is_empty(),
                        candidate_row,
                        &candidate_row.bytes,
                        architecture,
                        controls,
                        |block| {
                            if candidate_blocks_strictly_sorted {
                                let direct = block.0 as usize;
                                if let Some(entry) = candidate.blocks.get(direct)
                                    && entry.block == block
                                {
                                    return Some(entry.offset);
                                }
                                candidate
                                    .blocks
                                    .binary_search_by_key(&block, |entry| entry.block)
                                    .ok()
                                    .map(|position| candidate.blocks[position].offset)
                            } else {
                                block_offsets
                                    .binary_search_by_key(&block, |&(id, _)| id)
                                    .ok()
                                    .map(|position| block_offsets[position].1)
                            }
                        },
                    )?;
                    None
                } else if candidate_row.branch.is_some() || candidate_row.bytes != source_row.bytes
                {
                    return Err(FunctionFragmentFrameApplicationError::ArtifactMismatch);
                } else {
                    None
                };
                let shift = candidate_row
                    .offset
                    .checked_sub(source_row.offset)
                    .ok_or(FunctionFragmentFrameApplicationError::ArtifactMismatch)?;
                validate_shifted_fixup(
                    source_row.internal_machine_fixup(),
                    candidate_row.internal_machine_fixup(),
                    shift,
                    shift_fixup,
                )?;
                if let Some(bl_shift) = wrapped_foreign_bl_shift {
                    let Some(mut expected) = source_row.normalized_foreign_call_fixup().cloned()
                    else {
                        return Err(FunctionFragmentFrameApplicationError::ArtifactMismatch);
                    };
                    shift_foreign_fixup(&mut expected, shift)?;
                    expected.opcode_function_offset = expected
                        .opcode_function_offset
                        .checked_add(bl_shift)
                        .ok_or(FunctionFragmentFrameApplicationError::OffsetOverflow)?;
                    expected.patch_function_offset = expected
                        .patch_function_offset
                        .checked_add(bl_shift)
                        .ok_or(FunctionFragmentFrameApplicationError::OffsetOverflow)?;
                    expected.reference_function_offset = expected
                        .reference_function_offset
                        .checked_add(bl_shift)
                        .ok_or(FunctionFragmentFrameApplicationError::OffsetOverflow)?;
                    if candidate_row.normalized_foreign_call_fixup() != Some(&expected) {
                        return Err(FunctionFragmentFrameApplicationError::ArtifactMismatch);
                    }
                } else {
                    validate_shifted_fixup(
                        source_row.normalized_foreign_call_fixup().cloned(),
                        candidate_row.normalized_foreign_call_fixup().cloned(),
                        shift,
                        shift_foreign_fixup,
                    )?;
                }
                let expected_address = source_row
                    .image_address_fixup()
                    .map(|fixup| {
                        fixup
                            .fields
                            .shifted(shift)
                            .map(|fields| machine_code::FunctionFragmentImageAddressFixup {
                                fields,
                                ..fixup
                            })
                            .ok_or(FunctionFragmentFrameApplicationError::OffsetOverflow)
                    })
                    .transpose()?;
                if candidate_row.image_address_fixup() != expected_address {
                    return Err(FunctionFragmentFrameApplicationError::ArtifactMismatch);
                }
                cursor = advance(cursor, candidate_row.bytes.len())?;
            }
            if candidate_block.byte_count != cursor - block_start {
                return Err(FunctionFragmentFrameApplicationError::ArtifactMismatch);
            }
        }
        if application.epilogues != expected_epilogues || cursor != candidate.byte_count {
            return Err(FunctionFragmentFrameApplicationError::ArtifactMismatch);
        }
        Ok(branch_origins(source, controls))
    }
}

fn validate_shifted_fixup<F>(
    source: Option<F>,
    candidate: Option<F>,
    shift: u64,
    shift_fixup: impl Fn(&mut F, u64) -> Result<(), FunctionFragmentFrameApplicationError>,
) -> Result<(), FunctionFragmentFrameApplicationError>
where
    F: PartialEq,
{
    let Some(mut expected) = source else {
        return if candidate.is_none() {
            Ok(())
        } else {
            Err(FunctionFragmentFrameApplicationError::ArtifactMismatch)
        };
    };
    shift_fixup(&mut expected, shift)?;
    if candidate != Some(expected) {
        return Err(FunctionFragmentFrameApplicationError::ArtifactMismatch);
    }
    Ok(())
}

fn check_bytes(
    bytes: &[u8],
    offset: u64,
    expected: &[u8],
) -> Result<(), FunctionFragmentFrameApplicationError> {
    let start = usize::try_from(offset)
        .map_err(|_| FunctionFragmentFrameApplicationError::OffsetOverflow)?;
    let end = start
        .checked_add(expected.len())
        .ok_or(FunctionFragmentFrameApplicationError::OffsetOverflow)?;
    if bytes.get(start..end) != Some(expected) {
        return Err(FunctionFragmentFrameApplicationError::ArtifactMismatch);
    }
    Ok(())
}

pub(super) fn advance(
    offset: u64,
    length: usize,
) -> Result<u64, FunctionFragmentFrameApplicationError> {
    offset
        .checked_add(
            u64::try_from(length)
                .map_err(|_| FunctionFragmentFrameApplicationError::OffsetOverflow)?,
        )
        .ok_or(FunctionFragmentFrameApplicationError::OffsetOverflow)
}

fn is_dit_wrapped_foreign_row(row: &FunctionFragmentInstructionSpan) -> bool {
    matches!(
        row.control,
        FunctionFragmentControlProvenance::NormalizedForeignCall { .. }
    ) && row.normalized_foreign_call_fixup().is_some()
}

fn expected_row_byte_len(
    row: &FunctionFragmentInstructionSpan,
    dit_wrap: Option<&Aarch64DitForeignCallWrap>,
) -> usize {
    let extra = dit_wrap
        .filter(|_| is_dit_wrapped_foreign_row(row))
        .map_or(0, Aarch64DitForeignCallWrap::extra_byte_count);
    row.bytes.len() + extra
}

// Replays the fixed-point loop-alignment and conditional-branch widening
// simulation over `(alternative, byte_len)` pairs without copying instruction
// bytes, then checks that the candidate matches every resulting width and key.
fn validate_widths(
    source: &FunctionFragment,
    candidate: &FunctionFragment,
    prologue: usize,
    epilogue: usize,
    dit_wrap: Option<&Aarch64DitForeignCallWrap>,
    controls: &crate::pgo_layout::ResolvedControls<'_>,
    loop_headers: &super::branch_patching::LoopHeaderSet,
) -> Result<(), FunctionFragmentFrameApplicationError> {
    let block_count = source.blocks.len();
    let total_rows: usize = source
        .blocks
        .iter()
        .map(|block| block.instructions.len())
        .sum();
    let mut has_conditional_branch = false;
    for block in &source.blocks {
        for row in &block.instructions {
            if matches!(
                row.branch.as_deref(),
                Some(ResolvedBranchEvidence::Conditional(_))
            ) {
                has_conditional_branch = true;
                break;
            }
        }
        if has_conditional_branch {
            break;
        }
    }

    let blocks_strictly_sorted = source
        .blocks
        .windows(2)
        .all(|pair| pair[0].block < pair[1].block);

    // Fast path when no conditional branches exist: verify offsets + duplicate
    // block IDs and compare widths directly without allocating row tables.
    if !has_conditional_branch {
        let mut cursor = prologue as u64;
        for (block_index, block) in source.blocks.iter().enumerate() {
            if loop_headers.contains(block_index) {
                let pad = (16 - (cursor % 16)) % 16;
                cursor = cursor
                    .checked_add(pad)
                    .ok_or(FunctionFragmentFrameApplicationError::OffsetOverflow)?;
            }
            for row in &block.instructions {
                if matches!(
                    row.control,
                    FunctionFragmentControlProvenance::Return { .. }
                        | FunctionFragmentControlProvenance::TailCall { .. }
                ) {
                    cursor = cursor
                        .checked_add(epilogue as u64)
                        .ok_or(FunctionFragmentFrameApplicationError::OffsetOverflow)?;
                }
                cursor = cursor
                    .checked_add(expected_row_byte_len(row, dit_wrap) as u64)
                    .ok_or(FunctionFragmentFrameApplicationError::OffsetOverflow)?;
            }
        }
        if !blocks_strictly_sorted {
            let mut block_ids: Vec<SelectedBlockId> =
                source.blocks.iter().map(|block| block.block).collect();
            block_ids.sort_unstable();
            if block_ids.windows(2).any(|pair| pair[0] == pair[1]) {
                return Err(FunctionFragmentFrameApplicationError::ArtifactMismatch);
            }
        }
        if source.blocks.len() != candidate.blocks.len()
            || source
                .blocks
                .iter()
                .zip(&candidate.blocks)
                .any(|(src_block, cand_block)| {
                    src_block.instructions.len() != cand_block.instructions.len()
                        || src_block
                            .instructions
                            .iter()
                            .zip(&cand_block.instructions)
                            .any(|(src_row, cand_row)| {
                                src_row.alternative != cand_row.alternative
                                    || expected_row_byte_len(src_row, dit_wrap)
                                        != cand_row.bytes.len()
                            })
                })
        {
            return Err(FunctionFragmentFrameApplicationError::ArtifactMismatch);
        }
        return Ok(());
    }

    let mut widths: Vec<(MachineAlternativeKey, usize)> = Vec::with_capacity(total_rows);
    for block in &source.blocks {
        for row in &block.instructions {
            widths.push((row.alternative, expected_row_byte_len(row, dit_wrap)));
        }
    }
    let mut block_offsets = vec![0u64; block_count];
    let mut row_offsets = vec![0u64; total_rows];

    // Pre-sort `(block_id, block_index)` only when `source.blocks` is not already strictly sorted.
    let (sorted_block_indices, has_duplicate_block_id) = if blocks_strictly_sorted {
        (Vec::new(), false)
    } else {
        let mut indices: Vec<(SelectedBlockId, usize)> = source
            .blocks
            .iter()
            .enumerate()
            .map(|(block_index, block)| (block.block, block_index))
            .collect();
        indices.sort_unstable_by_key(|&(id, _)| id);
        let duplicate = indices.windows(2).any(|pair| pair[0].0 == pair[1].0);
        (indices, duplicate)
    };

    // Pre-resolved conditional branches `(flat_row_index, instruction_id, target_block_index)`,
    // populated on the first pass after offset-overflow and duplicate-ID checks.
    let mut conditional_branches: Vec<(usize, SelectedInstructionId, usize)> = Vec::new();
    let mut branches_resolved = false;

    loop {
        let mut cursor = prologue as u64;
        let mut flat_index = 0usize;
        for (block_index, block) in source.blocks.iter().enumerate() {
            if loop_headers.contains(block_index) {
                let pad = (16 - (cursor % 16)) % 16;
                cursor = cursor
                    .checked_add(pad)
                    .ok_or(FunctionFragmentFrameApplicationError::OffsetOverflow)?;
            }
            block_offsets[block_index] = cursor;
            for row in &block.instructions {
                if matches!(
                    row.control,
                    FunctionFragmentControlProvenance::Return { .. }
                        | FunctionFragmentControlProvenance::TailCall { .. }
                ) {
                    cursor = cursor
                        .checked_add(epilogue as u64)
                        .ok_or(FunctionFragmentFrameApplicationError::OffsetOverflow)?;
                }
                row_offsets[flat_index] = cursor;
                cursor = cursor
                    .checked_add(widths[flat_index].1 as u64)
                    .ok_or(FunctionFragmentFrameApplicationError::OffsetOverflow)?;
                flat_index += 1;
            }
        }
        if has_duplicate_block_id {
            return Err(FunctionFragmentFrameApplicationError::ArtifactMismatch);
        }
        if !branches_resolved {
            let mut row_cursor = 0usize;
            for block in &source.blocks {
                for row in &block.instructions {
                    if let Some(ResolvedBranchEvidence::Conditional(branch)) = row.branch.as_deref()
                    {
                        let target_block_index = if blocks_strictly_sorted {
                            let direct = branch.when_taken_block.0 as usize;
                            if source
                                .blocks
                                .get(direct)
                                .is_some_and(|entry| entry.block == branch.when_taken_block)
                            {
                                direct
                            } else {
                                source
                                    .blocks
                                    .binary_search_by_key(&branch.when_taken_block, |entry| {
                                        entry.block
                                    })
                                    .map_err(|_| {
                                        FunctionFragmentFrameApplicationError::MissingTargetBlock(
                                            branch.when_taken_block,
                                        )
                                    })?
                            }
                        } else {
                            let target_pos = sorted_block_indices
                                .binary_search_by_key(&branch.when_taken_block, |&(id, _)| id)
                                .map_err(|_| {
                                    FunctionFragmentFrameApplicationError::MissingTargetBlock(
                                        branch.when_taken_block,
                                    )
                                })?;
                            sorted_block_indices[target_pos].1
                        };
                        conditional_branches.push((
                            row_cursor,
                            row.instruction,
                            target_block_index,
                        ));
                    }
                    row_cursor += 1;
                }
            }
            branches_resolved = true;
        }
        let mut changed = false;
        for &(row_flat_index, instruction_id, target_block_index) in &conditional_branches {
            let target = block_offsets[target_block_index];
            let (key, width) = widths[row_flat_index];
            if let Some(form) = required_widening(
                controls,
                instruction_id,
                key,
                width,
                row_offsets[row_flat_index],
                target,
            )? {
                widths[row_flat_index] = (form.alternative, form.bytes.len());
                changed = true;
            }
        }
        if !changed {
            if source.blocks.len() != candidate.blocks.len() {
                return Err(FunctionFragmentFrameApplicationError::ArtifactMismatch);
            }
            let mut check_index = 0usize;
            for (src_block, cand_block) in source.blocks.iter().zip(&candidate.blocks) {
                if src_block.instructions.len() != cand_block.instructions.len() {
                    return Err(FunctionFragmentFrameApplicationError::ArtifactMismatch);
                }
                for cand_row in &cand_block.instructions {
                    let (key, width) = widths[check_index];
                    if key != cand_row.alternative || width != cand_row.bytes.len() {
                        return Err(FunctionFragmentFrameApplicationError::ArtifactMismatch);
                    }
                    check_index += 1;
                }
            }
            return Ok(());
        }
    }
}
