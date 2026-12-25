// We construct function-relative block and instruction layouts for ordinary
// functions in stage 12. `derive_order` orders blocks along mandatory
// conditional fallthrough chains and greedily links unconditional jumps (preferring
// single-in-degree targets, then chain heads) so adjacent jumps can elide, while
// keeping storage positions independent of sparse `SelectedBlockId`s.
// `derive_plan` computes offsets and iteratively widens AArch64 conditional
// branches whose taken displacement exceeds the signed 19-bit word range.
// `layout` resolves every row's byte vector, branch evidence, and internal-call,
// foreign-call, or image-address fixup bounds.

// Unit tests for `derive_order` (via `order_suite!`) and `BlockPositionLookup`
// live in `mod tests` at the bottom of this file.

use machine_code::layout_requirements::*;

use machine_code::{
    CallbackAddressDestination, DeferredControlEncodingReason, ImageAddressFields,
    SelectedFormCallbackMaterialization, SelectedFormCallbackMaterializationEncoding,
    SelectedFormEncodedRowStore, SelectedFormEncodingRow, SelectedFormEncodingState,
    SelectedFormImageAddressFixup, SelectedFormInternalMachineFixup,
    SelectedFormInternalMachineFixupKind, SelectedFormInternalMachineFixupState,
    SelectedFormMachineDisposition, SelectedFormNormalizedForeignCallFixup,
    SelectedFormNormalizedForeignCallFixupKind, SelectedFormNormalizedForeignCallFixupState,
};

use register_model::ValidatedPhysicalRegisterModel;
use target::Architecture;

use crate::{
    OptimizedResolvedSelectedFormLayoutError as Error, ResolvedBranchEvidence,
    ResolvedConditionalBranchEvidence, ResolvedJumpEvidence, ResolvedSelectedBlockLayout,
    ResolvedSelectedFormRow, ResolvedSelectedFunctionLayout, SelectedFunctionLayoutPolicy,
    declared_size_matches,
};

pub(crate) use encoding_admission::layout::geometry::{
    BaselineBranchTargets, BlockTable, ConditionalBranchDescriptor, InstructionRows,
    byte_displacement, conditional_branch_descriptor, conditional_branch_family, derive_plan,
    instructions, unexpected,
};

const NO_BLOCK: u32 = u32::MAX;

enum BlockPositionLookup<'a> {
    Dense(u32),
    DirectSorted(&'a [EncodedLayoutBlock]),
    SortedIndex(Vec<(selected_instructions::SelectedBlockId, u32)>),
}

impl<'a> BlockPositionLookup<'a> {
    fn build(blocks: &'a [EncodedLayoutBlock]) -> Option<Self> {
        let count_u32 = blocks.len() as u32;
        let mut is_dense = true;
        let mut is_strictly_sorted = true;
        let mut prev_id = None;
        for (position, block) in blocks.iter().enumerate() {
            if block.id.0 as usize != position {
                is_dense = false;
            }
            if let Some(prev) = prev_id
                && block.id <= prev
            {
                is_strictly_sorted = false;
            }
            prev_id = Some(block.id);
        }
        if is_dense {
            return Some(Self::Dense(count_u32));
        }
        if is_strictly_sorted {
            return Some(Self::DirectSorted(blocks));
        }
        let mut positions: Vec<_> = blocks
            .iter()
            .enumerate()
            .map(|(position, block)| (block.id, position as u32))
            .collect();
        positions.sort_unstable_by_key(|&(identity, _)| identity);
        if positions.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return None;
        }
        Some(Self::SortedIndex(positions))
    }

    #[inline]
    fn get(&self, identity: selected_instructions::SelectedBlockId) -> Option<u32> {
        match self {
            Self::Dense(count_u32) => {
                let index = identity.0;
                (index < *count_u32).then_some(index)
            }
            Self::DirectSorted(blocks) => blocks
                .binary_search_by_key(&identity, |block| block.id)
                .ok()
                .map(|position| position as u32),
            Self::SortedIndex(positions) => positions
                .binary_search_by_key(&identity, |&(candidate, _)| candidate)
                .ok()
                .map(|position| positions[position].1),
        }
    }
}

#[derive(Default)]
pub(crate) struct OrdinaryOrderScratch {
    following: Vec<u32>,
    preceding: Vec<u32>,
    visited: Vec<bool>,
    in_degree: Vec<u32>,
    jump_target: Vec<u32>,
    chain_head: Vec<u32>,
    chain_tail: Vec<u32>,
    branch_effects: Vec<std::sync::Arc<selected_instructions::MachineEncodedEffects>>,
    branch_reads: Vec<std::sync::Arc<[register_model::RegisterViewId]>>,
}

impl OrdinaryOrderScratch {
    fn intern_effects(
        &mut self,
        effects: &selected_instructions::MachineEncodedEffects,
    ) -> std::sync::Arc<selected_instructions::MachineEncodedEffects> {
        for existing in &self.branch_effects {
            if existing.as_ref() == effects {
                return std::sync::Arc::clone(existing);
            }
        }
        let shared = std::sync::Arc::new(effects.clone());
        if self.branch_effects.len() < 256 {
            self.branch_effects.push(std::sync::Arc::clone(&shared));
        }
        shared
    }

    fn intern_reads(
        &mut self,
        reads: &[register_model::RegisterViewId],
    ) -> std::sync::Arc<[register_model::RegisterViewId]> {
        for existing in &self.branch_reads {
            if existing.as_ref() == reads {
                return std::sync::Arc::clone(existing);
            }
        }
        let shared: std::sync::Arc<[register_model::RegisterViewId]> = std::sync::Arc::from(reads);
        if self.branch_reads.len() < 256 {
            self.branch_reads.push(std::sync::Arc::clone(&shared));
        }
        shared
    }
}

#[cfg(test)]
pub(crate) fn derive_order(
    function: &EncodedLayoutFunction,
    policy: SelectedFunctionLayoutPolicy,
) -> Result<Vec<&EncodedLayoutBlock>, Error> {
    let mut scratch = OrdinaryOrderScratch::default();
    derive_order_with_scratch(function, policy, &mut scratch)
}

pub(crate) fn derive_order_with_scratch<'a>(
    function: &'a EncodedLayoutFunction,
    policy: SelectedFunctionLayoutPolicy,
    scratch: &mut OrdinaryOrderScratch,
) -> Result<Vec<&'a EncodedLayoutBlock>, Error> {
    let invalid = || Error::UnsupportedFunctionShape(function.machine);
    let count = function.blocks.len();
    if count == 0 || count >= NO_BLOCK as usize {
        return Err(invalid());
    }
    let count_u32 = count as u32;
    if count == 1 {
        let block = &function.blocks[0];
        if block.id != function.entry_block
            || (policy == SelectedFunctionLayoutPolicy::SingleEntryBlockV1
                && !matches!(block.terminator, EncodedLayoutTerminator::Return { .. }))
            || conditional_branch_descriptor(block).is_some()
        {
            return Err(invalid());
        }
        return Ok(vec![block]);
    }
    let lookup = BlockPositionLookup::build(&function.blocks).ok_or_else(invalid)?;
    let position_of = |identity: selected_instructions::SelectedBlockId| lookup.get(identity);
    let entry = position_of(function.entry_block).ok_or_else(invalid)?;
    if policy == SelectedFunctionLayoutPolicy::SingleEntryBlockV1 {
        return Err(invalid());
    }
    scratch.following.clear();
    scratch.following.resize(count, NO_BLOCK);
    scratch.preceding.clear();
    scratch.preceding.resize(count, NO_BLOCK);
    let following = &mut scratch.following;
    let preceding = &mut scratch.preceding;
    let mut has_jumps = false;
    for (source, block) in function.blocks.iter().enumerate() {
        let source_u32 = source as u32;
        if matches!(block.terminator, EncodedLayoutTerminator::Jump { .. }) {
            has_jumps = true;
        }
        let successor =
            conditional_branch_descriptor(block).map(|descriptor| descriptor.when_fallthrough);
        if let Some(successor) = successor {
            let destination = position_of(successor.block).ok_or_else(invalid)?;
            let dest_idx = destination as usize;
            if destination == source_u32 || preceding[dest_idx] != NO_BLOCK {
                return Err(invalid());
            }
            preceding[dest_idx] = source_u32;
            following[source] = destination;
        }
    }
    if preceding[entry as usize] != NO_BLOCK {
        return Err(invalid());
    }
    scratch.visited.clear();
    scratch.visited.resize(count, false);
    let visited = &mut scratch.visited;
    if has_jumps {
        scratch.in_degree.clear();
        scratch.in_degree.resize(count, 0u32);
        scratch.jump_target.clear();
        scratch.jump_target.resize(count, NO_BLOCK);
        let in_degree = &mut scratch.in_degree;
        let jump_target = &mut scratch.jump_target;
        for (source, block) in function.blocks.iter().enumerate() {
            let mut count_edge = |successor: &EncodedLayoutSuccessor| -> u32 {
                if let Some(destination) = position_of(successor.block) {
                    let dest_idx = destination as usize;
                    in_degree[dest_idx] = in_degree[dest_idx].saturating_add(1);
                    destination
                } else {
                    NO_BLOCK
                }
            };
            match &block.terminator {
                EncodedLayoutTerminator::Return { .. } | EncodedLayoutTerminator::Stop { .. } => {}
                EncodedLayoutTerminator::Jump { successor, .. } => {
                    jump_target[source] = count_edge(successor);
                }
                EncodedLayoutTerminator::ConditionalBranch {
                    when_nonzero,
                    when_zero,
                    ..
                } => {
                    count_edge(when_nonzero);
                    count_edge(when_zero);
                }
                EncodedLayoutTerminator::ConditionalBranchZero {
                    when_zero,
                    when_nonzero,
                    ..
                } => {
                    count_edge(when_zero);
                    count_edge(when_nonzero);
                }
                EncodedLayoutTerminator::ConditionalBranchU64LessThan {
                    when_less,
                    when_not_less,
                    ..
                }
                | EncodedLayoutTerminator::ConditionalBranchI64LessThan {
                    when_less,
                    when_not_less,
                    ..
                }
                | EncodedLayoutTerminator::ConditionalBranchU64GreaterOrEqual {
                    when_not_less,
                    when_less,
                    ..
                }
                | EncodedLayoutTerminator::ConditionalBranchI64GreaterOrEqual {
                    when_not_less,
                    when_less,
                    ..
                } => {
                    count_edge(when_less);
                    count_edge(when_not_less);
                }
                EncodedLayoutTerminator::ConditionalBranchU64LessOrEqual {
                    when_less_or_equal,
                    when_greater,
                    ..
                }
                | EncodedLayoutTerminator::ConditionalBranchU64GreaterThan {
                    when_greater,
                    when_less_or_equal,
                    ..
                } => {
                    count_edge(when_less_or_equal);
                    count_edge(when_greater);
                }
            }
        }
        scratch.chain_head.clear();
        scratch.chain_head.extend(0..count_u32);
        scratch.chain_tail.clear();
        scratch.chain_tail.extend(0..count_u32);
        let chain_head = &mut scratch.chain_head;
        let chain_tail = &mut scratch.chain_tail;
        for root in 0..count_u32 {
            if preceding[root as usize] == NO_BLOCK {
                let mut current = root;
                visited[current as usize] = true;
                while following[current as usize] != NO_BLOCK {
                    let next = following[current as usize];
                    if std::mem::replace(&mut visited[next as usize], true) {
                        return Err(invalid());
                    }
                    current = next;
                }
                chain_head[current as usize] = root;
                chain_tail[root as usize] = current;
            }
        }
        let link_jump = |source: u32,
                         destination: u32,
                         following: &mut [u32],
                         preceding: &mut [u32],
                         chain_head: &mut [u32],
                         chain_tail: &mut [u32]| {
            let src_idx = source as usize;
            let dst_idx = destination as usize;
            if following[src_idx] != NO_BLOCK
                || destination == entry
                || destination == source
                || preceding[dst_idx] != NO_BLOCK
                || chain_head[src_idx] == destination
            {
                return;
            }
            let head = chain_head[src_idx];
            let tail = chain_tail[dst_idx];
            following[src_idx] = destination;
            preceding[dst_idx] = source;
            chain_tail[head as usize] = tail;
            chain_head[tail as usize] = head;
        };
        for (source, &destination) in jump_target.iter().enumerate() {
            if destination != NO_BLOCK && in_degree[destination as usize] == 1 {
                link_jump(
                    source as u32,
                    destination,
                    following,
                    preceding,
                    chain_head,
                    chain_tail,
                );
            }
        }
        for (source, &destination) in jump_target.iter().enumerate() {
            if destination != NO_BLOCK && preceding[source] == NO_BLOCK {
                link_jump(
                    source as u32,
                    destination,
                    following,
                    preceding,
                    chain_head,
                    chain_tail,
                );
            }
        }
        for (source, &destination) in jump_target.iter().enumerate() {
            if destination != NO_BLOCK {
                link_jump(
                    source as u32,
                    destination,
                    following,
                    preceding,
                    chain_head,
                    chain_tail,
                );
            }
        }
        visited.fill(false);
    }
    let roots = std::iter::once(entry).chain(
        (0..count_u32).filter(|&index| index != entry && preceding[index as usize] == NO_BLOCK),
    );
    let mut order = Vec::with_capacity(count);
    for root in roots {
        let mut current = root;
        while current != NO_BLOCK {
            let block_index = current as usize;
            if std::mem::replace(&mut visited[block_index], true) {
                return Err(invalid());
            }
            order.push(&function.blocks[block_index]);
            current = following[block_index];
        }
    }
    if order.len() != count {
        return Err(invalid());
    }
    Ok(order)
}

#[cfg(test)]
pub(crate) fn layout(
    architecture: Architecture,
    function: &EncodedLayoutFunction,
    pre_rows: &InstructionRows<SelectedFormEncodingRow>,
    machine_rows: &InstructionRows<EncodedAlternativeRequirement>,
    physical: &ValidatedPhysicalRegisterModel,
    policy: SelectedFunctionLayoutPolicy,
    encoded: &SelectedFormEncodedRowStore,
) -> Result<ResolvedSelectedFunctionLayout, Error> {
    let mut order_scratch = OrdinaryOrderScratch::default();
    let alt_rows = InstructionRows::new(
        machine_rows
            .rows()
            .iter()
            .map(|(id, row)| (*id, &*row.alternative)),
    )
    .map_err(Error::DuplicateInstruction)?;
    layout_with_scratch(
        architecture,
        function,
        pre_rows,
        &alt_rows,
        physical,
        policy,
        encoded,
        &mut order_scratch,
    )
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn layout_with_scratch(
    architecture: Architecture,
    function: &EncodedLayoutFunction,
    pre_rows: &InstructionRows<SelectedFormEncodingRow>,
    machine_rows: &InstructionRows<selected_instructions::MachineAlternative>,
    physical: &ValidatedPhysicalRegisterModel,
    policy: SelectedFunctionLayoutPolicy,
    encoded: &SelectedFormEncodedRowStore,
    order_scratch: &mut OrdinaryOrderScratch,
) -> Result<ResolvedSelectedFunctionLayout, Error> {
    let ordered = derive_order_with_scratch(function, policy, order_scratch)?;
    let layout = derive_plan(architecture, &ordered, pre_rows)?;
    let mut blocks = Vec::with_capacity(ordered.len());
    for block in ordered {
        let block_offset = *layout
            .block_offsets
            .get(block.id)
            .ok_or(Error::OffsetOverflow)?;
        let mut instruction_offset = block_offset;
        let mut instructions = Vec::with_capacity(block.instructions.len() + 1);
        for instruction in self::instructions(block) {
            let pre = pre_rows
                .get(instruction.id)
                .ok_or(Error::MissingInstruction(instruction.id))?;
            let machine = machine_rows
                .get(instruction.id)
                .ok_or(Error::MissingInstruction(instruction.id))?;
            if machine.key != pre.alternative {
                return Err(Error::AlternativeMismatch(instruction.id));
            }
            let (
                bytes,
                branch,
                internal_machine_fixup,
                normalized_foreign_call_fixup,
                image_address_fixup,
            ) = resolve_row(
                architecture,
                block,
                instruction,
                instruction_offset,
                &layout.block_offsets,
                &layout.branches,
                machine,
                pre,
                physical,
                layout.widened_branches.contains(instruction.id),
                encoded,
                order_scratch,
            )?;
            let byte_count = u64::try_from(bytes.len()).map_err(|_| Error::OffsetOverflow)?;
            instructions.push(ResolvedSelectedFormRow {
                instruction: instruction.id,
                alternative: pre.alternative,
                offset: instruction_offset,
                bytes,
                branch,
                internal_machine_fixup,
                normalized_foreign_call_fixup,
                image_address_fixup,
            });
            instruction_offset = instruction_offset
                .checked_add(byte_count)
                .ok_or(Error::OffsetOverflow)?;
        }
        let byte_count = *layout
            .block_sizes
            .get(block.id)
            .ok_or(Error::OffsetOverflow)?;
        if instruction_offset
            != block_offset
                .checked_add(byte_count)
                .ok_or(Error::OffsetOverflow)?
        {
            return Err(Error::OffsetOverflow);
        }
        blocks.push(ResolvedSelectedBlockLayout {
            block: block.id,
            offset: block_offset,
            byte_count,
            instructions,
        });
    }
    Ok(ResolvedSelectedFunctionLayout {
        machine: function.machine,
        byte_count: layout.function_size,
        blocks,
    })
}

fn resolve_row(
    architecture: Architecture,
    block: &EncodedLayoutBlock,
    instruction: &EncodedLayoutRow,
    instruction_offset: u64,
    block_offsets: &BlockTable<u64>,
    branches: &BaselineBranchTargets,
    machine: &selected_instructions::MachineAlternative,
    pre: &SelectedFormEncodingRow,
    _physical: &ValidatedPhysicalRegisterModel,
    widened: bool,
    encoded: &SelectedFormEncodedRowStore,
    order_scratch: &mut OrdinaryOrderScratch,
) -> Result<
    (
        machine_code::InstructionBytes,
        Option<Box<ResolvedBranchEvidence>>,
        Option<Box<SelectedFormInternalMachineFixup>>,
        Option<Box<SelectedFormNormalizedForeignCallFixup>>,
        Option<Box<SelectedFormImageAddressFixup>>,
    ),
    Error,
> {
    let bytes = encoded.bytes(pre.code);
    match (&pre.machine_disposition, &pre.state) {
        (SelectedFormMachineDisposition::RetainedV1, SelectedFormEncodingState::Encoded) => Ok((
            machine_code::InstructionBytes::from_slice(bytes),
            None,
            None,
            None,
            None,
        )),
        (
            SelectedFormMachineDisposition::RetainedV1,
            SelectedFormEncodingState::UnresolvedInternalMachineCall { fixup },
        ) => Ok((
            machine_code::InstructionBytes::from_slice(bytes),
            None,
            Some(Box::new(validate_internal_fixup(
                architecture,
                instruction,
                instruction_offset,
                bytes,
                **fixup,
            )?)),
            None,
            None,
        )),
        (
            SelectedFormMachineDisposition::RetainedV1,
            SelectedFormEncodingState::UnresolvedNormalizedForeignCall { fixup },
        ) => {
            validate_foreign_fixup(architecture, instruction, instruction_offset, bytes, fixup)?;
            Ok((
                machine_code::InstructionBytes::from_slice(bytes),
                None,
                None,
                Some(Box::new(fixup.as_ref().clone())),
                None,
            ))
        }
        (
            SelectedFormMachineDisposition::RetainedV1,
            SelectedFormEncodingState::UnresolvedImageAddress { fixup },
        ) => Ok((
            machine_code::InstructionBytes::from_slice(bytes),
            None,
            None,
            None,
            Some(Box::new(validate_image_address_fixup(
                instruction,
                bytes,
                **fixup,
            )?)),
        )),
        (
            SelectedFormMachineDisposition::RetainedV1,
            SelectedFormEncodingState::DeferredControl {
                reason: DeferredControlEncodingReason::RequiresResolvedBranchLayout,
                alternatives,
            },
        ) => resolve_branch(
            architecture,
            block,
            instruction,
            instruction_offset,
            block_offsets,
            branches,
            machine,
            alternatives,
            widened,
            order_scratch,
        )
        .map(|(bytes, branch)| (bytes, branch, None, None, None)),
        _ => unexpected(instruction.id),
    }
}

fn validate_image_address_fixup(
    instruction: &EncodedLayoutRow,
    bytes: &[u8],
    fixup: SelectedFormImageAddressFixup,
) -> Result<SelectedFormImageAddressFixup, Error> {
    let EncodedLayoutOperation::ImageAddress { reference } = instruction.kind else {
        return unexpected(instruction.id);
    };
    let row_len = u64::try_from(bytes.len()).map_err(|_| Error::OffsetOverflow)?;
    let fields_inside = match fixup.fields {
        ImageAddressFields::X86_64Relative32 { patch_offset } => {
            patch_offset.checked_add(4) == Some(row_len)
        }
        ImageAddressFields::Aarch64PageAddress {
            page_patch_offset,
            page_offset_patch_offset,
        } => {
            page_patch_offset.checked_add(4) == Some(page_offset_patch_offset)
                && page_offset_patch_offset.checked_add(4) == Some(row_len)
        }
    };
    if fixup.reference != reference || !fields_inside {
        return unexpected(instruction.id);
    }
    Ok(fixup)
}

fn validate_internal_fixup(
    architecture: Architecture,
    instruction: &EncodedLayoutRow,
    instruction_offset: u64,
    bytes: &[u8],
    fixup: SelectedFormInternalMachineFixup,
) -> Result<SelectedFormInternalMachineFixup, Error> {
    let Some(callee) = instruction.kind.machine_callee() else {
        return unexpected(instruction.id);
    };
    let placeholder = match (architecture, fixup.kind) {
        (
            Architecture::X86_64,
            SelectedFormInternalMachineFixupKind::X86Relative32FromNextInstructionToInternalMachineV1
            | SelectedFormInternalMachineFixupKind::X86JumpRelative32FromNextInstructionToInternalMachineV1,
        ) => [0, 0, 0, 0],
        (
            Architecture::Aarch64,
            SelectedFormInternalMachineFixupKind::Aarch64BranchLinkImmediate26FromInstructionToInternalMachineV1,
        ) => 0x9400_0000_u32.to_le_bytes(),
        (
            Architecture::Aarch64,
            SelectedFormInternalMachineFixupKind::Aarch64BranchImmediate26FromInstructionToInternalMachineV1,
        ) => 0x1400_0000_u32.to_le_bytes(),
        _ => return unexpected(instruction.id),
    };
    if fixup.state != SelectedFormInternalMachineFixupState::UnresolvedZeroFieldV1
        || fixup.callee != callee
        || fixup.addend != 0
    {
        return unexpected(instruction.id);
    }
    validate_unresolved_field(
        instruction,
        instruction_offset,
        bytes,
        fixup.patch_row_offset,
        fixup.patch_byte_width,
        fixup.opcode_row_offset,
        fixup.reference_row_offset,
        placeholder,
    )?;
    Ok(fixup)
}

fn validate_foreign_fixup(
    architecture: Architecture,
    instruction: &EncodedLayoutRow,
    instruction_offset: u64,
    bytes: &[u8],
    fixup: &SelectedFormNormalizedForeignCallFixup,
) -> Result<(), Error> {
    let EncodedLayoutOperation::NormalizedForeignCall { boundary, ordinal } = instruction.kind
    else {
        return unexpected(instruction.id);
    };
    let placeholder = match (architecture, fixup.kind) {
        (
            Architecture::X86_64,
            SelectedFormNormalizedForeignCallFixupKind::X86Relative32FromNextInstructionToNormalizedForeignImportV1,
        ) => [0, 0, 0, 0],
        (
            Architecture::Aarch64,
            SelectedFormNormalizedForeignCallFixupKind::Aarch64BranchLinkImmediate26FromInstructionToNormalizedForeignImportV1,
        ) => 0x9400_0000_u32.to_le_bytes(),
        _ => return unexpected(instruction.id),
    };
    if (fixup.state
        == SelectedFormNormalizedForeignCallFixupState::UnresolvedFixedActivationFieldV1
        && !fixup.callbacks.is_empty())
        || fixup.boundary != boundary
        || fixup.ordinal != ordinal
        || fixup.addend != 0
    {
        return unexpected(instruction.id);
    }
    validate_unresolved_field(
        instruction,
        instruction_offset,
        bytes,
        fixup.patch_row_offset,
        fixup.patch_byte_width,
        fixup.opcode_row_offset,
        fixup.reference_row_offset,
        placeholder,
    )?;
    validate_callback_materializations(
        architecture,
        instruction,
        bytes,
        fixup.opcode_row_offset,
        &fixup.callbacks,
    )?;
    Ok(())
}

fn validate_unresolved_field(
    instruction: &EncodedLayoutRow,
    instruction_offset: u64,
    bytes: &[u8],
    patch_row_offset: u16,
    patch_byte_width: u8,
    opcode_row_offset: u16,
    reference_row_offset: u16,
    placeholder: [u8; 4],
) -> Result<(), Error> {
    let patch_start = usize::from(patch_row_offset);
    let patch_end = patch_start
        .checked_add(usize::from(patch_byte_width))
        .ok_or(Error::OffsetOverflow)?;
    if bytes.get(patch_start..patch_end) != Some(placeholder.as_slice()) {
        return unexpected(instruction.id);
    }
    let row_len = u64::try_from(bytes.len()).map_err(|_| Error::OffsetOverflow)?;
    let row_end = instruction_offset
        .checked_add(row_len)
        .ok_or(Error::OffsetOverflow)?;
    let opcode = instruction_offset.checked_add(u64::from(opcode_row_offset));
    let reference = instruction_offset.checked_add(u64::from(reference_row_offset));
    if opcode.is_none_or(|at| at >= row_end) || reference.is_none_or(|at| at > row_end) {
        return unexpected(instruction.id);
    }
    Ok(())
}

fn validate_callback_materializations(
    architecture: Architecture,
    instruction: &EncodedLayoutRow,
    bytes: &[u8],
    opcode_row_offset: u16,
    callbacks: &[SelectedFormCallbackMaterialization],
) -> Result<(), Error> {
    let row_len = u64::try_from(bytes.len()).map_err(|_| Error::OffsetOverflow)?;
    let mut cursor = 0_u64;
    for callback in callbacks {
        let materialization_end = u64::from(callback.code_row_offset)
            .checked_add(u64::from(callback.code_byte_count))
            .ok_or(Error::OffsetOverflow)?;
        if u64::from(callback.code_row_offset) != cursor
            || materialization_end > row_len
            || materialization_end > u64::from(opcode_row_offset)
        {
            return unexpected(instruction.id);
        }
        let group = bytes
            .get(cursor as usize..materialization_end as usize)
            .ok_or(Error::OffsetOverflow)?;
        let zero_patch = |offset: u16| -> Result<bool, Error> {
            let start = usize::from(offset)
                .checked_sub(cursor as usize)
                .ok_or(Error::OffsetOverflow)?;
            let end = start.checked_add(4).ok_or(Error::OffsetOverflow)?;
            Ok(u64::from(offset) >= cursor
                && u64::from(offset).checked_add(4) <= Some(materialization_end)
                && group.get(start..end) == Some(&[0, 0, 0, 0]))
        };
        match (architecture, callback.encoding) {
            (
                Architecture::X86_64,
                SelectedFormCallbackMaterializationEncoding::X86_64Relative32 { patch_row_offset },
            ) => {
                if patch_row_offset as u64 != cursor + 3 || !zero_patch(patch_row_offset)? {
                    return unexpected(instruction.id);
                }
            }
            (
                Architecture::Aarch64,
                SelectedFormCallbackMaterializationEncoding::Aarch64PageAddress {
                    page_patch_row_offset,
                    page_offset_patch_row_offset,
                },
            ) => {
                if matches!(
                    callback.destination,
                    CallbackAddressDestination::OutgoingStack { .. }
                ) || page_patch_row_offset as u64 != cursor
                    || page_offset_patch_row_offset as u64 != cursor + 4
                {
                    return unexpected(instruction.id);
                }
                // Encoding owns the address recipe. Layout checks only that
                // both relocation fields are present and still unbound.
                let fields = group
                    .get(..8)
                    .ok_or(Error::UnexpectedEncodingState(instruction.id))?;
                let page =
                    u32::from_le_bytes(fields[..4].try_into().map_err(|_| Error::OffsetOverflow)?);
                let offset =
                    u32::from_le_bytes(fields[4..8].try_into().map_err(|_| Error::OffsetOverflow)?);
                // `0x60ff_ffe0` masks AArch64 `adrp` immlo (bits 30..29) + immhi (bits 23..5);
                // `0x003f_fc00` masks `add` imm12 (bits 21..10). Both must still be zero.
                if page & 0x60ff_ffe0 != 0 || offset & 0x003f_fc00 != 0 {
                    return unexpected(instruction.id);
                }
            }
            _ => return unexpected(instruction.id),
        }
        cursor = materialization_end;
    }
    if u64::from(opcode_row_offset) != cursor {
        return unexpected(instruction.id);
    }
    Ok(())
}

fn resolve_branch(
    architecture: Architecture,
    block: &EncodedLayoutBlock,
    instruction: &EncodedLayoutRow,
    instruction_offset: u64,
    block_offsets: &BlockTable<u64>,
    branches: &BaselineBranchTargets,
    machine: &selected_instructions::MachineAlternative,
    alternatives: &machine_code::EncodedControlAlternatives,
    widened: bool,
    order_scratch: &mut OrdinaryOrderScratch,
) -> Result<
    (
        machine_code::InstructionBytes,
        Option<Box<ResolvedBranchEvidence>>,
    ),
    Error,
> {
    if let EncodedLayoutTerminator::Jump {
        instruction: jump,
        successor,
    } = &block.terminator
    {
        if jump.id != instruction.id {
            return unexpected(instruction.id);
        }
        let target_block = branches
            .elided_jump_target(instruction.id)
            .unwrap_or_else(|| branches.resolve(successor.block));
        let target_offset = *block_offsets
            .get(target_block)
            .ok_or(Error::BranchFallthroughMismatch(instruction.id))?;
        let encoded = &alternatives.baseline;
        if encoded.alternative != machine.key {
            return Err(Error::AlternativeMismatch(instruction.id));
        }
        if encoded.footprint.encoded != machine.encoded {
            return unexpected(instruction.id);
        }
        let effects = order_scratch.intern_effects(&encoded.footprint.encoded);
        if branches.is_elided(instruction.id) {
            if target_offset != instruction_offset {
                return Err(Error::BranchFallthroughMismatch(instruction.id));
            }
            return Ok((
                machine_code::InstructionBytes::empty(),
                Some(Box::new(ResolvedBranchEvidence::Jump(
                    ResolvedJumpEvidence {
                        source_block: block.id,
                        target_edge: successor.psi_edge,
                        target_block,
                        target_offset,
                        byte_displacement: 0,
                        decoded_effects: effects,
                    },
                ))),
            ));
        }
        // x86-64 PC-relative displacements measure from the end of the branch;
        // AArch64 displacements measure from the branch instruction's own offset.
        let instr_disp = byte_displacement(target_offset, instruction_offset)?;
        let displacement = match architecture {
            Architecture::X86_64 => byte_displacement(
                target_offset,
                instruction_offset
                    .checked_add(encoded.bytes.len() as u64)
                    .ok_or(Error::OffsetOverflow)?,
            )?,
            Architecture::Aarch64 => instr_disp,
            Architecture::Riscv64
            | Architecture::Alpha
            | Architecture::Wasm32
            | Architecture::Wasm64 => {
                return Err(Error::UnexpectedEncodingState(instruction.id));
            }
        };
        let bytes = encoded
            .patch(instr_disp)
            .map_err(|_| Error::UnexpectedEncodingState(instruction.id))?;
        if !declared_size_matches(machine.size, bytes.len() as u64) {
            return unexpected(instruction.id);
        }
        return Ok((
            machine_code::InstructionBytes::from_vec(bytes),
            Some(Box::new(ResolvedBranchEvidence::Jump(
                ResolvedJumpEvidence {
                    source_block: block.id,
                    target_edge: successor.psi_edge,
                    target_block,
                    target_offset,
                    byte_displacement: displacement,
                    decoded_effects: effects,
                },
            ))),
        ));
    }
    let Some(descriptor) = conditional_branch_descriptor(block) else {
        return unexpected(instruction.id);
    };
    let ConditionalBranchDescriptor {
        predicate,
        terminator,
        when_taken,
        when_fallthrough,
    } = descriptor;
    if terminator.id != instruction.id {
        return unexpected(instruction.id);
    }
    if machine.key.family != conditional_branch_family(predicate) {
        return Err(Error::AlternativeMismatch(instruction.id));
    }
    let taken_block = branches.resolve(when_taken.block);
    let taken_offset = *block_offsets
        .get(taken_block)
        .ok_or(Error::BranchFallthroughMismatch(instruction.id))?;
    let fallthrough_offset = *block_offsets
        .get(when_fallthrough.block)
        .ok_or(Error::BranchFallthroughMismatch(instruction.id))?;
    let encoded = if widened {
        alternatives
            .widened
            .as_ref()
            .ok_or(Error::UnexpectedEncodingState(instruction.id))?
    } else {
        &alternatives.baseline
    };
    let byte_count = u64::try_from(encoded.bytes.len()).map_err(|_| Error::OffsetOverflow)?;
    let branch_end = instruction_offset
        .checked_add(byte_count)
        .ok_or(Error::OffsetOverflow)?;
    if fallthrough_offset != branch_end {
        return Err(Error::BranchFallthroughMismatch(instruction.id));
    }
    // x86-64 PC-relative displacements measure from the end of the branch;
    // AArch64 displacements measure from the branch instruction's own offset.
    let instr_disp = byte_displacement(taken_offset, instruction_offset)?;
    let displacement = match architecture {
        Architecture::X86_64 => byte_displacement(taken_offset, branch_end)?,
        Architecture::Aarch64 => instr_disp,
        Architecture::Riscv64
        | Architecture::Alpha
        | Architecture::Wasm32
        | Architecture::Wasm64 => {
            return Err(Error::UnexpectedEncodingState(instruction.id));
        }
    };

    if encoded.alternative != machine.key {
        return Err(Error::AlternativeMismatch(instruction.id));
    }
    let bytes = encoded
        .patch(instr_disp)
        .map_err(|_| Error::UnexpectedEncodingState(instruction.id))?;
    if encoded.footprint.encoded != machine.encoded {
        return Err(Error::BranchEffectsMismatch(instruction.id));
    }
    let register_reads = order_scratch.intern_reads(&encoded.footprint.register_reads);
    let effects = order_scratch.intern_effects(&encoded.footprint.encoded);
    if u64::try_from(bytes.len()).ok() != Some(byte_count)
        || !declared_size_matches(machine.size, byte_count)
    {
        return Err(Error::BranchSizeMismatch(instruction.id));
    }
    Ok((
        machine_code::InstructionBytes::from_vec(bytes),
        Some(Box::new(ResolvedBranchEvidence::Conditional(
            ResolvedConditionalBranchEvidence {
                predicate,
                source_block: block.id,
                when_taken_edge: when_taken.psi_edge,
                when_taken_block: taken_block,
                when_taken_offset: taken_offset,
                when_fallthrough_edge: when_fallthrough.psi_edge,
                when_fallthrough_block: when_fallthrough.block,
                when_fallthrough_offset: fallthrough_offset,
                byte_displacement: displacement,
                decoded_register_reads: register_reads,
                decoded_effects: effects,
            },
        ))),
    ))
}

#[cfg(test)]
mod tests {
    fn derive_order(
        function: &selected_instructions::SelectedFunction,
        policy: crate::SelectedFunctionLayoutPolicy,
    ) -> Result<
        Vec<&selected_instructions::SelectedBlock>,
        crate::OptimizedResolvedSelectedFormLayoutError,
    > {
        crate::order_suite::projected_order(function, policy, super::derive_order)
    }
    crate::order_suite::order_suite!(derive_order);

    #[test]
    fn block_position_lookup_covers_dense_direct_sorted_unsorted_and_duplicates() {
        use machine_code::layout_requirements::{
            EncodedLayoutBlock, EncodedLayoutOperation, EncodedLayoutRow, EncodedLayoutTerminator,
        };
        use selected_instructions::{SelectedBlockId, SelectedInstructionId};

        let make_block = |id: u32| EncodedLayoutBlock {
            id: SelectedBlockId(id),
            instructions: Vec::new(),
            terminator: EncodedLayoutTerminator::Return {
                instruction: EncodedLayoutRow {
                    id: SelectedInstructionId(id),
                    kind: EncodedLayoutOperation::Ordinary,
                },
            },
        };

        // 1. Dense 0..N uses zero-alloc Dense.
        let dense: Vec<_> = (0..6).map(make_block).collect();
        let dense_lookup = super::BlockPositionLookup::build(&dense).unwrap();
        assert!(matches!(dense_lookup, super::BlockPositionLookup::Dense(6)));
        for id in 0..6 {
            assert_eq!(dense_lookup.get(SelectedBlockId(id)), Some(id));
        }
        assert_eq!(dense_lookup.get(SelectedBlockId(6)), None);

        // 2. Sparse strictly sorted uses zero-alloc DirectSorted.
        let sparse_sorted: Vec<_> = [0, 5, 12, 40, 99].into_iter().map(make_block).collect();
        let sorted_lookup = super::BlockPositionLookup::build(&sparse_sorted).unwrap();
        assert!(matches!(
            sorted_lookup,
            super::BlockPositionLookup::DirectSorted(_)
        ));
        assert_eq!(sorted_lookup.get(SelectedBlockId(0)), Some(0));
        assert_eq!(sorted_lookup.get(SelectedBlockId(12)), Some(2));
        assert_eq!(sorted_lookup.get(SelectedBlockId(99)), Some(4));
        assert_eq!(sorted_lookup.get(SelectedBlockId(13)), None);

        // 3. Unsorted uses SortedIndex.
        let unsorted: Vec<_> = [30, 10, 40, 20].into_iter().map(make_block).collect();
        let unsorted_lookup = super::BlockPositionLookup::build(&unsorted).unwrap();
        assert!(matches!(
            unsorted_lookup,
            super::BlockPositionLookup::SortedIndex(_)
        ));
        assert_eq!(unsorted_lookup.get(SelectedBlockId(30)), Some(0));
        assert_eq!(unsorted_lookup.get(SelectedBlockId(10)), Some(1));
        assert_eq!(unsorted_lookup.get(SelectedBlockId(20)), Some(3));
        assert_eq!(unsorted_lookup.get(SelectedBlockId(25)), None);

        // 4. Duplicate block IDs (sorted or unsorted) are rejected.
        let dup_sorted: Vec<_> = [0, 5, 5, 10].into_iter().map(make_block).collect();
        assert!(super::BlockPositionLookup::build(&dup_sorted).is_none());
        let dup_unsorted: Vec<_> = [10, 5, 10].into_iter().map(make_block).collect();
        assert!(super::BlockPositionLookup::build(&dup_unsorted).is_none());
    }
}
