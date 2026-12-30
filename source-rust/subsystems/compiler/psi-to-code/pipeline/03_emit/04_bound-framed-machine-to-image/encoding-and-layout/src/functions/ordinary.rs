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
    SortedIndex(arena::DirectProbeTable<u32, u32>),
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
        let mut positions = arena::DirectProbeTable::with_capacity(blocks.len());
        for (position, block) in blocks.iter().enumerate() {
            if positions.insert(block.id.0, position as u32).is_some() {
                return None;
            }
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
            Self::SortedIndex(positions) => positions.get(identity.0),
        }
    }
}

#[derive(Clone, Copy)]
struct OrderBlockState {
    following: u32,
    preceding: u32,
    in_degree: u32,
    jump_target: u32,
    chain_head: u32,
    chain_tail: u32,
    visited: bool,
}

impl OrderBlockState {
    const EMPTY: Self = Self {
        following: NO_BLOCK,
        preceding: NO_BLOCK,
        in_degree: 0,
        jump_target: NO_BLOCK,
        chain_head: 0,
        chain_tail: 0,
        visited: false,
    };
}

#[derive(Clone, Copy)]
enum TrampolineState {
    Forward(u32),
    Visiting,
    Cycle,
    End(u32, selected_instructions::SelectedBlockId),
}

#[derive(Default)]
pub(crate) struct OrdinaryOrderScratch {
    blocks: Vec<OrderBlockState>,
    order_indices: Vec<u32>,
    ord_pos_of_orig: Vec<u32>,
    block_row_starts: Vec<u32>,
    zero_body: Vec<bool>,
    deferred_jump: Vec<
        Option<(
            selected_instructions::SelectedInstructionId,
            selected_instructions::SelectedBlockId,
            u32,
        )>,
    >,
    trampoline_states: Vec<TrampolineState>,
    trampoline_path: Vec<u32>,
    elided_jump_target: Vec<Option<selected_instructions::SelectedBlockId>>,
    block_offsets: Vec<u64>,
    block_sizes: Vec<u64>,
    term_offsets: Vec<u64>,
    widened_block: Vec<bool>,
    seen_ids: Vec<selected_instructions::SelectedInstructionId>,
}

impl OrdinaryOrderScratch {
    pub(crate) fn buffer_bytes(&self) -> usize {
        self.blocks.capacity() * size_of::<OrderBlockState>()
            + self.order_indices.capacity() * size_of::<u32>()
            + self.ord_pos_of_orig.capacity() * size_of::<u32>()
            + self.block_row_starts.capacity() * size_of::<u32>()
            + self.zero_body.capacity() * size_of::<bool>()
            + self.deferred_jump.capacity()
                * size_of::<
                    Option<(
                        selected_instructions::SelectedInstructionId,
                        selected_instructions::SelectedBlockId,
                        u32,
                    )>,
                >()
            + self.trampoline_states.capacity() * size_of::<TrampolineState>()
            + self.trampoline_path.capacity() * size_of::<u32>()
            + self.elided_jump_target.capacity()
                * size_of::<Option<selected_instructions::SelectedBlockId>>()
            + self.block_offsets.capacity() * size_of::<u64>()
            + self.block_sizes.capacity() * size_of::<u64>()
            + self.term_offsets.capacity() * size_of::<u64>()
            + self.widened_block.capacity() * size_of::<bool>()
            + self.seen_ids.capacity() * size_of::<selected_instructions::SelectedInstructionId>()
    }
}

pub(crate) struct OrdinaryLayoutInputs<'a> {
    pub(crate) architecture: Architecture,
    pub(crate) function: &'a EncodedLayoutFunction,
    pub(crate) pre_rows: &'a InstructionRows<'a, SelectedFormEncodingRow>,
    pub(crate) machine_rows: &'a InstructionRows<'a, selected_instructions::MachineAlternative>,
    pub(crate) policy: SelectedFunctionLayoutPolicy,
    pub(crate) encoded: &'a SelectedFormEncodedRowStore,
}

pub(crate) type BranchEffectsInternTable =
    Vec<std::sync::Arc<selected_instructions::MachineEncodedEffects>>;
pub(crate) type BranchReadsInternTable = Vec<std::sync::Arc<[register_model::RegisterViewId]>>;

struct RowResolutionContext<'a> {
    architecture: Architecture,
    block: &'a EncodedLayoutBlock,
    instruction: &'a EncodedLayoutRow,
    instruction_offset: u64,
    block_offsets: &'a BlockTable<u64>,
    branches: &'a BaselineBranchTargets,
    machine: &'a selected_instructions::MachineAlternative,
    widened: bool,
}

impl OrdinaryOrderScratch {
    pub(crate) fn derive_order<'a>(
        &mut self,
        function: &'a EncodedLayoutFunction,
        policy: SelectedFunctionLayoutPolicy,
    ) -> Result<Vec<&'a EncodedLayoutBlock>, Error> {
        derive_order_into(function, policy, self)
    }

    pub(crate) fn layout(
        &mut self,
        inputs: &OrdinaryLayoutInputs<'_>,
        branch_effects: &mut BranchEffectsInternTable,
        branch_reads: &mut BranchReadsInternTable,
    ) -> Result<ResolvedSelectedFunctionLayout, Error> {
        layout_into(inputs, self, branch_effects, branch_reads)
    }

    /// Directly resolve layout from live `&SelectedFunction`,
    /// `PostAllocationMachineFunction`, and flat `enc_rows` without building
    /// per-block `EncodedLayoutBlock`, `InstructionRows`, `BlockTable`, or
    /// `InstructionTable` copies. Returns `(resolved_layout, has_deferred_control)`.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn layout_selected_streamed(
        &mut self,
        architecture: Architecture,
        selected: &selected_instructions::SelectedFunction,
        machine_fn: post_allocation_machine::PostAllocationMachineFunction<'_>,
        enc_rows: &[SelectedFormEncodingRow],
        encoded: &SelectedFormEncodedRowStore,
        branch_effects: &mut BranchEffectsInternTable,
        branch_reads: &mut BranchReadsInternTable,
        recycled: Vec<ResolvedSelectedBlockLayout>,
    ) -> Result<(ResolvedSelectedFunctionLayout, bool), Error> {
        layout_selected_streamed_into(
            architecture,
            selected,
            machine_fn,
            enc_rows,
            encoded,
            self,
            branch_effects,
            branch_reads,
            recycled,
        )
    }
}

fn intern_effects(
    branch_effects: &mut Vec<std::sync::Arc<selected_instructions::MachineEncodedEffects>>,
    effects: &selected_instructions::MachineEncodedEffects,
) -> std::sync::Arc<selected_instructions::MachineEncodedEffects> {
    for existing in branch_effects.iter() {
        if existing.as_ref() == effects {
            return std::sync::Arc::clone(existing);
        }
    }
    let shared = std::sync::Arc::new(effects.clone());
    if branch_effects.len() < 256 {
        branch_effects.push(std::sync::Arc::clone(&shared));
    }
    shared
}

fn intern_reads(
    branch_reads: &mut Vec<std::sync::Arc<[register_model::RegisterViewId]>>,
    reads: &[register_model::RegisterViewId],
) -> std::sync::Arc<[register_model::RegisterViewId]> {
    for existing in branch_reads.iter() {
        if existing.as_ref() == reads {
            return std::sync::Arc::clone(existing);
        }
    }
    let shared: std::sync::Arc<[register_model::RegisterViewId]> = std::sync::Arc::from(reads);
    if branch_reads.len() < 256 {
        branch_reads.push(std::sync::Arc::clone(&shared));
    }
    shared
}

#[cfg(test)]
pub(crate) fn derive_order(
    function: &EncodedLayoutFunction,
    policy: SelectedFunctionLayoutPolicy,
) -> Result<Vec<&EncodedLayoutBlock>, Error> {
    OrdinaryOrderScratch::default().derive_order(function, policy)
}

fn derive_order_into<'a>(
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
    scratch.blocks.clear();
    scratch.blocks.resize(count, OrderBlockState::EMPTY);
    let blocks = &mut scratch.blocks;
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
            if destination == source_u32 || blocks[dest_idx].preceding != NO_BLOCK {
                return Err(invalid());
            }
            blocks[dest_idx].preceding = source_u32;
            blocks[source].following = destination;
        }
    }
    if blocks[entry as usize].preceding != NO_BLOCK {
        return Err(invalid());
    }
    if has_jumps {
        for (source, block) in function.blocks.iter().enumerate() {
            let mut count_edge = |successor: &EncodedLayoutSuccessor| -> u32 {
                if let Some(destination) = position_of(successor.block) {
                    let dest_idx = destination as usize;
                    blocks[dest_idx].in_degree = blocks[dest_idx].in_degree.saturating_add(1);
                    destination
                } else {
                    NO_BLOCK
                }
            };
            match &block.terminator {
                EncodedLayoutTerminator::Return { .. } | EncodedLayoutTerminator::Stop { .. } => {}
                EncodedLayoutTerminator::Jump { successor, .. } => {
                    blocks[source].jump_target = count_edge(successor);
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
        for (index, state) in blocks.iter_mut().enumerate() {
            let index_u32 = index as u32;
            state.chain_head = index_u32;
            state.chain_tail = index_u32;
        }
        for root in 0..count_u32 {
            if blocks[root as usize].preceding == NO_BLOCK {
                let mut current = root;
                blocks[current as usize].visited = true;
                while blocks[current as usize].following != NO_BLOCK {
                    let next = blocks[current as usize].following;
                    if std::mem::replace(&mut blocks[next as usize].visited, true) {
                        return Err(invalid());
                    }
                    current = next;
                }
                blocks[current as usize].chain_head = root;
                blocks[root as usize].chain_tail = current;
            }
        }
        let link_jump = |source: u32, destination: u32, blocks: &mut [OrderBlockState]| {
            let src_idx = source as usize;
            let destination_index = destination as usize;
            if blocks[src_idx].following != NO_BLOCK
                || destination == entry
                || destination == source
                || blocks[destination_index].preceding != NO_BLOCK
                || blocks[src_idx].chain_head == destination
            {
                return;
            }
            let head = blocks[src_idx].chain_head;
            let tail = blocks[destination_index].chain_tail;
            blocks[src_idx].following = destination;
            blocks[destination_index].preceding = source;
            blocks[head as usize].chain_tail = tail;
            blocks[tail as usize].chain_head = head;
        };
        for source in 0..count {
            let destination = blocks[source].jump_target;
            if destination != NO_BLOCK && blocks[destination as usize].in_degree == 1 {
                link_jump(source as u32, destination, blocks);
            }
        }
        for source in 0..count {
            let destination = blocks[source].jump_target;
            if destination != NO_BLOCK && blocks[source].preceding == NO_BLOCK {
                link_jump(source as u32, destination, blocks);
            }
        }
        for source in 0..count {
            let destination = blocks[source].jump_target;
            if destination != NO_BLOCK {
                link_jump(source as u32, destination, blocks);
            }
        }
        for state in blocks.iter_mut() {
            state.visited = false;
        }
    }
    let mut order = Vec::with_capacity(count);
    for root in std::iter::once(entry).chain(0..count_u32) {
        if root != entry && blocks[root as usize].preceding != NO_BLOCK {
            continue;
        }
        if root == entry && blocks[entry as usize].visited {
            continue;
        }
        let mut current = root;
        while current != NO_BLOCK {
            let block_index = current as usize;
            if std::mem::replace(&mut blocks[block_index].visited, true) {
                return Err(invalid());
            }
            order.push(&function.blocks[block_index]);
            current = blocks[block_index].following;
        }
    }
    if order.len() != count {
        return Err(invalid());
    }
    Ok(order)
}

fn layout_into(
    inputs: &OrdinaryLayoutInputs<'_>,
    order_scratch: &mut OrdinaryOrderScratch,
    branch_effects: &mut BranchEffectsInternTable,
    branch_reads: &mut BranchReadsInternTable,
) -> Result<ResolvedSelectedFunctionLayout, Error> {
    let OrdinaryLayoutInputs {
        architecture,
        function,
        pre_rows,
        machine_rows,
        policy,
        encoded,
    } = *inputs;
    let ordered = order_scratch.derive_order(function, policy)?;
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
                &RowResolutionContext {
                    architecture,
                    block,
                    instruction,
                    instruction_offset,
                    block_offsets: &layout.block_offsets,
                    branches: &layout.branches,
                    machine,
                    widened: layout.widened_branches.contains(instruction.id),
                },
                pre,
                encoded,
                branch_effects,
                branch_reads,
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
    context: &RowResolutionContext<'_>,
    pre: &SelectedFormEncodingRow,
    encoded: &SelectedFormEncodedRowStore,
    branch_effects: &mut BranchEffectsInternTable,
    branch_reads: &mut BranchReadsInternTable,
) -> Result<
    (
        machine_code::InstructionBytes,
        Option<std::sync::Arc<ResolvedBranchEvidence>>,
        Option<std::sync::Arc<SelectedFormInternalMachineFixup>>,
        Option<std::sync::Arc<SelectedFormNormalizedForeignCallFixup>>,
        Option<std::sync::Arc<SelectedFormImageAddressFixup>>,
    ),
    Error,
> {
    let RowResolutionContext {
        architecture,
        instruction,
        instruction_offset,
        ..
    } = *context;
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
            Some(std::sync::Arc::new(validate_internal_fixup(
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
                Some(std::sync::Arc::clone(fixup)),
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
            Some(std::sync::Arc::new(validate_image_address_fixup(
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
        ) => resolve_branch(context, alternatives, branch_effects, branch_reads)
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
    validate_image_address_fixup_fields(instruction.id, reference, bytes, fixup)
}

fn validate_image_address_fixup_fields(
    instruction_id: selected_instructions::SelectedInstructionId,
    reference: selected_instructions::SelectedImageAddressReference,
    bytes: &[u8],
    fixup: SelectedFormImageAddressFixup,
) -> Result<SelectedFormImageAddressFixup, Error> {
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
        return unexpected(instruction_id);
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
    validate_internal_fixup_fields(
        architecture,
        instruction.id,
        instruction.kind.machine_callee(),
        instruction_offset,
        bytes,
        fixup,
    )
}

fn validate_internal_fixup_fields(
    architecture: Architecture,
    instruction_id: selected_instructions::SelectedInstructionId,
    callee: Option<semantic_vocabulary::MachineId>,
    instruction_offset: u64,
    bytes: &[u8],
    fixup: SelectedFormInternalMachineFixup,
) -> Result<SelectedFormInternalMachineFixup, Error> {
    let Some(callee) = callee else {
        return unexpected(instruction_id);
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
        _ => return unexpected(instruction_id),
    };
    if fixup.state != SelectedFormInternalMachineFixupState::UnresolvedZeroFieldV1
        || fixup.callee != callee
        || fixup.addend != 0
    {
        return unexpected(instruction_id);
    }
    validate_unresolved_field_id(
        instruction_id,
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
    validate_foreign_fixup_fields(
        architecture,
        instruction.id,
        boundary,
        ordinal,
        instruction_offset,
        bytes,
        fixup,
    )
}

fn validate_foreign_fixup_fields(
    architecture: Architecture,
    instruction_id: selected_instructions::SelectedInstructionId,
    boundary: semantic_vocabulary::BoundaryMachineId,
    ordinal: u32,
    instruction_offset: u64,
    bytes: &[u8],
    fixup: &SelectedFormNormalizedForeignCallFixup,
) -> Result<(), Error> {
    let placeholder = match (architecture, fixup.kind) {
        (
            Architecture::X86_64,
            SelectedFormNormalizedForeignCallFixupKind::X86Relative32FromNextInstructionToNormalizedForeignImportV1,
        ) => [0, 0, 0, 0],
        (
            Architecture::Aarch64,
            SelectedFormNormalizedForeignCallFixupKind::Aarch64BranchLinkImmediate26FromInstructionToNormalizedForeignImportV1,
        ) => 0x9400_0000_u32.to_le_bytes(),
        _ => return unexpected(instruction_id),
    };
    if (fixup.state
        == SelectedFormNormalizedForeignCallFixupState::UnresolvedFixedActivationFieldV1
        && !fixup.callbacks.is_empty())
        || fixup.boundary != boundary
        || fixup.ordinal != ordinal
        || fixup.addend != 0
    {
        return unexpected(instruction_id);
    }
    validate_unresolved_field_id(
        instruction_id,
        instruction_offset,
        bytes,
        fixup.patch_row_offset,
        fixup.patch_byte_width,
        fixup.opcode_row_offset,
        fixup.reference_row_offset,
        placeholder,
    )?;
    validate_callback_materializations_id(
        architecture,
        instruction_id,
        bytes,
        fixup.opcode_row_offset,
        &fixup.callbacks,
    )?;
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn validate_unresolved_field_id(
    instruction_id: selected_instructions::SelectedInstructionId,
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
        return unexpected(instruction_id);
    }
    let row_len = u64::try_from(bytes.len()).map_err(|_| Error::OffsetOverflow)?;
    let row_end = instruction_offset
        .checked_add(row_len)
        .ok_or(Error::OffsetOverflow)?;
    let opcode = instruction_offset.checked_add(u64::from(opcode_row_offset));
    let reference = instruction_offset.checked_add(u64::from(reference_row_offset));
    if !opcode.is_some_and(|at| at < row_end) || !reference.is_some_and(|at| at <= row_end) {
        return unexpected(instruction_id);
    }
    Ok(())
}

fn validate_callback_materializations_id(
    architecture: Architecture,
    instruction_id: selected_instructions::SelectedInstructionId,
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
            return unexpected(instruction_id);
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
                    return unexpected(instruction_id);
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
                    return unexpected(instruction_id);
                }
                let fields = group
                    .get(..8)
                    .ok_or(Error::UnexpectedEncodingState(instruction_id))?;
                let page =
                    u32::from_le_bytes(fields[..4].try_into().map_err(|_| Error::OffsetOverflow)?);
                let offset =
                    u32::from_le_bytes(fields[4..8].try_into().map_err(|_| Error::OffsetOverflow)?);
                if page & 0x60ff_ffe0 != 0 || offset & 0x003f_fc00 != 0 {
                    return unexpected(instruction_id);
                }
            }
            _ => return unexpected(instruction_id),
        }
        cursor = materialization_end;
    }
    if u64::from(opcode_row_offset) != cursor {
        return unexpected(instruction_id);
    }
    Ok(())
}

fn resolve_branch(
    context: &RowResolutionContext<'_>,
    alternatives: &machine_code::EncodedControlAlternatives,
    branch_effects: &mut BranchEffectsInternTable,
    branch_reads: &mut BranchReadsInternTable,
) -> Result<
    (
        machine_code::InstructionBytes,
        Option<std::sync::Arc<ResolvedBranchEvidence>>,
    ),
    Error,
> {
    let RowResolutionContext {
        architecture,
        block,
        instruction,
        instruction_offset,
        block_offsets,
        branches,
        machine,
        widened,
    } = *context;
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
        let effects = intern_effects(branch_effects, &encoded.footprint.encoded);
        if branches.is_elided(instruction.id) {
            if target_offset != instruction_offset {
                return Err(Error::BranchFallthroughMismatch(instruction.id));
            }
            return Ok((
                machine_code::InstructionBytes::empty(),
                Some(std::sync::Arc::new(ResolvedBranchEvidence::Jump(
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
        let instruction_disp = byte_displacement(target_offset, instruction_offset)?;
        let displacement = match architecture {
            Architecture::X86_64 => byte_displacement(
                target_offset,
                instruction_offset
                    .checked_add(encoded.bytes.len() as u64)
                    .ok_or(Error::OffsetOverflow)?,
            )?,
            Architecture::Aarch64 => instruction_disp,
            Architecture::Riscv64
            | Architecture::Alpha
            | Architecture::Wasm32
            | Architecture::Wasm64 => {
                return Err(Error::UnexpectedEncodingState(instruction.id));
            }
        };
        let bytes = encoded
            .patch(instruction_disp)
            .map_err(|_| Error::UnexpectedEncodingState(instruction.id))?;
        if !declared_size_matches(machine.size, bytes.len() as u64) {
            return unexpected(instruction.id);
        }
        return Ok((
            machine_code::InstructionBytes::from_vec(bytes),
            Some(std::sync::Arc::new(ResolvedBranchEvidence::Jump(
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
    let instruction_disp = byte_displacement(taken_offset, instruction_offset)?;
    let displacement = match architecture {
        Architecture::X86_64 => byte_displacement(taken_offset, branch_end)?,
        Architecture::Aarch64 => instruction_disp,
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
        .patch(instruction_disp)
        .map_err(|_| Error::UnexpectedEncodingState(instruction.id))?;
    if encoded.footprint.encoded != machine.encoded {
        return Err(Error::BranchEffectsMismatch(instruction.id));
    }
    let register_reads = intern_reads(branch_reads, &encoded.footprint.register_reads);
    let effects = intern_effects(branch_effects, &encoded.footprint.encoded);
    if u64::try_from(bytes.len()).ok() != Some(byte_count)
        || !declared_size_matches(machine.size, byte_count)
    {
        return Err(Error::BranchSizeMismatch(instruction.id));
    }
    Ok((
        machine_code::InstructionBytes::from_vec(bytes),
        Some(std::sync::Arc::new(ResolvedBranchEvidence::Conditional(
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

enum SelectedBlockPositionLookup<'a> {
    Dense(u32),
    DirectSorted(&'a selected_instructions::SelectedBlocks),
    SortedIndex(arena::DirectProbeTable<u32, u32>),
}

impl<'a> SelectedBlockPositionLookup<'a> {
    fn build(blocks: &'a selected_instructions::SelectedBlocks) -> Option<Self> {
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
        let mut positions = arena::DirectProbeTable::with_capacity(blocks.len());
        for (position, block) in blocks.iter().enumerate() {
            if positions.insert(block.id.0, position as u32).is_some() {
                return None;
            }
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
            Self::DirectSorted(blocks) => {
                let mut low = 0usize;
                let mut high = blocks.len();
                while low < high {
                    let mid = low + (high - low) / 2;
                    match blocks[mid].id.cmp(&identity) {
                        std::cmp::Ordering::Equal => return Some(mid as u32),
                        std::cmp::Ordering::Less => low = mid + 1,
                        std::cmp::Ordering::Greater => high = mid,
                    }
                }
                None
            }
            Self::SortedIndex(positions) => positions.get(identity.0),
        }
    }
}

struct SelectedConditionalBranch<'a> {
    predicate: machine_code::ResolvedConditionalBranchPredicate,
    terminator: &'a selected_instructions::SelectedInstruction,
    when_taken: &'a selected_instructions::SelectedSuccessor,
    when_fallthrough: &'a selected_instructions::SelectedSuccessor,
}

#[inline]
fn selected_conditional_branch(
    block: &selected_instructions::SelectedBlock,
) -> Option<SelectedConditionalBranch<'_>> {
    use machine_code::ResolvedConditionalBranchPredicate as Pred;
    use selected_instructions::{SelectedInstructionKind as Kind, SelectedTerminator as Term};
    match &block.terminator {
        Term::ConditionalBranch {
            instruction,
            when_nonzero,
            when_zero,
        } => Some(SelectedConditionalBranch {
            predicate: if instruction.kind == Kind::BranchIfNonZeroI64 {
                Pred::BranchIfNonZeroI64V1
            } else {
                Pred::NonZeroV1
            },
            terminator: instruction,
            when_taken: when_nonzero,
            when_fallthrough: when_zero,
        }),
        Term::ConditionalBranchZero {
            instruction,
            when_zero,
            when_nonzero,
        } => Some(SelectedConditionalBranch {
            predicate: if instruction.kind == Kind::BranchIfZeroI64 {
                Pred::BranchIfZeroI64V1
            } else {
                Pred::ZeroV1
            },
            terminator: instruction,
            when_taken: when_zero,
            when_fallthrough: when_nonzero,
        }),
        Term::ConditionalBranchU64LessThan {
            instruction,
            when_less,
            when_not_less,
        } => Some(SelectedConditionalBranch {
            predicate: Pred::U64LessThanV1,
            terminator: instruction,
            when_taken: when_less,
            when_fallthrough: when_not_less,
        }),
        Term::ConditionalBranchI64LessThan {
            instruction,
            when_less,
            when_not_less,
        } => Some(SelectedConditionalBranch {
            predicate: Pred::I64LessThanV1,
            terminator: instruction,
            when_taken: when_less,
            when_fallthrough: when_not_less,
        }),
        Term::ConditionalBranchU64GreaterOrEqual {
            instruction,
            when_not_less,
            when_less,
        } => Some(SelectedConditionalBranch {
            predicate: Pred::U64GreaterOrEqualV1,
            terminator: instruction,
            when_taken: when_not_less,
            when_fallthrough: when_less,
        }),
        Term::ConditionalBranchI64GreaterOrEqual {
            instruction,
            when_not_less,
            when_less,
        } => Some(SelectedConditionalBranch {
            predicate: Pred::I64GreaterOrEqualV1,
            terminator: instruction,
            when_taken: when_not_less,
            when_fallthrough: when_less,
        }),
        Term::ConditionalBranchU64LessOrEqual {
            instruction,
            when_less_or_equal,
            when_greater,
        } => Some(SelectedConditionalBranch {
            predicate: Pred::U64LessOrEqualV1,
            terminator: instruction,
            when_taken: when_less_or_equal,
            when_fallthrough: when_greater,
        }),
        Term::ConditionalBranchU64GreaterThan {
            instruction,
            when_greater,
            when_less_or_equal,
        } => Some(SelectedConditionalBranch {
            predicate: Pred::U64GreaterThanV1,
            terminator: instruction,
            when_taken: when_greater,
            when_fallthrough: when_less_or_equal,
        }),
        Term::Return { .. }
        | Term::Jump { .. }
        | Term::EliminateEmpty { .. }
        | Term::InvokeNoNormal { .. }
        | Term::OperationInvokeNoNormal { .. }
        | Term::OperationTrap { .. }
        | Term::Crash { .. }
        | Term::PrivilegeExit { .. }
        | Term::HostedExitProcess { .. }
        | Term::TailCall { .. } => None,
    }
}

#[inline]
fn selected_widening_candidate(
    instruction: &selected_instructions::SelectedInstruction,
    row: &SelectedFormEncodingRow,
) -> bool {
    use selected_instructions::SelectedInstructionKind as Kind;
    matches!(
        instruction.kind,
        Kind::ConditionalBranchNonZero
            | Kind::ConditionalBranchZero
            | Kind::BranchIfNonZeroI64
            | Kind::BranchIfZeroI64
            | Kind::ConditionalBranchU64LessThan
            | Kind::ConditionalBranchI64LessThan
            | Kind::ConditionalBranchU64GreaterOrEqual
            | Kind::ConditionalBranchI64GreaterOrEqual
            | Kind::ConditionalBranchU64LessOrEqual
            | Kind::ConditionalBranchU64GreaterThan
    ) && matches!(
        row.machine_disposition,
        SelectedFormMachineDisposition::RetainedV1
    ) && matches!(
        row.state,
        SelectedFormEncodingState::DeferredControl {
            reason: DeferredControlEncodingReason::RequiresResolvedBranchLayout,
            ..
        }
    )
}

#[inline]
fn selected_instruction_size(
    architecture: Architecture,
    instruction: &selected_instructions::SelectedInstruction,
    row: &SelectedFormEncodingRow,
    widened: bool,
) -> Result<u64, Error> {
    use selected_instructions::SelectedInstructionKind as Kind;
    match &row.machine_disposition {
        SelectedFormMachineDisposition::Aarch64ElidedCompareI64ZeroV1 { .. } => {
            if architecture == Architecture::Aarch64
                && matches!(instruction.kind, Kind::CompareI64Zero)
                && matches!(row.state, SelectedFormEncodingState::Encoded)
            {
                return Ok(0);
            }
            return unexpected(instruction.id);
        }
        SelectedFormMachineDisposition::Aarch64FusedBranchNonZeroToCbnzV1 { .. } => {
            if architecture == Architecture::Aarch64
                && let SelectedFormEncodingState::DeferredControl { alternatives, .. } = &row.state
            {
                return u64::try_from(alternatives.baseline.bytes.len())
                    .map_err(|_| Error::OffsetOverflow);
            }
            return unexpected(instruction.id);
        }
        SelectedFormMachineDisposition::Aarch64ElidedSameViewCopyI64V1 { .. } => {
            if architecture == Architecture::Aarch64
                && matches!(instruction.kind, Kind::CopyI64)
                && matches!(row.state, SelectedFormEncodingState::Encoded)
            {
                return Ok(0);
            }
            return unexpected(instruction.id);
        }
        SelectedFormMachineDisposition::RetainedV1 => {}
    }
    match &row.state {
        SelectedFormEncodingState::Encoded => Ok(u64::from(row.code.byte_count)),
        SelectedFormEncodingState::UnresolvedInternalMachineCall { .. } => {
            if !matches!(
                instruction.kind,
                selected_instructions::selected_call_pattern!(..)
            ) {
                return unexpected(instruction.id);
            }
            Ok(u64::from(row.code.byte_count))
        }
        SelectedFormEncodingState::UnresolvedNormalizedForeignCall { .. } => {
            if !matches!(instruction.kind, Kind::NormalizedForeignCall { .. }) {
                return unexpected(instruction.id);
            }
            Ok(u64::from(row.code.byte_count))
        }
        SelectedFormEncodingState::UnresolvedImageAddress { .. } => {
            if !matches!(instruction.kind, Kind::ImageAddress { .. }) {
                return unexpected(instruction.id);
            }
            Ok(u64::from(row.code.byte_count))
        }
        SelectedFormEncodingState::DeferredControl {
            reason: DeferredControlEncodingReason::RequiresResolvedBranchLayout,
            alternatives,
        } => {
            if row.instruction != instruction.id {
                return Err(Error::MissingInstruction(instruction.id));
            }
            let form = if widened {
                alternatives
                    .widened
                    .as_ref()
                    .ok_or(Error::UnexpectedEncodingState(instruction.id))?
            } else {
                &alternatives.baseline
            };
            u64::try_from(form.bytes.len()).map_err(|_| Error::OffsetOverflow)
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn layout_selected_streamed_into(
    architecture: Architecture,
    selected: &selected_instructions::SelectedFunction,
    machine_fn: post_allocation_machine::PostAllocationMachineFunction<'_>,
    enc_rows: &[SelectedFormEncodingRow],
    encoded: &SelectedFormEncodedRowStore,
    scratch: &mut OrdinaryOrderScratch,
    branch_effects: &mut BranchEffectsInternTable,
    branch_reads: &mut BranchReadsInternTable,
    recycled: Vec<ResolvedSelectedBlockLayout>,
) -> Result<(ResolvedSelectedFunctionLayout, bool), Error> {
    use selected_instructions::{
        SelectedInstructionKind as Kind, SelectedTerminator as Term, terminator_instruction,
    };
    let invalid = || Error::UnsupportedFunctionShape(selected.machine);
    let count = selected.blocks.len();
    if count == 0 || count >= NO_BLOCK as usize {
        return Err(invalid());
    }

    // Verify 1:1 block/instruction alignment between `selected`, `machine_fn`, and
    // `enc_rows`, recording each block's dense start offset into `enc_rows`.
    let machine_blocks_aligned = machine_fn.blocks.len() == count
        && selected
            .blocks
            .iter()
            .zip(machine_fn.blocks)
            .all(|(sel_block, mach_block)| {
                sel_block.id == mach_block.block
                    && sel_block.instructions.len() + 1 == mach_block.instructions.len()
            });
    if !machine_blocks_aligned {
        // Defer to exact general path for synthetic non-aligned fixtures.
        let layout_fn = encoding_admission::layout_requirements::prepare_function_control(selected);
        let mut pre_collected = Vec::with_capacity(enc_rows.len());
        let mut rows_iter = enc_rows.iter();
        for block in &layout_fn.blocks {
            for instruction in self::instructions(block) {
                let row = rows_iter
                    .next()
                    .filter(|row| row.instruction == instruction.id)
                    .ok_or(Error::MissingInstruction(instruction.id))?;
                pre_collected.push((instruction.id, row));
            }
        }
        if rows_iter.next().is_some() {
            return Err(Error::RootMismatch);
        }
        let function_pre_rows =
            InstructionRows::new(pre_collected).map_err(Error::DuplicateInstruction)?;
        let mut alt_collected = Vec::with_capacity(enc_rows.len());
        for block in &machine_fn.blocks {
            for instruction in &block.instructions {
                alt_collected.push((instruction.instruction, instruction.alternative.as_ref()));
            }
        }
        let machine_alt_rows =
            InstructionRows::new(alt_collected).map_err(Error::DuplicateInstruction)?;
        let has_deferred = enc_rows
            .iter()
            .any(|row| matches!(row.state, SelectedFormEncodingState::DeferredControl { .. }));
        let resolved = layout_into(
            &OrdinaryLayoutInputs {
                architecture,
                function: &layout_fn,
                pre_rows: &function_pre_rows,
                machine_rows: &machine_alt_rows,
                policy: SelectedFunctionLayoutPolicy::PerFunctionCanonicalShapeV1,
                encoded,
            },
            scratch,
            branch_effects,
            branch_reads,
        )?;
        return Ok((resolved, has_deferred));
    }

    scratch.block_row_starts.clear();
    scratch.block_row_starts.reserve(count);
    let mut row_cursor = 0usize;
    let mut prev_id: Option<selected_instructions::SelectedInstructionId> = None;
    let mut strictly_increasing = true;
    for (block_idx, sel_block) in selected.blocks.iter().enumerate() {
        let mach_block = machine_fn.blocks.at(block_idx);
        scratch.block_row_starts.push(row_cursor as u32);
        let term = terminator_instruction(&sel_block.terminator);
        for (inst_idx, sel_inst) in sel_block
            .instructions
            .iter()
            .chain(std::iter::once(term))
            .enumerate()
        {
            let inst_id = sel_inst.id;
            let Some(pre) = enc_rows.get(row_cursor) else {
                return Err(Error::MissingInstruction(inst_id));
            };
            if pre.instruction != inst_id {
                return Err(Error::MissingInstruction(inst_id));
            }
            if mach_block.instructions.at(inst_idx).instruction != inst_id {
                return Err(Error::MissingInstruction(inst_id));
            }
            if let Some(prev) = prev_id
                && inst_id <= prev
            {
                strictly_increasing = false;
            }
            prev_id = Some(inst_id);
            row_cursor += 1;
        }
    }
    if row_cursor != enc_rows.len() {
        return Err(Error::RootMismatch);
    }
    if !strictly_increasing {
        scratch.seen_ids.clear();
        scratch.seen_ids.reserve(row_cursor);
        for row in enc_rows {
            scratch.seen_ids.push(row.instruction);
        }
        scratch.seen_ids.sort_unstable();
        if let Some(pair) = scratch.seen_ids.windows(2).find(|pair| pair[0] == pair[1]) {
            return Err(Error::DuplicateInstruction(pair[0]));
        }
    }

    let mut has_deferred_control = false;

    let mut out_blocks = recycled;
    out_blocks.truncate(count);
    out_blocks.reserve(count - out_blocks.len());
    let prepare_block = |blocks: &mut Vec<ResolvedSelectedBlockLayout>,
                         position,
                         block,
                         offset,
                         byte_count,
                         slots| {
        if blocks.len() == position {
            blocks.push(ResolvedSelectedBlockLayout {
                block,
                offset,
                byte_count,
                instructions: Vec::new(),
            });
        }
        let output = &mut blocks[position];
        output.block = block;
        output.offset = offset;
        output.byte_count = byte_count;
        output.instructions.clear();
        output.instructions.reserve(slots);
    };
    // Single-block fast path: no block ordering, trampoline table, or branch
    // widening fixpoint is needed.
    if count == 1 {
        let sel_block = &selected.blocks[0];
        if sel_block.id != selected.entry_block || selected_conditional_branch(sel_block).is_some()
        {
            return Err(invalid());
        }
        let mach_block = machine_fn.blocks.at(0);
        let body_len = sel_block.instructions.len();
        let term = terminator_instruction(&sel_block.terminator);
        let mut instruction_offset = 0u64;
        prepare_block(&mut out_blocks, 0, sel_block.id, 0, 0, body_len + 1);
        let instructions = &mut out_blocks[0].instructions;
        for (inst_idx, sel_inst) in sel_block
            .instructions
            .iter()
            .chain(std::iter::once(term))
            .enumerate()
        {
            let pre = &enc_rows[inst_idx];
            let machine = mach_block.instructions.at(inst_idx).alternative.as_ref();
            if machine.key != pre.alternative {
                return Err(Error::AlternativeMismatch(sel_inst.id));
            }
            if matches!(pre.state, SelectedFormEncodingState::DeferredControl { .. }) {
                has_deferred_control = true;
            }
            let (
                bytes,
                branch,
                internal_machine_fixup,
                normalized_foreign_call_fixup,
                image_address_fixup,
            ) = resolve_selected_row(
                &selected.payloads,
                architecture,
                sel_block,
                sel_inst,
                instruction_offset,
                machine,
                pre,
                encoded,
                None,
                false,
                |target_block| (target_block == sel_block.id).then_some((target_block, 0u64)),
                |target_block| (target_block == sel_block.id).then_some(0u64),
                branch_effects,
                branch_reads,
            )?;
            let byte_count = u64::try_from(bytes.len()).map_err(|_| Error::OffsetOverflow)?;
            instructions.push(ResolvedSelectedFormRow {
                instruction: sel_inst.id,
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
        out_blocks[0].byte_count = instruction_offset;
        return Ok((
            ResolvedSelectedFunctionLayout {
                machine: selected.machine,
                byte_count: instruction_offset,
                blocks: out_blocks,
            },
            has_deferred_control,
        ));
    }

    // Multi-block path: derive canonical block order directly over `selected.blocks`.
    let lookup = SelectedBlockPositionLookup::build(&selected.blocks).ok_or_else(invalid)?;
    let entry = lookup.get(selected.entry_block).ok_or_else(invalid)?;
    let count_u32 = count as u32;
    scratch.blocks.clear();
    scratch.blocks.resize(count, OrderBlockState::EMPTY);
    let blocks = &mut scratch.blocks;
    let mut has_jumps = false;
    for (source, block) in selected.blocks.iter().enumerate() {
        let source_u32 = source as u32;
        if matches!(block.terminator, Term::Jump { .. }) {
            has_jumps = true;
        }
        if let Some(descriptor) = selected_conditional_branch(block) {
            let destination = lookup
                .get(descriptor.when_fallthrough.block)
                .ok_or_else(invalid)?;
            let dest_idx = destination as usize;
            if destination == source_u32 || blocks[dest_idx].preceding != NO_BLOCK {
                return Err(invalid());
            }
            blocks[dest_idx].preceding = source_u32;
            blocks[source].following = destination;
        }
    }
    if blocks[entry as usize].preceding != NO_BLOCK {
        return Err(invalid());
    }
    if has_jumps {
        for (source, block) in selected.blocks.iter().enumerate() {
            let mut count_edge = |successor: &selected_instructions::SelectedSuccessor| -> u32 {
                if let Some(destination) = lookup.get(successor.block) {
                    let dest_idx = destination as usize;
                    blocks[dest_idx].in_degree = blocks[dest_idx].in_degree.saturating_add(1);
                    destination
                } else {
                    NO_BLOCK
                }
            };
            match &block.terminator {
                Term::Return { .. }
                | Term::EliminateEmpty { .. }
                | Term::InvokeNoNormal { .. }
                | Term::OperationInvokeNoNormal { .. }
                | Term::OperationTrap { .. }
                | Term::Crash { .. }
                | Term::PrivilegeExit { .. }
                | Term::HostedExitProcess { .. }
                | Term::TailCall { .. } => {}
                Term::Jump { successor, .. } => {
                    blocks[source].jump_target = count_edge(successor);
                }
                Term::ConditionalBranch {
                    when_nonzero,
                    when_zero,
                    ..
                } => {
                    count_edge(when_nonzero);
                    count_edge(when_zero);
                }
                Term::ConditionalBranchZero {
                    when_zero,
                    when_nonzero,
                    ..
                } => {
                    count_edge(when_zero);
                    count_edge(when_nonzero);
                }
                Term::ConditionalBranchU64LessThan {
                    when_less,
                    when_not_less,
                    ..
                }
                | Term::ConditionalBranchI64LessThan {
                    when_less,
                    when_not_less,
                    ..
                }
                | Term::ConditionalBranchU64GreaterOrEqual {
                    when_not_less,
                    when_less,
                    ..
                }
                | Term::ConditionalBranchI64GreaterOrEqual {
                    when_not_less,
                    when_less,
                    ..
                } => {
                    count_edge(when_less);
                    count_edge(when_not_less);
                }
                Term::ConditionalBranchU64LessOrEqual {
                    when_less_or_equal,
                    when_greater,
                    ..
                }
                | Term::ConditionalBranchU64GreaterThan {
                    when_greater,
                    when_less_or_equal,
                    ..
                } => {
                    count_edge(when_less_or_equal);
                    count_edge(when_greater);
                }
            }
        }
        for (index, state) in blocks.iter_mut().enumerate() {
            let index_u32 = index as u32;
            state.chain_head = index_u32;
            state.chain_tail = index_u32;
        }
        for root in 0..count_u32 {
            if blocks[root as usize].preceding == NO_BLOCK {
                let mut current = root;
                blocks[current as usize].visited = true;
                while blocks[current as usize].following != NO_BLOCK {
                    let next = blocks[current as usize].following;
                    if std::mem::replace(&mut blocks[next as usize].visited, true) {
                        return Err(invalid());
                    }
                    current = next;
                }
                blocks[current as usize].chain_head = root;
                blocks[root as usize].chain_tail = current;
            }
        }
        let link_jump = |source: u32, destination: u32, blocks: &mut [OrderBlockState]| {
            let src_idx = source as usize;
            let destination_index = destination as usize;
            if blocks[src_idx].following != NO_BLOCK
                || destination == entry
                || destination == source
                || blocks[destination_index].preceding != NO_BLOCK
                || blocks[src_idx].chain_head == destination
            {
                return;
            }
            let head = blocks[src_idx].chain_head;
            let tail = blocks[destination_index].chain_tail;
            blocks[src_idx].following = destination;
            blocks[destination_index].preceding = source;
            blocks[head as usize].chain_tail = tail;
            blocks[tail as usize].chain_head = head;
        };
        for source in 0..count {
            let destination = blocks[source].jump_target;
            if destination != NO_BLOCK && blocks[destination as usize].in_degree == 1 {
                link_jump(source as u32, destination, blocks);
            }
        }
        for source in 0..count {
            let destination = blocks[source].jump_target;
            if destination != NO_BLOCK && blocks[source].preceding == NO_BLOCK {
                link_jump(source as u32, destination, blocks);
            }
        }
        for source in 0..count {
            let destination = blocks[source].jump_target;
            if destination != NO_BLOCK {
                link_jump(source as u32, destination, blocks);
            }
        }
        for state in blocks.iter_mut() {
            state.visited = false;
        }
    }

    scratch.order_indices.clear();
    scratch.order_indices.reserve(count);
    scratch.ord_pos_of_orig.clear();
    scratch.ord_pos_of_orig.resize(count, NO_BLOCK);
    for root in std::iter::once(entry).chain(0..count_u32) {
        if root != entry && scratch.blocks[root as usize].preceding != NO_BLOCK {
            continue;
        }
        if root == entry && scratch.blocks[entry as usize].visited {
            continue;
        }
        let mut current = root;
        while current != NO_BLOCK {
            let block_index = current as usize;
            if std::mem::replace(&mut scratch.blocks[block_index].visited, true) {
                return Err(invalid());
            }
            let ord_pos = scratch.order_indices.len() as u32;
            scratch.ord_pos_of_orig[block_index] = ord_pos;
            scratch.order_indices.push(current);
            current = scratch.blocks[block_index].following;
        }
    }
    if scratch.order_indices.len() != count {
        return Err(invalid());
    }

    // Resolve baseline trampolines and fallthrough-elided jumps in O(B) using
    // dense ordered block positions.
    scratch.zero_body.clear();
    scratch.zero_body.resize(count, false);
    scratch.deferred_jump.clear();
    scratch.deferred_jump.resize(count, None);
    scratch.trampoline_states.clear();
    scratch.trampoline_states.reserve(count);
    for ord_pos in 0..count {
        let orig_idx = scratch.order_indices[ord_pos] as usize;
        scratch.trampoline_states.push(TrampolineState::End(
            ord_pos as u32,
            selected.blocks[orig_idx].id,
        ));
    }

    let mut has_forward = false;
    for ord_pos in 0..count {
        let orig_idx = scratch.order_indices[ord_pos] as usize;
        let sel_block = &selected.blocks[orig_idx];
        let row_start = scratch.block_row_starts[orig_idx] as usize;
        let mut body_is_zero = true;
        for (i, inst) in sel_block.instructions.iter().enumerate() {
            let pre = &enc_rows[row_start + i];
            if !matches!(pre.state, SelectedFormEncodingState::Encoded)
                || selected_instruction_size(architecture, inst, pre, false)? != 0
            {
                body_is_zero = false;
                break;
            }
        }
        scratch.zero_body[ord_pos] = body_is_zero;
        if let Term::Jump {
            instruction: jump,
            successor,
        } = &sel_block.terminator
        {
            let pre = &enc_rows[row_start + sel_block.instructions.len()];
            if matches!(
                pre.machine_disposition,
                SelectedFormMachineDisposition::RetainedV1
            ) && matches!(
                pre.state,
                SelectedFormEncodingState::DeferredControl {
                    reason: DeferredControlEncodingReason::RequiresResolvedBranchLayout,
                    ..
                }
            ) {
                let next_ord = lookup
                    .get(successor.block)
                    .map(|orig| scratch.ord_pos_of_orig[orig as usize])
                    .unwrap_or(NO_BLOCK);
                scratch.deferred_jump[ord_pos] = Some((jump.id, successor.block, next_ord));
                if body_is_zero
                    && successor.block != sel_block.id
                    && next_ord != NO_BLOCK
                    && next_ord as usize != ord_pos
                {
                    scratch.trampoline_states[ord_pos] = TrampolineState::Forward(next_ord);
                    has_forward = true;
                }
            }
        }
    }
    if has_forward {
        scratch.trampoline_path.clear();
        for start_ord in 0..count {
            if !matches!(
                scratch.trampoline_states[start_ord],
                TrampolineState::Forward(_)
            ) {
                continue;
            }
            let mut cur_ord = start_ord;
            let exit = loop {
                match scratch.trampoline_states[cur_ord] {
                    TrampolineState::Forward(next) => {
                        scratch.trampoline_path.push(cur_ord as u32);
                        scratch.trampoline_states[cur_ord] = TrampolineState::Visiting;
                        cur_ord = next as usize;
                    }
                    TrampolineState::Visiting => break TrampolineState::Cycle,
                    known @ TrampolineState::Cycle | known @ TrampolineState::End(..) => {
                        break known;
                    }
                }
            };
            for visited in scratch.trampoline_path.drain(..) {
                scratch.trampoline_states[visited as usize] = exit;
            }
        }
    }

    scratch.elided_jump_target.clear();
    scratch.elided_jump_target.resize(count, None);
    let mut at_end_limit = count;
    for ord_pos in (0..count).rev() {
        let mut elided_target = None;
        if let Some((_, successor, succ_ord_u32)) = scratch.deferred_jump[ord_pos]
            && succ_ord_u32 != NO_BLOCK
        {
            let succ_ord = succ_ord_u32 as usize;
            if let TrampolineState::End(resolved_ord_u32, resolved_target) =
                scratch.trampoline_states[succ_ord]
                && (resolved_ord_u32 as usize) > ord_pos
                && (resolved_ord_u32 as usize) < at_end_limit
            {
                elided_target = Some(resolved_target);
            } else if succ_ord > ord_pos && succ_ord < at_end_limit {
                elided_target = Some(successor);
            }
        }
        if let Some(target) = elided_target {
            scratch.elided_jump_target[ord_pos] = Some(target);
            if !scratch.zero_body[ord_pos] {
                at_end_limit = ord_pos + 1;
            }
        } else {
            at_end_limit = ord_pos + 1;
        }
    }

    // Monotone block-offset and AArch64 branch-widening fixpoint over dense
    // ordered block indices (no `BlockTable` or `InstructionTable` sorts).
    scratch.widened_block.clear();
    scratch.widened_block.resize(count, false);
    let total_size = loop {
        scratch.block_offsets.clear();
        scratch.block_offsets.reserve(count);
        scratch.block_sizes.clear();
        scratch.block_sizes.reserve(count);
        if architecture == Architecture::Aarch64 {
            scratch.term_offsets.clear();
            scratch.term_offsets.reserve(count);
        }
        let mut offset = 0u64;
        for ord_pos in 0..count {
            let orig_idx = scratch.order_indices[ord_pos] as usize;
            let sel_block = &selected.blocks[orig_idx];
            let row_start = scratch.block_row_starts[orig_idx] as usize;
            scratch.block_offsets.push(offset);
            let start = offset;
            let body_len = sel_block.instructions.len();
            for (i, inst) in sel_block.instructions.iter().enumerate() {
                let size =
                    selected_instruction_size(architecture, inst, &enc_rows[row_start + i], false)?;
                offset = offset.checked_add(size).ok_or(Error::OffsetOverflow)?;
            }
            if architecture == Architecture::Aarch64 {
                scratch.term_offsets.push(offset);
            }
            let term_inst = terminator_instruction(&sel_block.terminator);
            let term_size = if scratch.elided_jump_target[ord_pos].is_some() {
                0
            } else {
                selected_instruction_size(
                    architecture,
                    term_inst,
                    &enc_rows[row_start + body_len],
                    scratch.widened_block[ord_pos],
                )?
            };
            offset = offset.checked_add(term_size).ok_or(Error::OffsetOverflow)?;
            scratch.block_sizes.push(offset - start);
        }
        if architecture != Architecture::Aarch64 {
            break offset;
        }
        let mut grew = false;
        for ord_pos in 0..count {
            if scratch.widened_block[ord_pos] {
                continue;
            }
            let orig_idx = scratch.order_indices[ord_pos] as usize;
            let sel_block = &selected.blocks[orig_idx];
            let Some(descriptor) = selected_conditional_branch(sel_block) else {
                continue;
            };
            let row_start = scratch.block_row_starts[orig_idx] as usize;
            let row = &enc_rows[row_start + sel_block.instructions.len()];
            if !selected_widening_candidate(descriptor.terminator, row) {
                continue;
            }
            let missing = || Error::MissingInstruction(descriptor.terminator.id);
            let taken_orig = lookup
                .get(descriptor.when_taken.block)
                .ok_or_else(missing)?;
            let taken_ord_raw = scratch.ord_pos_of_orig[taken_orig as usize] as usize;
            let taken_ord = match scratch.trampoline_states[taken_ord_raw] {
                TrampolineState::End(resolved_ord, _) => resolved_ord as usize,
                TrampolineState::Cycle
                | TrampolineState::Forward(_)
                | TrampolineState::Visiting => taken_ord_raw,
            };
            let taken_offset = scratch.block_offsets[taken_ord];
            let instruction_offset = scratch.term_offsets[ord_pos];
            let displacement = byte_displacement(taken_offset, instruction_offset)?;
            if !isa_aarch64::AARCH64_CONDITIONAL_BRANCH_BYTE_REACH.contains(&displacement) {
                scratch.widened_block[ord_pos] = true;
                grew = true;
            }
        }
        if !grew {
            break offset;
        }
    };

    // Emit finalized blocks and resolved rows in ONE linear sweep.
    let resolve_trampoline_offset =
        |target_block: selected_instructions::SelectedBlockId| -> Option<(selected_instructions::SelectedBlockId, u64)> {
            let orig = lookup.get(target_block)?;
            let ord = scratch.ord_pos_of_orig[orig as usize] as usize;
            let (final_ord, final_id) = match scratch.trampoline_states[ord] {
                TrampolineState::End(resolved_ord, resolved_id) => {
                    (resolved_ord as usize, resolved_id)
                }
                TrampolineState::Cycle
                | TrampolineState::Forward(_)
                | TrampolineState::Visiting => (ord, target_block),
            };
            Some((final_id, scratch.block_offsets[final_ord]))
        };
    let direct_block_offset =
        |target_block: selected_instructions::SelectedBlockId| -> Option<u64> {
            let orig = lookup.get(target_block)?;
            let ord = scratch.ord_pos_of_orig[orig as usize] as usize;
            Some(scratch.block_offsets[ord])
        };

    for ord_pos in 0..count {
        let orig_idx = scratch.order_indices[ord_pos] as usize;
        let sel_block = &selected.blocks[orig_idx];
        let mach_block = machine_fn.blocks.at(orig_idx);
        let row_start = scratch.block_row_starts[orig_idx] as usize;
        let block_offset = scratch.block_offsets[ord_pos];
        let block_byte_count = scratch.block_sizes[ord_pos];
        let body_len = sel_block.instructions.len();
        let term = terminator_instruction(&sel_block.terminator);
        let mut instruction_offset = block_offset;
        prepare_block(
            &mut out_blocks,
            ord_pos,
            sel_block.id,
            block_offset,
            block_byte_count,
            body_len + 1,
        );
        let instructions = &mut out_blocks[ord_pos].instructions;
        for (inst_idx, sel_inst) in sel_block
            .instructions
            .iter()
            .chain(std::iter::once(term))
            .enumerate()
        {
            let is_term = inst_idx == body_len;
            let pre = &enc_rows[row_start + inst_idx];
            let machine = mach_block.instructions.at(inst_idx).alternative.as_ref();
            if machine.key != pre.alternative {
                return Err(Error::AlternativeMismatch(sel_inst.id));
            }
            if matches!(pre.state, SelectedFormEncodingState::DeferredControl { .. }) {
                has_deferred_control = true;
            }
            let elided_target = if is_term {
                scratch.elided_jump_target[ord_pos]
            } else {
                None
            };
            let widened = is_term && scratch.widened_block[ord_pos];
            let (
                bytes,
                branch,
                internal_machine_fixup,
                normalized_foreign_call_fixup,
                image_address_fixup,
            ) = resolve_selected_row(
                &selected.payloads,
                architecture,
                sel_block,
                sel_inst,
                instruction_offset,
                machine,
                pre,
                encoded,
                elided_target,
                widened,
                resolve_trampoline_offset,
                direct_block_offset,
                branch_effects,
                branch_reads,
            )?;
            let byte_count = u64::try_from(bytes.len()).map_err(|_| Error::OffsetOverflow)?;
            instructions.push(ResolvedSelectedFormRow {
                instruction: sel_inst.id,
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
        if instruction_offset
            != block_offset
                .checked_add(block_byte_count)
                .ok_or(Error::OffsetOverflow)?
        {
            return Err(Error::OffsetOverflow);
        }
    }

    // Touch `Kind` import so zero-warning lints stay clean across configs.
    let _ = Kind::Jump;
    Ok((
        ResolvedSelectedFunctionLayout {
            machine: selected.machine,
            byte_count: total_size,
            blocks: out_blocks,
        },
        has_deferred_control,
    ))
}

#[allow(clippy::too_many_arguments, clippy::type_complexity)]
fn resolve_selected_row(
    payloads: &selected_instructions::SelectedPayloads,
    architecture: Architecture,
    block: &selected_instructions::SelectedBlock,
    instruction: &selected_instructions::SelectedInstruction,
    instruction_offset: u64,
    machine: &selected_instructions::MachineAlternative,
    pre: &SelectedFormEncodingRow,
    encoded: &SelectedFormEncodedRowStore,
    elided_jump_target: Option<selected_instructions::SelectedBlockId>,
    widened: bool,
    resolve_trampoline_offset: impl Fn(
        selected_instructions::SelectedBlockId,
    ) -> Option<(selected_instructions::SelectedBlockId, u64)>,
    direct_block_offset: impl Fn(selected_instructions::SelectedBlockId) -> Option<u64>,
    branch_effects: &mut BranchEffectsInternTable,
    branch_reads: &mut BranchReadsInternTable,
) -> Result<
    (
        machine_code::InstructionBytes,
        Option<std::sync::Arc<ResolvedBranchEvidence>>,
        Option<std::sync::Arc<SelectedFormInternalMachineFixup>>,
        Option<std::sync::Arc<SelectedFormNormalizedForeignCallFixup>>,
        Option<std::sync::Arc<SelectedFormImageAddressFixup>>,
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
        ) => {
            let callee = if matches!(
                instruction.kind,
                selected_instructions::selected_call_pattern!(..)
            ) {
                instruction.kind.machine_callee()
            } else {
                None
            };
            Ok((
                machine_code::InstructionBytes::from_slice(bytes),
                None,
                Some(std::sync::Arc::new(validate_internal_fixup_fields(
                    architecture,
                    instruction.id,
                    callee,
                    instruction_offset,
                    bytes,
                    **fixup,
                )?)),
                None,
                None,
            ))
        }
        (
            SelectedFormMachineDisposition::RetainedV1,
            SelectedFormEncodingState::UnresolvedNormalizedForeignCall { fixup },
        ) => {
            let selected_instructions::SelectedInstructionKind::NormalizedForeignCall {
                boundary,
                ordinal,
            } = instruction.kind
            else {
                return unexpected(instruction.id);
            };
            validate_foreign_fixup_fields(
                architecture,
                instruction.id,
                boundary,
                ordinal,
                instruction_offset,
                bytes,
                fixup,
            )?;
            Ok((
                machine_code::InstructionBytes::from_slice(bytes),
                None,
                None,
                Some(std::sync::Arc::clone(fixup)),
                None,
            ))
        }
        (
            SelectedFormMachineDisposition::RetainedV1,
            SelectedFormEncodingState::UnresolvedImageAddress { fixup },
        ) => {
            let selected_instructions::SelectedInstructionKind::ImageAddress { reference } =
                instruction.kind
            else {
                return unexpected(instruction.id);
            };
            Ok((
                machine_code::InstructionBytes::from_slice(bytes),
                None,
                None,
                None,
                Some(std::sync::Arc::new(validate_image_address_fixup_fields(
                    instruction.id,
                    payloads.image(reference).ok_or(Error::ArtifactMismatch)?,
                    bytes,
                    **fixup,
                )?)),
            ))
        }
        (
            SelectedFormMachineDisposition::RetainedV1,
            SelectedFormEncodingState::DeferredControl {
                reason: DeferredControlEncodingReason::RequiresResolvedBranchLayout,
                alternatives,
            },
        ) => resolve_selected_branch(
            architecture,
            block,
            instruction,
            instruction_offset,
            machine,
            alternatives,
            elided_jump_target,
            widened,
            resolve_trampoline_offset,
            direct_block_offset,
            branch_effects,
            branch_reads,
        )
        .map(|(bytes, branch)| (bytes, branch, None, None, None)),
        (
            SelectedFormMachineDisposition::Aarch64ElidedCompareI64ZeroV1 { .. }
            | SelectedFormMachineDisposition::Aarch64FusedBranchNonZeroToCbnzV1 { .. }
            | SelectedFormMachineDisposition::Aarch64ElidedSameViewCopyI64V1 { .. },
            _,
        ) => unexpected(instruction.id),
    }
}

#[allow(clippy::too_many_arguments)]
fn resolve_selected_branch(
    architecture: Architecture,
    block: &selected_instructions::SelectedBlock,
    instruction: &selected_instructions::SelectedInstruction,
    instruction_offset: u64,
    machine: &selected_instructions::MachineAlternative,
    alternatives: &machine_code::EncodedControlAlternatives,
    elided_jump_target: Option<selected_instructions::SelectedBlockId>,
    widened: bool,
    resolve_trampoline_offset: impl Fn(
        selected_instructions::SelectedBlockId,
    ) -> Option<(selected_instructions::SelectedBlockId, u64)>,
    direct_block_offset: impl Fn(selected_instructions::SelectedBlockId) -> Option<u64>,
    branch_effects: &mut BranchEffectsInternTable,
    branch_reads: &mut BranchReadsInternTable,
) -> Result<
    (
        machine_code::InstructionBytes,
        Option<std::sync::Arc<ResolvedBranchEvidence>>,
    ),
    Error,
> {
    if let selected_instructions::SelectedTerminator::Jump {
        instruction: jump,
        successor,
    } = &block.terminator
    {
        if jump.id != instruction.id {
            return unexpected(instruction.id);
        }
        let (target_block, target_offset) = if let Some(elided_target) = elided_jump_target {
            let offset = direct_block_offset(elided_target)
                .ok_or(Error::BranchFallthroughMismatch(instruction.id))?;
            (elided_target, offset)
        } else {
            resolve_trampoline_offset(successor.block)
                .ok_or(Error::BranchFallthroughMismatch(instruction.id))?
        };
        let encoded = &alternatives.baseline;
        if encoded.alternative != machine.key {
            return Err(Error::AlternativeMismatch(instruction.id));
        }
        if encoded.footprint.encoded != machine.encoded {
            return unexpected(instruction.id);
        }
        let effects = intern_effects(branch_effects, &encoded.footprint.encoded);
        if elided_jump_target.is_some() {
            if target_offset != instruction_offset {
                return Err(Error::BranchFallthroughMismatch(instruction.id));
            }
            return Ok((
                machine_code::InstructionBytes::empty(),
                Some(std::sync::Arc::new(ResolvedBranchEvidence::Jump(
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
        let instruction_disp = byte_displacement(target_offset, instruction_offset)?;
        let displacement = match architecture {
            Architecture::X86_64 => byte_displacement(
                target_offset,
                instruction_offset
                    .checked_add(encoded.bytes.len() as u64)
                    .ok_or(Error::OffsetOverflow)?,
            )?,
            Architecture::Aarch64 => instruction_disp,
            Architecture::Riscv64
            | Architecture::Alpha
            | Architecture::Wasm32
            | Architecture::Wasm64 => {
                return Err(Error::UnexpectedEncodingState(instruction.id));
            }
        };
        let bytes = encoded
            .patch(instruction_disp)
            .map_err(|_| Error::UnexpectedEncodingState(instruction.id))?;
        if !declared_size_matches(machine.size, bytes.len() as u64) {
            return unexpected(instruction.id);
        }
        return Ok((
            machine_code::InstructionBytes::from_vec(bytes),
            Some(std::sync::Arc::new(ResolvedBranchEvidence::Jump(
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
    let Some(descriptor) = selected_conditional_branch(block) else {
        return unexpected(instruction.id);
    };
    let SelectedConditionalBranch {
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
    let (taken_block, taken_offset) = resolve_trampoline_offset(when_taken.block)
        .ok_or(Error::BranchFallthroughMismatch(instruction.id))?;
    let fallthrough_offset = direct_block_offset(when_fallthrough.block)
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
    let instruction_disp = byte_displacement(taken_offset, instruction_offset)?;
    let displacement = match architecture {
        Architecture::X86_64 => byte_displacement(taken_offset, branch_end)?,
        Architecture::Aarch64 => instruction_disp,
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
        .patch(instruction_disp)
        .map_err(|_| Error::UnexpectedEncodingState(instruction.id))?;
    if encoded.footprint.encoded != machine.encoded {
        return Err(Error::BranchEffectsMismatch(instruction.id));
    }
    let register_reads = intern_reads(branch_reads, &encoded.footprint.register_reads);
    let effects = intern_effects(branch_effects, &encoded.footprint.encoded);
    if u64::try_from(bytes.len()).ok() != Some(byte_count)
        || !declared_size_matches(machine.size, byte_count)
    {
        return Err(Error::BranchSizeMismatch(instruction.id));
    }
    Ok((
        machine_code::InstructionBytes::from_vec(bytes),
        Some(std::sync::Arc::new(ResolvedBranchEvidence::Conditional(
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
