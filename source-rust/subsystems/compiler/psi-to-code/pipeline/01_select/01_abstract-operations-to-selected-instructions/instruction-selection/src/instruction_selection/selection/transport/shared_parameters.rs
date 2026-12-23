// Dissolves unwritten owned copies, promotes function-invariant Address block
// parameters to registers, and merges single-root structural block-parameter
// equivalence classes into shared stack slots.

use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::construction::scalar_graph::structural::OwnedCopy;
use crate::instruction_selection::selection::edge_transfers::EdgeWork;
use register_model::{PreparedRegisterConstraintCatalog, RegisterOperandAccess};
use selected_instructions::{
    FrameStorageSlotId, LocalStorageSlotId, SelectedAddressBase, SelectedBlockOrigin,
    SelectedCaseDispatchSource, SelectedCasePayloadTransport, SelectedConstraintKeys,
    SelectedFunction, SelectedInstructionId, SelectedInstructionKind,
    SelectedInstructionProvenance, SelectedMemoryAccess, SelectedMemoryAccessOrigin,
    SelectedMemoryAccessRole, SelectedStructuralTransport, SelectedValueTransport, VirtualRegister,
    VirtualRegisterId, VirtualRegisterOrigin, terminator_instruction, terminator_instruction_mut,
    terminator_successors_mut,
};
use semantic_vocabulary::{
    BlockId, IntegerType, IntegerValue, OperationId, PlaceId, ScalarType, StructuralTypeId,
};
use terminal_psi::{StructuralAccess, StructuralParameterDeclaration};

fn collect_edges_with_work(edge_work: &[EdgeWork]) -> Vec<semantic_vocabulary::EdgeId> {
    let mut edges: Vec<semantic_vocabulary::EdgeId> = edge_work
        .iter()
        .filter(|w| !w.preparation.is_empty() || !w.cleanup.is_empty())
        .map(|w| w.edge)
        .collect();
    if !edges.is_sorted() {
        edges.sort_unstable();
    }
    edges.dedup();
    edges
}

fn successor_edge_has_work(
    psi_edge: Option<semantic_vocabulary::EdgeId>,
    edges_with_work: &[semantic_vocabulary::EdgeId],
) -> bool {
    psi_edge.is_none_or(|edge| {
        !edges_with_work.is_empty() && edges_with_work.binary_search(&edge).is_ok()
    })
}

// Runs our two-tier fixed-point pass over unwritten `StructuralBlockParameter`
// slots: first promoting function-invariant `Address` parameters to unpinned
// entry registers and merging invariant `WholeValue` classes into one canonical
// slot (preserving Stage 09 `established_views::block_location` custody), then
// sharing non-invariant equivalence classes with a dominating anchor slot, and
// finally clearing self-copy/self-store edges to `Unused`.
pub(crate) fn share(
    function_index: usize,
    function: &mut SelectedFunction,
    edge_work: &[EdgeWork],
    owned_copies: &[OwnedCopy],
    constraints: &SelectedConstraintKeys,
    catalog: &PreparedRegisterConstraintCatalog,
) -> Result<Dissolved, SelectedInstructionError> {
    let mut has_structural_block_param_slot = false;
    let mut has_8byte_block_param_slot = false;
    for slot in &function.local_storage_slots {
        if matches!(slot.id, LocalStorageSlotId::StructuralBlockParameter { .. }) {
            has_structural_block_param_slot = true;
            if slot.byte_size == 8 {
                has_8byte_block_param_slot = true;
            }
        }
    }
    const NONE_INDEX: u32 = u32::MAX;
    if !has_structural_block_param_slot
        || function.blocks.len() >= NONE_INDEX as usize
        || function.local_storage_slots.len() >= NONE_INDEX as usize
    {
        return Ok(Dissolved::default());
    }

    let entry_idx = function
        .blocks
        .iter()
        .position(|b| b.id == function.entry_block)
        .unwrap_or(0);
    // Dissolution renames slots but leaves the register operands in place
    // until drop_copies, so both checks can use the same counts.
    let mut reg_stats = RegisterUsageStats::new(function, entry_idx);
    for row in pending_edge_instructions(edge_work) {
        for operand in &row.operands {
            reg_stats.record_op(operand, false);
        }
    }
    let mut dissolved = dissolve(function, owned_copies, &reg_stats, edge_work);
    let edges_with_work = collect_edges_with_work(edge_work);
    let analysis = analyze_slots(
        function,
        &edges_with_work,
        &dissolved.operations,
        entry_idx,
        has_8byte_block_param_slot,
        &reg_stats,
    );
    if analysis.slots.is_empty() {
        return Ok(dissolved);
    }

    let roots = solve_roots(&analysis);
    let mut dominators: Option<Dominators> = None;

    // 1. Promote function-invariant `Address` block parameters directly to registers.
    let mut promote_pairs: Vec<(InvariantSource, u32)> = Vec::new();
    let mut promoted_slots = vec![false; analysis.slots.len()];
    for (slot_idx, slot) in analysis.slots.iter().enumerate() {
        if !slot.address_promotable {
            continue;
        }
        let Lattice::Single(Root::Invariant(inv)) = roots[slot_idx] else {
            continue;
        };
        promote_pairs.push((inv, slot_idx as u32));
        promoted_slots[slot_idx] = true;
    }

    if !promote_pairs.is_empty() {
        if promote_pairs.len() > 1 && !promote_pairs.is_sorted() {
            promote_pairs.sort_unstable();
        }
        apply_address_promotions(
            function_index,
            function,
            &analysis,
            &promote_pairs,
            constraints,
            catalog,
            &mut dissolved.promoted_instructions,
        )?;
    }

    // 2. Merge remaining single-root equivalence classes (`WholeValue` invariant
    //    classes and dominated `AnchorSlot` classes for both `WholeValue` and `Address`).
    let mut shared: Vec<(LocalStorageSlotId, LocalStorageSlotId)> = Vec::new();
    let mut invariant_canon = InvariantCanonicalTable::default();

    for (slot_idx, slot) in analysis.slots.iter().enumerate() {
        if promoted_slots[slot_idx] {
            continue;
        }
        match roots[slot_idx] {
            Lattice::Single(Root::Invariant(inv)) => {
                // Only merge `WholeValue` (and any non-promoted `Address`) slots that share
                // the same invariant source, layout, structural type, and access.
                let key = (
                    inv,
                    slot.byte_size,
                    slot.alignment,
                    slot.structural_type,
                    slot.access,
                );
                let canon_idx = invariant_canon.get_or_insert(key, slot_idx);
                if canon_idx != slot_idx
                    && analysis.slots[canon_idx].kind_discriminant() == slot.kind_discriminant()
                {
                    shared.push((slot.slot_id, analysis.slots[canon_idx].slot_id));
                }
            }
            Lattice::Single(Root::AnchorSlot(anchor_idx)) => {
                let anchor_idx = anchor_idx as usize;
                if anchor_idx == slot_idx || promoted_slots[anchor_idx] {
                    continue;
                }
                let anchor = &analysis.slots[anchor_idx];
                if anchor.kind_discriminant() == slot.kind_discriminant()
                    && anchor.byte_size == slot.byte_size
                    && anchor.alignment == slot.alignment
                    && anchor.structural_type == slot.structural_type
                    && anchor.access == slot.access
                    && dominators
                        .get_or_insert_with(|| compute_dominators(function))
                        .dominates(anchor.block_idx as usize, slot.block_idx as usize)
                {
                    shared.push((slot.slot_id, anchor.slot_id));
                }
            }
            Lattice::Top | Lattice::Bottom => {}
        }
    }

    rename(function, &shared);
    clear_noop_edge_bindings(function, &edges_with_work);
    Ok(dissolved)
}

/// Copies whose result now lives in their source's slot, plus dead block-entry
/// instructions from promoted `Address` block parameters.
#[derive(Default)]
pub(crate) struct Dissolved {
    operations: Vec<OperationId>,
    instructions: Vec<std::ops::Range<u32>>,
    promoted_instructions: Vec<SelectedInstructionId>,
}

/// Removes the self-copies of dissolved copies and dead entry instructions of
/// promoted `Address` parameters, then prunes unused registers and renumbers.
#[cfg(test)]
pub(crate) fn drop_copies(function: &mut SelectedFunction, dissolved: Dissolved) {
    drop_copies_inner(function, dissolved, None);
}

pub(crate) fn drop_copies_with_register_flags(
    function: &mut SelectedFunction,
    dissolved: Dissolved,
    register_flags: &mut Vec<bool>,
) {
    drop_copies_inner(function, dissolved, Some(register_flags));
}

fn drop_copies_inner(
    function: &mut SelectedFunction,
    dissolved: Dissolved,
    register_flags: Option<&mut Vec<bool>>,
) {
    if dissolved.instructions.is_empty() && dissolved.promoted_instructions.is_empty() {
        return;
    }
    let max_promoted = dissolved
        .promoted_instructions
        .iter()
        .map(|id| id.0 as usize + 1)
        .max()
        .unwrap_or(0);
    let mut promoted_set = vec![false; max_promoted];
    for id in dissolved.promoted_instructions {
        promoted_set[id.0 as usize] = true;
    }
    let gone = |id: SelectedInstructionId| {
        promoted_set.get(id.0 as usize).copied().unwrap_or(false)
            || dissolved
                .instructions
                .iter()
                .any(|range| range.contains(&id.0))
    };
    std::sync::Arc::make_mut(&mut function.contracts)
        .memory_accesses
        .retain(|access| !gone(access.instruction));
    for block in function.blocks.iter_mut() {
        block
            .instructions
            .retain(|instruction| !gone(instruction.id));
    }
    if let Some(flags) = register_flags {
        selected_instructions::compaction::prune_dead_metadata_with_register_flags(function, flags);
    } else {
        selected_instructions::compaction::prune_dead_metadata(function);
    }
    selected_instructions::compaction::renumber_function(function);
}

const SHARED_PARAM_INLINE_LIMIT: usize = 16;

struct SplitMixHasher(u64);

impl std::hash::Hasher for SplitMixHasher {
    fn finish(&self) -> u64 {
        let mut mixed = self.0;
        mixed = (mixed ^ (mixed >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        mixed = (mixed ^ (mixed >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        mixed ^ (mixed >> 31)
    }

    fn write(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            self.0 = self.0.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ u64::from(byte);
        }
    }

    fn write_u32(&mut self, value: u32) {
        self.0 = self.0.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ u64::from(value);
    }

    fn write_u64(&mut self, value: u64) {
        self.0 = self.0.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ value;
    }
}

#[inline]
fn hash_key<K: std::hash::Hash>(key: &K) -> u64 {
    let mut hasher = SplitMixHasher(0x243f_6a88_85a3_08d3);
    key.hash(&mut hasher);
    std::hash::Hasher::finish(&hasher)
}

type InvariantCanonicalKey = (
    InvariantSource,
    u32,
    u16,
    StructuralTypeId,
    StructuralAccess,
);

const EMPTY_SLOT: u32 = u32::MAX;

#[derive(Default)]
struct InvariantCanonicalTable {
    entries: Vec<(u64, InvariantCanonicalKey, usize)>,
    slots: Option<Box<[u32]>>,
}

impl InvariantCanonicalTable {
    fn find_index_with_hash(&self, key_hash: u64, key: InvariantCanonicalKey) -> Option<usize> {
        let Some(slots) = self.slots.as_deref() else {
            return self
                .entries
                .iter()
                .position(|&(entry_hash, existing_key, _)| {
                    entry_hash == key_hash && existing_key == key
                });
        };
        let slot_mask = slots.len() - 1;
        let mut slot_position = (key_hash as usize) & slot_mask;
        loop {
            let entry_slot = slots[slot_position];
            if entry_slot == EMPTY_SLOT {
                return None;
            }
            let entry_index = entry_slot as usize;
            let (entry_hash, existing_key, _) = self.entries[entry_index];
            if entry_hash == key_hash && existing_key == key {
                return Some(entry_index);
            }
            slot_position = (slot_position + 1) & slot_mask;
        }
    }

    fn get_or_insert(&mut self, key: InvariantCanonicalKey, slot_idx: usize) -> usize {
        let key_hash = hash_key(&key);
        if let Some(entry_index) = self.find_index_with_hash(key_hash, key) {
            return self.entries[entry_index].2;
        }
        let entry_index = self.entries.len();
        self.entries.push((key_hash, key, slot_idx));
        if self.slots.is_some() {
            if self.entries.len() * 2 > self.slots.as_ref().map_or(0, |slots| slots.len()) {
                self.rehash();
            } else {
                self.place_slot(entry_index);
            }
        } else if self.entries.len() > SHARED_PARAM_INLINE_LIMIT {
            self.rehash();
        }
        slot_idx
    }

    fn rehash(&mut self) {
        let slot_count = (self.entries.len() * 2).next_power_of_two().max(32);
        let mut slots = vec![EMPTY_SLOT; slot_count].into_boxed_slice();
        let slot_mask = slot_count - 1;
        for (entry_index, &(entry_hash, _, _)) in self.entries.iter().enumerate() {
            let entry_slot =
                u32::try_from(entry_index).expect("invariant canonical table exceeded u32 limit");
            assert!(
                entry_slot != EMPTY_SLOT,
                "invariant canonical table exceeded u32 limit"
            );
            let mut slot_position = (entry_hash as usize) & slot_mask;
            while slots[slot_position] != EMPTY_SLOT {
                slot_position = (slot_position + 1) & slot_mask;
            }
            slots[slot_position] = entry_slot;
        }
        self.slots = Some(slots);
    }

    fn place_slot(&mut self, entry_index: usize) {
        let entry_slot =
            u32::try_from(entry_index).expect("invariant canonical table exceeded u32 limit");
        assert!(
            entry_slot != EMPTY_SLOT,
            "invariant canonical table exceeded u32 limit"
        );
        let key_hash = self.entries[entry_index].0;
        let Some(slots) = self.slots.as_deref_mut() else {
            return;
        };
        let slot_mask = slots.len() - 1;
        let mut slot_position = (key_hash as usize) & slot_mask;
        while slots[slot_position] != EMPTY_SLOT {
            slot_position = (slot_position + 1) & slot_mask;
        }
        slots[slot_position] = entry_slot;
    }
}

#[derive(Default)]
struct LocalSlotAddressTable {
    entries: Vec<(LocalStorageSlotId, VirtualRegisterId)>,
    slots: Option<Box<[u32]>>,
}

impl LocalSlotAddressTable {
    fn find_index(&self, slot: LocalStorageSlotId) -> Option<usize> {
        let Some(slots) = self.slots.as_deref() else {
            return self
                .entries
                .iter()
                .position(|&(existing_slot, _)| existing_slot == slot);
        };
        let slot_mask = slots.len() - 1;
        let mut slot_position = (hash_key(&slot) as usize) & slot_mask;
        loop {
            let entry_slot = slots[slot_position];
            if entry_slot == EMPTY_SLOT {
                return None;
            }
            let entry_index = entry_slot as usize;
            if self.entries[entry_index].0 == slot {
                return Some(entry_index);
            }
            slot_position = (slot_position + 1) & slot_mask;
        }
    }

    fn get(&self, slot: LocalStorageSlotId) -> Option<VirtualRegisterId> {
        let entry_index = self.find_index(slot)?;
        Some(self.entries[entry_index].1)
    }

    fn insert_if_absent(&mut self, slot: LocalStorageSlotId, register: VirtualRegisterId) {
        if self.find_index(slot).is_some() {
            return;
        }
        let entry_index = self.entries.len();
        self.entries.push((slot, register));
        if self.slots.is_some() {
            if self.entries.len() * 2 > self.slots.as_ref().map_or(0, |slots| slots.len()) {
                self.rehash();
            } else {
                self.place_slot(entry_index);
            }
        } else if self.entries.len() > SHARED_PARAM_INLINE_LIMIT {
            self.rehash();
        }
    }

    fn rehash(&mut self) {
        let slot_count = (self.entries.len() * 2).next_power_of_two().max(32);
        let mut slots = vec![EMPTY_SLOT; slot_count].into_boxed_slice();
        let slot_mask = slot_count - 1;
        for (entry_index, &(entry_slot_id, _)) in self.entries.iter().enumerate() {
            let entry_slot =
                u32::try_from(entry_index).expect("local slot address table exceeded u32 limit");
            assert!(
                entry_slot != EMPTY_SLOT,
                "local slot address table exceeded u32 limit"
            );
            let mut slot_position = (hash_key(&entry_slot_id) as usize) & slot_mask;
            while slots[slot_position] != EMPTY_SLOT {
                slot_position = (slot_position + 1) & slot_mask;
            }
            slots[slot_position] = entry_slot;
        }
        self.slots = Some(slots);
    }

    fn place_slot(&mut self, entry_index: usize) {
        let entry_slot =
            u32::try_from(entry_index).expect("local slot address table exceeded u32 limit");
        assert!(
            entry_slot != EMPTY_SLOT,
            "local slot address table exceeded u32 limit"
        );
        let slot_hash = hash_key(&self.entries[entry_index].0);
        let Some(slots) = self.slots.as_deref_mut() else {
            return;
        };
        let slot_mask = slots.len() - 1;
        let mut slot_position = (slot_hash as usize) & slot_mask;
        while slots[slot_position] != EMPTY_SLOT {
            slot_position = (slot_position + 1) & slot_mask;
        }
        slots[slot_position] = entry_slot;
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum InvariantSource {
    Register(VirtualRegisterId),
    LocalSlotAddress {
        slot: LocalStorageSlotId,
        place: PlaceId,
        byte_count: u32,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Root {
    Invariant(InvariantSource),
    AnchorSlot(u32),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Lattice {
    Top,
    Single(Root),
    Bottom,
}

impl Lattice {
    fn meet(self, other: Self) -> Self {
        match (self, other) {
            (Self::Top, x) | (x, Self::Top) => x,
            (Self::Single(a), Self::Single(b)) if a == b => Self::Single(a),
            _ => Self::Bottom,
        }
    }
}

#[derive(Debug, Clone, Copy)]
enum EdgeSource {
    BlockSlot(u32),
    Invariant(InvariantSource),
    Opaque,
}

#[derive(Debug, Clone, Copy)]
enum SlotKind {
    Address {
        addr_inst: SelectedInstructionId,
        load_inst: SelectedInstructionId,
        referent_reg: VirtualRegisterId,
    },
    WholeValue,
}

struct SlotInfo {
    slot_id: LocalStorageSlotId,
    block_idx: u32, // Index into `function.blocks` for the owning `Source` block.
    byte_size: u32,
    alignment: u16,
    structural_type: StructuralTypeId,
    access: StructuralAccess,
    kind: SlotKind,
    unwritten: bool, // True when no store writes the slot or (for owned values) its place.
    has_case_dispatch: bool, // True when any successor dispatches a structural case directly from this slot.
    address_promotable: bool, // True only when entry has no predecessors, no boundary settlements interfere, and the entry reload is SSA.
    has_opaque_edge: bool, // True if any incoming edge carries edge work, source indices, or an untracked source.
}

impl SlotInfo {
    fn kind_discriminant(&self) -> u8 {
        match self.kind {
            SlotKind::Address { .. } => 0,
            SlotKind::WholeValue => 1,
        }
    }
}

struct SlotAnalysis {
    entry_idx: usize,
    entry_has_preds: bool,
    slots: Vec<SlotInfo>,
    incoming_offsets: Vec<u32>,
    incoming_edges: Vec<EdgeSource>,
}

impl SlotAnalysis {
    fn empty() -> Self {
        Self {
            entry_idx: 0,
            entry_has_preds: false,
            slots: Vec::new(),
            incoming_offsets: Vec::new(),
            incoming_edges: Vec::new(),
        }
    }

    fn incoming(&self, slot_idx: usize) -> &[EdgeSource] {
        let start = self.incoming_offsets[slot_idx] as usize;
        let end = self.incoming_offsets[slot_idx + 1] as usize;
        &self.incoming_edges[start..end]
    }
}

fn analyze_slots(
    function: &SelectedFunction,
    edges_with_work: &[semantic_vocabulary::EdgeId],
    dissolved: &[OperationId],
    entry_idx: usize,
    has_8byte_block_param_slot: bool,
    reg_stats: &RegisterUsageStats,
) -> SlotAnalysis {
    const NONE_INDEX: u32 = u32::MAX;
    let entry_has_preds = function.blocks.iter().any(|block| {
        crate::instruction_selection::selection::transport::TerminatorSuccessors::from_terminator(
            &block.terminator,
        )
        .iter()
        .any(|succ| succ.block == function.entry_block)
    });

    let addresses = WholeSlotAddresses::new(function);
    let entry_local_written_outside = if entry_has_preds {
        Vec::new()
    } else {
        local_slots_written_outside_entry(function, entry_idx)
    };
    let write_summary = SlotWriteSummary::new(function, dissolved);
    let block_settlements =
        if !has_8byte_block_param_slot || function.boundary_settlements.is_empty() {
            Vec::new()
        } else {
            let max_block_id = function
                .blocks
                .iter()
                .map(|b| b.id.0 as usize + 1)
                .chain(
                    function
                        .boundary_settlements
                        .iter()
                        .map(|s| s.block.0 as usize + 1),
                )
                .max()
                .unwrap_or(0);
            let mut settlements = vec![false; max_block_id];
            for s in &function.boundary_settlements {
                settlements[s.block.0 as usize] = true;
            }
            settlements
        };

    // Map `BlockId -> index in function.blocks` for `Source(block)` blocks.
    let max_source_block = function
        .blocks
        .iter()
        .filter_map(|b| match b.origin {
            SelectedBlockOrigin::Source(src) => Some(src.get() as usize + 1),
            SelectedBlockOrigin::Operation { .. }
            | SelectedBlockOrigin::CaseDispatch { .. }
            | SelectedBlockOrigin::EdgeTransfer { .. } => None,
        })
        .max()
        .unwrap_or(0);
    let mut source_block_idx: Vec<u32> = vec![NONE_INDEX; max_source_block];
    for (idx, block) in function.blocks.iter().enumerate() {
        if let SelectedBlockOrigin::Source(src_block) = block.origin {
            source_block_idx[src_block.get() as usize] = idx as u32;
        }
    }

    // Index `Block(block)` ReadPlace and AddressLocal memory accesses by instruction id
    // only when an 8-byte `StructuralBlockParameter` slot exists to match `Address` promotion.
    let (block_read_place, block_addr_local) = if !has_8byte_block_param_slot
        || function.memory_accesses.is_empty()
    {
        (Vec::new(), Vec::new())
    } else {
        let max_inst_id = function
            .memory_accesses
            .iter()
            .map(|a| a.instruction.0 as usize + 1)
            .max()
            .unwrap_or(0);
        let mut read_place: Vec<Option<(BlockId, PlaceId)>> = vec![None; max_inst_id];
        let mut addr_local: Vec<Option<(BlockId, LocalStorageSlotId)>> = vec![None; max_inst_id];
        for access in &function.memory_accesses {
            if let SelectedMemoryAccessOrigin::Block(owner) = access.origin {
                match access.role {
                    SelectedMemoryAccessRole::ReadPlace
                        if access.byte_offset == 0 && access.byte_count == 8 =>
                    {
                        read_place[access.instruction.0 as usize] = Some((owner, access.place));
                    }
                    SelectedMemoryAccessRole::AddressLocal { slot } if access.byte_offset == 0 => {
                        addr_local[access.instruction.0 as usize] = Some((owner, slot));
                    }
                    SelectedMemoryAccessRole::ReadReturnedView { .. }
                    | SelectedMemoryAccessRole::ReadByteSpan { .. }
                    | SelectedMemoryAccessRole::WriteByteSpan { .. }
                    | SelectedMemoryAccessRole::WriteByteSequence { .. }
                    | SelectedMemoryAccessRole::ReadByteSequence { .. }
                    | SelectedMemoryAccessRole::ReadMeasuredSpan { .. }
                    | SelectedMemoryAccessRole::WriteIndexedPrimitive { .. }
                    | SelectedMemoryAccessRole::WriteIndexedStructural { .. }
                    | SelectedMemoryAccessRole::ReadIndexedPrimitive { .. }
                    | SelectedMemoryAccessRole::ReadElementView { .. }
                    | SelectedMemoryAccessRole::WriteElementView { .. }
                    | SelectedMemoryAccessRole::ReadPlace
                    | SelectedMemoryAccessRole::WritePlace
                    | SelectedMemoryAccessRole::ReadBacking
                    | SelectedMemoryAccessRole::WriteBacking
                    | SelectedMemoryAccessRole::ReadBackingSpan
                    | SelectedMemoryAccessRole::WriteBackingSpan
                    | SelectedMemoryAccessRole::ReadLocal { .. }
                    | SelectedMemoryAccessRole::WriteLocal { .. }
                    | SelectedMemoryAccessRole::AddressLocal { .. }
                    | SelectedMemoryAccessRole::WriteOutgoing { .. }
                    | SelectedMemoryAccessRole::AddressOutgoing { .. } => {}
                }
            }
        }
        (read_place, addr_local)
    };

    // Pre-index entry `FrameAddress` and `Load64` instructions in a single pass
    // over blocks owning 8-byte `StructuralBlockParameter` slots so per-slot
    // classification runs in O(log S) instead of rescanning each block twice.
    #[derive(Clone, Copy)]
    enum EntryAddrMatch {
        Single(SelectedInstructionId, VirtualRegisterId),
        Multiple,
    }
    #[derive(Clone, Copy)]
    enum EntryLoadMatch {
        None,
        Single {
            block_idx: u32,
            load_inst: SelectedInstructionId,
            referent_reg: VirtualRegisterId,
            block: BlockId,
            place: PlaceId,
        },
        Multiple,
    }
    let mut entry_addr_by_slot: Vec<(LocalStorageSlotId, EntryAddrMatch)> = Vec::new();
    let mut entry_load_by_addr_reg: Vec<EntryLoadMatch> = if has_8byte_block_param_slot {
        vec![EntryLoadMatch::None; function.virtual_registers.len()]
    } else {
        Vec::new()
    };
    let mut non_param_local_slots: Vec<LocalStorageSlotId> = Vec::new();
    if has_8byte_block_param_slot {
        let mut block_has_8byte_param = vec![false; function.blocks.len()];
        for local_slot in &function.local_storage_slots {
            match local_slot.id {
                LocalStorageSlotId::StructuralBlockParameter { block, .. }
                    if local_slot.byte_size == 8 =>
                {
                    let b_idx = source_block_idx
                        .get(block.get() as usize)
                        .copied()
                        .unwrap_or(NONE_INDEX);
                    if b_idx != NONE_INDEX {
                        block_has_8byte_param[b_idx as usize] = true;
                    }
                }
                LocalStorageSlotId::StructuralBlockParameter { .. } => {}
                other @ LocalStorageSlotId::InvocationResult { .. }
                | other @ LocalStorageSlotId::InvocationArgument { .. }
                | other @ LocalStorageSlotId::StructuralParameter { .. }
                | other @ LocalStorageSlotId::Spill { .. }
                | other @ LocalStorageSlotId::Structural { .. }
                | other @ LocalStorageSlotId::StructuralCallArgument { .. }
                | other @ LocalStorageSlotId::EdgeSnapshot { .. }
                | other @ LocalStorageSlotId::Boundary { .. }
                | other @ LocalStorageSlotId::BoundaryResult { .. }
                | other @ LocalStorageSlotId::Inlined { .. }
                | other @ LocalStorageSlotId::WideScalar { .. }
                | other @ LocalStorageSlotId::WideScratch { .. }
                    if !entry_has_preds =>
                {
                    non_param_local_slots.push(other)
                }
                LocalStorageSlotId::InvocationResult { .. }
                | LocalStorageSlotId::InvocationArgument { .. }
                | LocalStorageSlotId::StructuralParameter { .. }
                | LocalStorageSlotId::Spill { .. }
                | LocalStorageSlotId::Structural { .. }
                | LocalStorageSlotId::StructuralCallArgument { .. }
                | LocalStorageSlotId::EdgeSnapshot { .. }
                | LocalStorageSlotId::Boundary { .. }
                | LocalStorageSlotId::BoundaryResult { .. }
                | LocalStorageSlotId::Inlined { .. }
                | LocalStorageSlotId::WideScalar { .. }
                | LocalStorageSlotId::WideScratch { .. } => {}
            }
        }
        if non_param_local_slots.len() > 1 && !non_param_local_slots.is_sorted() {
            non_param_local_slots.sort_unstable();
        }
        for (b_idx, &needs_scan) in block_has_8byte_param.iter().enumerate() {
            if !needs_scan {
                continue;
            }
            for inst in &function.blocks[b_idx].instructions {
                if inst.provenance != SelectedInstructionProvenance::default() {
                    continue;
                }
                #[allow(
                    clippy::wildcard_enum_match_arm,
                    reason = "subset dispatch over full 595+ variant SelectedInstructionKind ISA catalog"
                )]
                match inst.kind {
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(slot),
                        byte_offset: 0,
                    } if inst.operands.len() == 1
                        && inst.operands[0].access == RegisterOperandAccess::Def
                        && matches!(slot, LocalStorageSlotId::StructuralBlockParameter { .. }) =>
                    {
                        let LocalStorageSlotId::StructuralBlockParameter { block, .. } = slot
                        else {
                            continue;
                        };
                        if block_addr_local.get(inst.id.0 as usize).copied().flatten()
                            == Some((block, slot))
                        {
                            if let Some((_, existing)) =
                                entry_addr_by_slot.iter_mut().find(|(s, _)| *s == slot)
                            {
                                *existing = EntryAddrMatch::Multiple;
                            } else {
                                entry_addr_by_slot.push((
                                    slot,
                                    EntryAddrMatch::Single(
                                        inst.id,
                                        inst.operands[0].virtual_register,
                                    ),
                                ));
                            }
                        }
                    }
                    SelectedInstructionKind::Load64 { byte_offset: 0 }
                        if inst.operands.len() == 2
                            && inst.operands[0].access == RegisterOperandAccess::Use
                            && inst.operands[1].access == RegisterOperandAccess::Def =>
                    {
                        if let Some((block, place)) =
                            block_read_place.get(inst.id.0 as usize).copied().flatten()
                        {
                            let addr_reg = inst.operands[0].virtual_register;
                            if let Some(entry) = entry_load_by_addr_reg.get_mut(addr_reg.0 as usize)
                            {
                                *entry = match *entry {
                                    EntryLoadMatch::None => EntryLoadMatch::Single {
                                        block_idx: b_idx as u32,
                                        load_inst: inst.id,
                                        referent_reg: inst.operands[1].virtual_register,
                                        block,
                                        place,
                                    },
                                    EntryLoadMatch::Single { .. } | EntryLoadMatch::Multiple => {
                                        EntryLoadMatch::Multiple
                                    }
                                };
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        if entry_addr_by_slot.len() > 1 && !entry_addr_by_slot.is_sorted_by_key(|(s, _)| *s) {
            entry_addr_by_slot.sort_unstable_by_key(|(s, _)| *s);
        }
    }

    let mut slots: Vec<SlotInfo> = Vec::new();
    let mut slot_to_idx: Vec<(LocalStorageSlotId, u32)> = Vec::new();
    let mut referent_to_slot_idx: Vec<u32> = if has_8byte_block_param_slot {
        vec![NONE_INDEX; function.virtual_registers.len()]
    } else {
        Vec::new()
    };

    let block_parameter_lookup = BlockParameterDeclarationIndex::new(function);
    for local_slot in &function.local_storage_slots {
        let LocalStorageSlotId::StructuralBlockParameter { block, place } = local_slot.id else {
            continue;
        };
        let Some(decl) = block_parameter_lookup.find(block, place) else {
            continue;
        };
        let b_idx_u32 = source_block_idx
            .get(block.get() as usize)
            .copied()
            .unwrap_or(NONE_INDEX);
        if b_idx_u32 == NONE_INDEX {
            continue;
        }
        let b_idx = b_idx_u32 as usize;

        let mut kind = SlotKind::WholeValue;
        let mut address_promotable = false;
        if local_slot.byte_size == 8
            && let Ok(addr_pos) =
                entry_addr_by_slot.binary_search_by_key(&local_slot.id, |(s, _)| *s)
            && let EntryAddrMatch::Single(addr_inst, addr_reg) = entry_addr_by_slot[addr_pos].1
            && reg_stats.total_uses(addr_reg) == 1
            && let Some(EntryLoadMatch::Single {
                block_idx: load_b_idx,
                load_inst,
                referent_reg,
                block: load_block,
                place: load_place,
            }) = entry_load_by_addr_reg.get(addr_reg.0 as usize).copied()
            && load_b_idx == b_idx_u32
            && load_block == block
            && load_place == place
        {
            kind = SlotKind::Address {
                addr_inst,
                load_inst,
                referent_reg,
            };
            address_promotable = !entry_has_preds
                && !block_settlements
                    .get(function.blocks[b_idx].id.0 as usize)
                    .copied()
                    .unwrap_or(false)
                && !block_settlements
                    .get(function.entry_block.0 as usize)
                    .copied()
                    .unwrap_or(false)
                && reg_stats.def_count(referent_reg) == 1
                && !reg_stats.is_used_as_use_def(referent_reg);
        }

        let is_unwritten = write_summary.is_unwritten(local_slot.id, place, decl.access);
        let idx = slots.len() as u32;
        slot_to_idx.push((local_slot.id, idx));
        if let SlotKind::Address { referent_reg, .. } = kind
            && let Some(slot_entry) = referent_to_slot_idx.get_mut(referent_reg.0 as usize)
        {
            *slot_entry = idx;
        }
        slots.push(SlotInfo {
            slot_id: local_slot.id,
            block_idx: b_idx_u32,
            byte_size: local_slot.byte_size,
            alignment: local_slot.alignment,
            structural_type: decl.structural_type,
            access: decl.access,
            kind,
            unwritten: is_unwritten,
            has_case_dispatch: false,
            address_promotable: address_promotable && is_unwritten,
            has_opaque_edge: false,
        });
    }
    slot_to_idx.sort_unstable_by_key(|(id, _)| *id);
    let lookup_slot_idx = |slot: LocalStorageSlotId| -> Option<u32> {
        slot_to_idx
            .binary_search_by_key(&slot, |(id, _)| *id)
            .ok()
            .map(|pos| slot_to_idx[pos].1)
    };

    // Collect incoming edges into a flat CSR and record case-dispatch references across the CFG.
    let mut incoming_counts = vec![0u32; slots.len()];
    let mut raw_incoming: Vec<(u32, EdgeSource)> = Vec::new();
    for row in function.blocks.iter() {
        for successor in crate::instruction_selection::selection::transport::TerminatorSuccessors::from_terminator(&row.terminator) {
            if let Some(case) = &successor.structural_case
                && let SelectedCaseDispatchSource::Local { slot } = case.source
                && let Some(idx) = lookup_slot_idx(slot)
            {
                slots[idx as usize].has_case_dispatch = true;
                slots[idx as usize].address_promotable = false;
            }
            let edge_has_work = successor_edge_has_work(successor.psi_edge, edges_with_work);
            for binding in &successor.structural_bindings {
                let dst_slot = match binding.transport {
                    SelectedStructuralTransport::Address { destination, .. }
                    | SelectedStructuralTransport::WholeValue { destination, .. }
                    | SelectedStructuralTransport::ScalarReference { destination, .. } => {
                        destination
                    }
                    SelectedStructuralTransport::Unused => continue,
                };
                let Some(dst_idx_u32) = lookup_slot_idx(dst_slot) else {
                    continue;
                };
                let dst_idx = dst_idx_u32 as usize;
                if edge_has_work || !binding.source_indices.is_empty() {
                    raw_incoming.push((dst_idx_u32, EdgeSource::Opaque));
                    incoming_counts[dst_idx] += 1;
                    slots[dst_idx].has_opaque_edge = true;
                    continue;
                }
                let edge_source = match (slots[dst_idx].kind, binding.transport) {
                    (
                        SlotKind::Address { referent_reg, .. },
                        SelectedStructuralTransport::Address {
                            base,
                            byte_offset: 0,
                            byte_count,
                            ..
                        },
                    ) => match base {
                        SelectedAddressBase::Local(local_slot)
                            if !matches!(
                                local_slot,
                                LocalStorageSlotId::StructuralBlockParameter { .. }
                            ) =>
                        {
                            if !entry_has_preds
                                && non_param_local_slots.binary_search(&local_slot).is_ok()
                            {
                                EdgeSource::Invariant(InvariantSource::LocalSlotAddress {
                                    slot: local_slot,
                                    place: binding.semantic.argument.place,
                                    byte_count,
                                })
                            } else {
                                EdgeSource::Opaque
                            }
                        }
                        SelectedAddressBase::Register(ptr) => {
                            let src_idx = referent_to_slot_idx
                                .get(ptr.0 as usize)
                                .copied()
                                .unwrap_or(NONE_INDEX);
                            if src_idx != NONE_INDEX {
                                EdgeSource::BlockSlot(src_idx)
                            } else if !entry_has_preds
                                && reg_stats.is_entry_invariant(function, ptr)
                                && same_register_class(function, ptr, referent_reg)
                            {
                                EdgeSource::Invariant(InvariantSource::Register(ptr))
                            } else {
                                EdgeSource::Opaque
                            }
                        }
                        _ => EdgeSource::Opaque,
                    },
                    (
                        SlotKind::WholeValue,
                        SelectedStructuralTransport::WholeValue {
                            argument,
                            source_byte_offset: 0,
                            byte_size,
                            ..
                        },
                    ) if byte_size == slots[dst_idx].byte_size => {
                        if let Some(src_slot) = addresses.of(function, argument)
                            && let Some(src_idx_u32) = lookup_slot_idx(src_slot)
                            && let src_idx = src_idx_u32 as usize
                            && matches!(slots[src_idx].kind, SlotKind::WholeValue)
                            && slots[src_idx].byte_size == slots[dst_idx].byte_size
                            && slots[src_idx].alignment == slots[dst_idx].alignment
                            && slots[src_idx].structural_type == slots[dst_idx].structural_type
                            && slots[src_idx].access == slots[dst_idx].access
                        {
                            EdgeSource::BlockSlot(src_idx_u32)
                        } else if !entry_has_preds
                            && is_whole_value_invariant_source(
                                function,
                                argument,
                                slots[dst_idx].access,
                                &addresses,
                                reg_stats,
                                &entry_local_written_outside,
                            )
                        {
                            EdgeSource::Invariant(InvariantSource::Register(argument))
                        } else {
                            EdgeSource::Opaque
                        }
                    }
                    _ => EdgeSource::Opaque,
                };
                if matches!(edge_source, EdgeSource::Opaque) {
                    slots[dst_idx].has_opaque_edge = true;
                }
                raw_incoming.push((dst_idx_u32, edge_source));
                incoming_counts[dst_idx] += 1;
            }
        }
    }

    if raw_incoming.len() >= NONE_INDEX as usize {
        return SlotAnalysis::empty();
    }
    let mut incoming_offsets = vec![0u32; slots.len() + 1];
    for slot_index in 0..slots.len() {
        incoming_offsets[slot_index + 1] =
            incoming_offsets[slot_index] + incoming_counts[slot_index];
    }
    incoming_counts.copy_from_slice(&incoming_offsets[..slots.len()]);
    let mut incoming_edges = vec![EdgeSource::Opaque; raw_incoming.len()];
    for (dst_idx_u32, edge_source) in raw_incoming {
        let dst_idx = dst_idx_u32 as usize;
        let write_pos = incoming_counts[dst_idx] as usize;
        incoming_edges[write_pos] = edge_source;
        incoming_counts[dst_idx] += 1;
    }

    for (slot_idx, slot) in slots.iter_mut().enumerate() {
        if incoming_offsets[slot_idx] == incoming_offsets[slot_idx + 1]
            || !slot.unwritten
            || slot.has_case_dispatch
        {
            slot.address_promotable = false;
        }
    }

    SlotAnalysis {
        entry_idx,
        entry_has_preds,
        slots,
        incoming_offsets,
        incoming_edges,
    }
}

fn build_slot_consumer_csr(analysis: &SlotAnalysis) -> (Vec<u32>, Vec<u32>) {
    let slot_count = analysis.slots.len();
    let mut consumer_counts = vec![0u32; slot_count];
    for dst_slot in 0..slot_count {
        for &edge in analysis.incoming(dst_slot) {
            if let EdgeSource::BlockSlot(src_slot_u32) = edge
                && let src_slot = src_slot_u32 as usize
                && src_slot != dst_slot
                && src_slot < slot_count
            {
                consumer_counts[src_slot] += 1;
            }
        }
    }
    let mut consumer_offsets = vec![0u32; slot_count + 1];
    for slot_index in 0..slot_count {
        consumer_offsets[slot_index + 1] =
            consumer_offsets[slot_index] + consumer_counts[slot_index];
    }
    consumer_counts.copy_from_slice(&consumer_offsets[..slot_count]);
    let mut consumer_targets = vec![0u32; consumer_offsets[slot_count] as usize];
    for dst_slot in 0..slot_count {
        for &edge in analysis.incoming(dst_slot) {
            if let EdgeSource::BlockSlot(src_slot_u32) = edge
                && let src_slot = src_slot_u32 as usize
                && src_slot != dst_slot
                && src_slot < slot_count
            {
                let write_pos = consumer_counts[src_slot] as usize;
                consumer_targets[write_pos] = dst_slot as u32;
                consumer_counts[src_slot] += 1;
            }
        }
    }
    (consumer_offsets, consumer_targets)
}

fn solve_roots(analysis: &SlotAnalysis) -> Vec<Lattice> {
    let n = analysis.slots.len();
    // Pass 1: find function-invariant single-root equivalence classes.
    let mut pass1 = vec![Lattice::Top; n];
    let mut has_pass1_non_bottom = false;
    let mut has_any_invariant_edge = false;
    for (i, slot) in analysis.slots.iter().enumerate() {
        let incoming = analysis.incoming(i);
        if !slot.unwritten || slot.has_case_dispatch || incoming.is_empty() || slot.has_opaque_edge
        {
            pass1[i] = Lattice::Bottom;
        } else {
            has_pass1_non_bottom = true;
            if !has_any_invariant_edge
                && incoming
                    .iter()
                    .any(|edge| matches!(edge, EdgeSource::Invariant(_)))
            {
                has_any_invariant_edge = true;
            }
        }
    }

    let mut consumer_csr: Option<(Vec<u32>, Vec<u32>)> = None;
    let mut worklist: Vec<u32> = Vec::new();
    let mut in_worklist: Vec<bool> = Vec::new();

    if has_pass1_non_bottom && has_any_invariant_edge {
        let (consumer_offsets, consumer_targets) =
            consumer_csr.get_or_insert_with(|| build_slot_consumer_csr(analysis));
        in_worklist.resize(n, false);
        for slot_index in 0..n {
            if pass1[slot_index] == Lattice::Bottom {
                let start = consumer_offsets[slot_index] as usize;
                let end = consumer_offsets[slot_index + 1] as usize;
                for &dst_slot_u32 in &consumer_targets[start..end] {
                    let dst_slot = dst_slot_u32 as usize;
                    if pass1[dst_slot] != Lattice::Bottom && !in_worklist[dst_slot] {
                        in_worklist[dst_slot] = true;
                        worklist.push(dst_slot_u32);
                    }
                }
            } else if !in_worklist[slot_index]
                && analysis
                    .incoming(slot_index)
                    .iter()
                    .any(|edge| matches!(edge, EdgeSource::Invariant(_)))
            {
                in_worklist[slot_index] = true;
                worklist.push(slot_index as u32);
            }
        }
        let mut head = 0usize;
        while head < worklist.len() {
            let slot_index = worklist[head] as usize;
            head += 1;
            in_worklist[slot_index] = false;
            if pass1[slot_index] == Lattice::Bottom {
                continue;
            }
            let mut next = Lattice::Top;
            for &edge in analysis.incoming(slot_index) {
                let contrib = match edge {
                    EdgeSource::Invariant(inv) => Lattice::Single(Root::Invariant(inv)),
                    EdgeSource::BlockSlot(j) if j as usize == slot_index => Lattice::Top,
                    EdgeSource::BlockSlot(j) => pass1[j as usize],
                    EdgeSource::Opaque => Lattice::Bottom,
                };
                next = next.meet(contrib);
                if next == Lattice::Bottom {
                    break;
                }
            }
            if next != pass1[slot_index] {
                pass1[slot_index] = next;
                let start = consumer_offsets[slot_index] as usize;
                let end = consumer_offsets[slot_index + 1] as usize;
                for &dst_slot_u32 in &consumer_targets[start..end] {
                    let dst_slot = dst_slot_u32 as usize;
                    if pass1[dst_slot] != Lattice::Bottom && !in_worklist[dst_slot] {
                        in_worklist[dst_slot] = true;
                        worklist.push(dst_slot_u32);
                    }
                }
            }
        }
    }

    // Pass 2: for slots that did not converge to a function-invariant root,
    // solve single-anchor equivalence classes (`AnchorSlot(anchor_idx)`).
    let mut pass2 = vec![Lattice::Top; n];
    let mut is_anchor = vec![false; n];
    let mut has_any_anchor = false;
    let mut has_propagatable_pass2 = false;
    for (i, slot) in analysis.slots.iter().enumerate() {
        if matches!(pass1[i], Lattice::Single(Root::Invariant(_))) {
            pass2[i] = pass1[i];
            continue;
        }
        let incoming = analysis.incoming(i);
        if !slot.unwritten || slot.has_case_dispatch || incoming.is_empty() {
            pass2[i] = Lattice::Bottom;
            continue;
        }
        // Any unwritten slot with an opaque or external edge that failed Pass 1
        // acts as an anchor for downstream blocks that only pass its slot along.
        let has_non_slot_edge = incoming
            .iter()
            .any(|e| !matches!(e, EdgeSource::BlockSlot(_)));
        if has_non_slot_edge {
            pass2[i] = Lattice::Single(Root::AnchorSlot(i as u32));
            is_anchor[i] = true;
            has_any_anchor = true;
        } else {
            has_propagatable_pass2 = true;
        }
    }

    if has_any_anchor && has_propagatable_pass2 {
        let (consumer_offsets, consumer_targets) =
            consumer_csr.get_or_insert_with(|| build_slot_consumer_csr(analysis));
        worklist.clear();
        if in_worklist.is_empty() {
            in_worklist.resize(n, false);
        }
        let is_propagatable = |slot_index: usize, state: &[Lattice]| -> bool {
            !is_anchor[slot_index]
                && state[slot_index] != Lattice::Bottom
                && !matches!(pass1[slot_index], Lattice::Single(Root::Invariant(_)))
        };
        for src_slot in 0..n {
            if pass2[src_slot] == Lattice::Top {
                continue;
            }
            let start = consumer_offsets[src_slot] as usize;
            let end = consumer_offsets[src_slot + 1] as usize;
            for &dst_slot_u32 in &consumer_targets[start..end] {
                let dst_slot = dst_slot_u32 as usize;
                if is_propagatable(dst_slot, &pass2) && !in_worklist[dst_slot] {
                    in_worklist[dst_slot] = true;
                    worklist.push(dst_slot_u32);
                }
            }
        }
        let mut head = 0usize;
        while head < worklist.len() {
            let slot_index = worklist[head] as usize;
            head += 1;
            in_worklist[slot_index] = false;
            if !is_propagatable(slot_index, &pass2) {
                continue;
            }
            let mut next = Lattice::Top;
            for &edge in analysis.incoming(slot_index) {
                let contrib = match edge {
                    EdgeSource::BlockSlot(j) if j as usize == slot_index => Lattice::Top,
                    EdgeSource::BlockSlot(j) => pass2[j as usize],
                    EdgeSource::Invariant(_) | EdgeSource::Opaque => Lattice::Bottom,
                };
                next = next.meet(contrib);
                if next == Lattice::Bottom {
                    break;
                }
            }
            if next != pass2[slot_index] {
                pass2[slot_index] = next;
                let start = consumer_offsets[slot_index] as usize;
                let end = consumer_offsets[slot_index + 1] as usize;
                for &dst_slot_u32 in &consumer_targets[start..end] {
                    let dst_slot = dst_slot_u32 as usize;
                    if is_propagatable(dst_slot, &pass2) && !in_worklist[dst_slot] {
                        in_worklist[dst_slot] = true;
                        worklist.push(dst_slot_u32);
                    }
                }
            }
        }
    }

    pass2
}

fn apply_address_promotions(
    function_index: usize,
    function: &mut SelectedFunction,
    analysis: &SlotAnalysis,
    sorted_pairs: &[(InvariantSource, u32)],
    constraints: &SelectedConstraintKeys,
    catalog: &PreparedRegisterConstraintCatalog,
    promoted_instructions: &mut Vec<SelectedInstructionId>,
) -> Result<(), SelectedInstructionError> {
    if analysis.entry_has_preds {
        return Ok(());
    }
    let error = || SelectedInstructionError::FunctionProjectionMismatch {
        function: function_index,
    };
    let mut next_inst_id: u32 = function
        .blocks
        .iter()
        .map(|b| b.instructions.len() + 1)
        .sum::<usize>()
        .try_into()
        .map_err(|_| error())?;

    let entry_source_block = function.blocks[analysis.entry_idx].source_block();
    let mut inserted_entry_insts: Vec<selected_instructions::SelectedInstruction> = Vec::new();
    let mut inserted_accesses: Vec<SelectedMemoryAccess> = Vec::new();
    let mut reg_substitutions: Vec<Option<VirtualRegisterId>> =
        vec![None; function.virtual_registers.len()];
    let mut promoted_slot_ids: Vec<LocalStorageSlotId> = Vec::new();

    // Index existing `FrameAddress(Local(slot), 0)` instructions in `entry_block`
    // so `LocalSlotAddress` can reuse them without emitting a second `leaq`.
    let mut entry_local_addr_reg = LocalSlotAddressTable::default();
    for inst in &function.blocks[analysis.entry_idx].instructions {
        if let SelectedInstructionKind::FrameAddress {
            slot: FrameStorageSlotId::Local(slot),
            byte_offset: 0,
        } = inst.kind
            && inst.operands.len() == 1
            && inst.operands[0].access == RegisterOperandAccess::Def
        {
            entry_local_addr_reg.insert_if_absent(slot, inst.operands[0].virtual_register);
        }
    }

    let contracts = std::sync::Arc::make_mut(&mut function.contracts);

    let mut group_start = 0usize;
    while group_start < sorted_pairs.len() {
        let inv = sorted_pairs[group_start].0;
        let mut group_end = group_start + 1;
        while group_end < sorted_pairs.len() && sorted_pairs[group_end].0 == inv {
            group_end += 1;
        }
        let members = &sorted_pairs[group_start..group_end];
        group_start = group_end;

        let live_reg = match inv {
            InvariantSource::Register(r_inv) => {
                let src_vreg = contracts
                    .virtual_registers
                    .get(r_inv.0 as usize)
                    .cloned()
                    .ok_or_else(error)?;
                if src_vreg.entry_fixed_view.is_some() {
                    // Unpin entry-fixed ABI registers into an ordinary virtual register
                    // once at function entry so Stage 07 can assign a callee-saved home
                    // across calls (or coalesce back to the ABI register when frameless).
                    let copy_id = SelectedInstructionId(next_inst_id);
                    next_inst_id = next_inst_id.checked_add(1).ok_or_else(error)?;
                    let r_live = VirtualRegisterId(
                        contracts
                            .virtual_registers
                            .len()
                            .try_into()
                            .map_err(|_| error())?,
                    );
                    contracts.virtual_registers.push(VirtualRegister {
                        id: r_live,
                        scalar_type: src_vreg.scalar_type,
                        class: src_vreg.class,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: copy_id,
                            operand: 1,
                        },
                        definition_site: src_vreg.definition_site,
                        entry_fixed_view: None,
                    });
                    inserted_entry_insts.push(
                        crate::instruction_selection::selection::constraints::instruction(
                            copy_id,
                            SelectedInstructionKind::CopyI64,
                            constraints.copy_i64,
                            &[r_inv, r_live],
                            SelectedInstructionProvenance::default(),
                            catalog,
                        )?,
                    );
                    r_live
                } else {
                    r_inv
                }
            }
            InvariantSource::LocalSlotAddress {
                slot: local_slot,
                place,
                byte_count,
            } => {
                if let Some(existing_register) = entry_local_addr_reg.get(local_slot) {
                    existing_register
                } else {
                    let Some(frame_addr_key) = constraints.frame_address else {
                        continue;
                    };
                    let addr_id = SelectedInstructionId(next_inst_id);
                    next_inst_id = next_inst_id.checked_add(1).ok_or_else(error)?;
                    let first_ref = match analysis.slots[members[0].1 as usize].kind {
                        SlotKind::Address { referent_reg, .. } => referent_reg,
                        SlotKind::WholeValue => continue,
                    };
                    let ref_vreg = contracts
                        .virtual_registers
                        .get(first_ref.0 as usize)
                        .cloned()
                        .ok_or_else(error)?;
                    let r_live = VirtualRegisterId(
                        contracts
                            .virtual_registers
                            .len()
                            .try_into()
                            .map_err(|_| error())?,
                    );
                    contracts.virtual_registers.push(VirtualRegister {
                        id: r_live,
                        scalar_type: ScalarType::Integer(
                            IntegerType::address(64).map_err(|_| error())?,
                        ),
                        class: ref_vreg.class,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: addr_id,
                            operand: 0,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    });
                    inserted_entry_insts.push(
                        crate::instruction_selection::selection::constraints::instruction(
                            addr_id,
                            SelectedInstructionKind::FrameAddress {
                                slot: FrameStorageSlotId::Local(local_slot),
                                byte_offset: 0,
                            },
                            frame_addr_key,
                            &[r_live],
                            SelectedInstructionProvenance::default(),
                            catalog,
                        )?,
                    );
                    inserted_accesses.push(SelectedMemoryAccess {
                        instruction: addr_id,
                        origin: SelectedMemoryAccessOrigin::Block(entry_source_block),
                        place,
                        byte_offset: 0,
                        byte_count: byte_count.max(1),
                        role: SelectedMemoryAccessRole::AddressLocal { slot: local_slot },
                    });
                    entry_local_addr_reg.insert_if_absent(local_slot, r_live);
                    r_live
                }
            }
        };

        for &(_, member_idx) in members {
            let slot = &analysis.slots[member_idx as usize];
            if let SlotKind::Address {
                addr_inst,
                load_inst,
                referent_reg,
            } = slot.kind
            {
                if let Some(entry) = reg_substitutions.get_mut(referent_reg.0 as usize) {
                    *entry = Some(live_reg);
                }
                promoted_slot_ids.push(slot.slot_id);
                promoted_instructions.push(addr_inst);
                promoted_instructions.push(load_inst);
            }
        }
    }

    if promoted_slot_ids.is_empty() {
        return Ok(());
    }
    promoted_slot_ids.sort_unstable();
    promoted_slot_ids.dedup();

    contracts
        .local_storage_slots
        .retain(|slot| promoted_slot_ids.binary_search(&slot.id).is_err());
    contracts.memory_accesses.extend(inserted_accesses);

    if !inserted_entry_insts.is_empty() {
        let entry_block = &mut function.blocks[analysis.entry_idx];
        let mut new_insts = inserted_entry_insts;
        new_insts.append(&mut entry_block.instructions);
        entry_block.instructions = new_insts;
    }

    // Rewrite every use of promoted referent registers and mark incoming bindings Unused.
    let max_promoted_id = promoted_instructions
        .iter()
        .map(|id| id.0 as usize + 1)
        .max()
        .unwrap_or(0);
    let mut promoted_inst_set = vec![false; max_promoted_id];
    for &id in promoted_instructions.iter() {
        promoted_inst_set[id.0 as usize] = true;
    }
    let subst = |reg: &mut VirtualRegisterId| {
        if let Some(replacement) = reg_substitutions.get(reg.0 as usize).copied().flatten() {
            *reg = replacement;
        }
    };

    for block in function.blocks.iter_mut() {
        for inst in block.instructions.iter_mut() {
            if promoted_inst_set
                .get(inst.id.0 as usize)
                .copied()
                .unwrap_or(false)
            {
                continue;
            }
            for op in &mut inst.operands {
                if op.access == RegisterOperandAccess::Use {
                    subst(&mut op.virtual_register);
                }
            }
        }
        for op in &mut terminator_instruction_mut(&mut block.terminator).operands {
            if op.access == RegisterOperandAccess::Use {
                subst(&mut op.virtual_register);
            }
        }
        for successor in terminator_successors_mut(&mut block.terminator) {
            for binding in &mut successor.bindings {
                if let SelectedValueTransport::Registers { argument, .. } = &mut binding.transport {
                    subst(argument);
                }
            }
            for binding in &mut successor.structural_bindings {
                let writes_promoted = match binding.transport {
                    SelectedStructuralTransport::Address { destination, .. }
                    | SelectedStructuralTransport::WholeValue { destination, .. }
                    | SelectedStructuralTransport::ScalarReference { destination, .. } => {
                        promoted_slot_ids.binary_search(&destination).is_ok()
                    }
                    SelectedStructuralTransport::Unused => false,
                };
                if writes_promoted {
                    binding.transport = SelectedStructuralTransport::Unused;
                    continue;
                }
                match &mut binding.transport {
                    SelectedStructuralTransport::WholeValue { argument, .. } => subst(argument),
                    SelectedStructuralTransport::Address {
                        base: SelectedAddressBase::Register(register),
                        ..
                    }
                    | SelectedStructuralTransport::ScalarReference {
                        base: SelectedAddressBase::Register(register),
                        ..
                    } => subst(register),
                    SelectedStructuralTransport::Unused
                    | SelectedStructuralTransport::ScalarReference { .. }
                    | SelectedStructuralTransport::Address { .. } => {}
                }
            }
            if let Some(case) = &mut successor.structural_case {
                if let SelectedCaseDispatchSource::Borrowed { pointer, .. } = &mut case.source {
                    subst(pointer);
                }
                for payload in &mut case.payloads {
                    if let SelectedCasePayloadTransport::Registers { argument, .. } =
                        &mut payload.transport
                    {
                        subst(argument);
                    }
                }
            }
        }
    }

    Ok(())
}

/// Clears self-copy `WholeValue` and self-store `Address` bindings onto a shared
/// slot when no other binding on the same edge writes a different source to it.
fn clear_noop_edge_bindings(
    function: &mut SelectedFunction,
    edges_with_work: &[semantic_vocabulary::EdgeId],
) {
    let mut has_whole_value_candidate = false;
    let mut has_address_candidate = false;
    for block in &function.blocks {
        for successor in crate::instruction_selection::selection::transport::TerminatorSuccessors::from_terminator(&block.terminator) {
            for binding in &successor.structural_bindings {
                match binding.transport {
                    SelectedStructuralTransport::WholeValue {
                        source_byte_offset: 0,
                        ..
                    } => has_whole_value_candidate = true,
                    SelectedStructuralTransport::Address {
                        base: SelectedAddressBase::Register(_),
                        byte_offset: 0,
                        ..
                    } => has_address_candidate = true,
                    SelectedStructuralTransport::Unused
                    | SelectedStructuralTransport::ScalarReference { .. }
                    | SelectedStructuralTransport::WholeValue { .. }
                    | SelectedStructuralTransport::Address { .. } => {}
                }
            }
            if has_whole_value_candidate && has_address_candidate {
                break;
            }
        }
        if has_whole_value_candidate && has_address_candidate {
            break;
        }
    }
    if !has_whole_value_candidate && !has_address_candidate {
        return;
    }

    let addresses = WholeSlotAddresses::new(function);
    if !addresses.has_any {
        return;
    }
    let loaded_ptrs = if has_address_candidate {
        LoadedPointerSlots::new(function, &addresses)
    } else {
        LoadedPointerSlots(Vec::new())
    };
    let registers = &function.contracts.virtual_registers;
    let mut overwritten_slots: Vec<LocalStorageSlotId> = Vec::new();
    let mut is_noop: Vec<bool> = Vec::new();

    for block in function.blocks.iter_mut() {
        for successor in terminator_successors_mut(&mut block.terminator) {
            if successor.structural_bindings.is_empty() {
                continue;
            }
            if successor_edge_has_work(successor.psi_edge, edges_with_work) {
                continue;
            }
            // Collect slots that any non-noop binding on this edge writes.
            overwritten_slots.clear();
            is_noop.clear();
            is_noop.resize(successor.structural_bindings.len(), false);
            let mut any_noop = false;
            for (idx, binding) in successor.structural_bindings.iter().enumerate() {
                match binding.transport {
                    SelectedStructuralTransport::WholeValue {
                        argument,
                        source_byte_offset: 0,
                        destination,
                        ..
                    } if addresses.of_regs(registers, argument) == Some(destination) => {
                        is_noop[idx] = true;
                        any_noop = true;
                    }
                    SelectedStructuralTransport::Address {
                        base: SelectedAddressBase::Register(ptr),
                        byte_offset: 0,
                        destination,
                        ..
                    } if loaded_ptrs.of_regs(registers, ptr) == Some(destination) => {
                        is_noop[idx] = true;
                        any_noop = true;
                    }
                    SelectedStructuralTransport::WholeValue { destination, .. }
                    | SelectedStructuralTransport::Address { destination, .. }
                    | SelectedStructuralTransport::ScalarReference { destination, .. } => {
                        overwritten_slots.push(destination);
                    }
                    SelectedStructuralTransport::Unused => {}
                }
            }
            if !any_noop {
                continue;
            }
            for (idx, binding) in successor.structural_bindings.iter_mut().enumerate() {
                if !is_noop[idx] {
                    continue;
                }
                let dst = match binding.transport {
                    SelectedStructuralTransport::WholeValue { destination, .. }
                    | SelectedStructuralTransport::Address { destination, .. } => destination,
                    SelectedStructuralTransport::Unused
                    | SelectedStructuralTransport::ScalarReference { .. } => continue,
                };
                if !overwritten_slots.contains(&dst) {
                    binding.transport = SelectedStructuralTransport::Unused;
                }
            }
        }
    }
}

const REG_FLAG_DEF_IN_ENTRY: u8 = 1 << 0;
const REG_FLAG_FIXED_DEF: u8 = 1 << 1;
const REG_FLAG_USE_DEF: u8 = 1 << 2;

struct RegisterUsageStats {
    defs: Vec<u32>,
    uses: Vec<u32>,
    flags: Vec<u8>,
}

impl RegisterUsageStats {
    fn record_op(&mut self, op: &selected_instructions::SelectedOperand, in_entry: bool) {
        let idx = op.virtual_register.0 as usize;
        if idx >= self.defs.len() {
            return;
        }
        match op.access {
            RegisterOperandAccess::Use => {
                self.uses[idx] = self.uses[idx].saturating_add(1);
            }
            RegisterOperandAccess::Def => {
                self.defs[idx] = self.defs[idx].saturating_add(1);
                let mut mask = 0u8;
                if in_entry {
                    mask |= REG_FLAG_DEF_IN_ENTRY;
                }
                if op.fixed_view.is_some() {
                    mask |= REG_FLAG_FIXED_DEF;
                }
                self.flags[idx] |= mask;
            }
            RegisterOperandAccess::UseDef => {
                self.defs[idx] = self.defs[idx].saturating_add(1);
                self.uses[idx] = self.uses[idx].saturating_add(1);
                let mut mask = REG_FLAG_USE_DEF;
                if op.fixed_view.is_some() {
                    mask |= REG_FLAG_FIXED_DEF;
                }
                self.flags[idx] |= mask;
            }
        }
    }

    fn new(function: &SelectedFunction, entry_idx: usize) -> Self {
        let n = function.virtual_registers.len();
        let mut stats = Self {
            defs: vec![0u32; n],
            uses: vec![0u32; n],
            flags: vec![0u8; n],
        };

        for (b_idx, block) in function.blocks.iter().enumerate() {
            let in_entry = b_idx == entry_idx;
            for inst in &block.instructions {
                for op in &inst.operands {
                    stats.record_op(op, in_entry);
                }
            }
            for op in &terminator_instruction(&block.terminator).operands {
                stats.record_op(op, in_entry);
            }
            for succ in crate::instruction_selection::selection::transport::TerminatorSuccessors::from_terminator(&block.terminator) {
                for binding in &succ.bindings {
                    if let SelectedValueTransport::Registers {
                        argument,
                        parameter,
                    } = binding.transport
                    {
                        if (argument.0 as usize) < n {
                            stats.uses[argument.0 as usize] =
                                stats.uses[argument.0 as usize].saturating_add(1);
                        }
                        if (parameter.0 as usize) < n {
                            stats.defs[parameter.0 as usize] =
                                stats.defs[parameter.0 as usize].saturating_add(1);
                        }
                    }
                }
                for binding in &succ.structural_bindings {
                    match binding.transport {
                        SelectedStructuralTransport::WholeValue { argument, .. }
                            if (argument.0 as usize) < n =>
                        {
                            stats.uses[argument.0 as usize] =
                                stats.uses[argument.0 as usize].saturating_add(1);
                        }
                        SelectedStructuralTransport::Address {
                            base: SelectedAddressBase::Register(reg),
                            ..
                        }
                        | SelectedStructuralTransport::ScalarReference {
                            base: SelectedAddressBase::Register(reg),
                            ..
                        } if (reg.0 as usize) < n => {
                            stats.uses[reg.0 as usize] =
                                stats.uses[reg.0 as usize].saturating_add(1);
                        }
                        SelectedStructuralTransport::Unused
                        | SelectedStructuralTransport::ScalarReference { .. }
                        | SelectedStructuralTransport::WholeValue { .. }
                        | SelectedStructuralTransport::Address { .. } => {}
                    }
                }
                if let Some(case) = &succ.structural_case {
                    if let SelectedCaseDispatchSource::Borrowed { pointer, .. } = case.source
                        && (pointer.0 as usize) < n
                    {
                        stats.uses[pointer.0 as usize] =
                            stats.uses[pointer.0 as usize].saturating_add(1);
                    }
                    for payload in &case.payloads {
                        match payload.transport {
                            SelectedCasePayloadTransport::Registers {
                                argument,
                                parameter,
                            } => {
                                if (argument.0 as usize) < n {
                                    stats.uses[argument.0 as usize] =
                                        stats.uses[argument.0 as usize].saturating_add(1);
                                }
                                if (parameter.0 as usize) < n {
                                    stats.defs[parameter.0 as usize] =
                                        stats.defs[parameter.0 as usize].saturating_add(1);
                                }
                            }
                            SelectedCasePayloadTransport::Unmaterialized { parameter } => {
                                if (parameter.0 as usize) < n {
                                    stats.defs[parameter.0 as usize] =
                                        stats.defs[parameter.0 as usize].saturating_add(1);
                                }
                            }
                            SelectedCasePayloadTransport::Unused => {}
                        }
                    }
                }
            }
        }

        stats
    }

    fn def_count(&self, reg: VirtualRegisterId) -> u32 {
        self.defs.get(reg.0 as usize).copied().unwrap_or(0)
    }

    fn total_uses(&self, reg: VirtualRegisterId) -> u32 {
        self.uses.get(reg.0 as usize).copied().unwrap_or(0)
    }

    fn is_used_as_use_def(&self, reg: VirtualRegisterId) -> bool {
        self.flags
            .get(reg.0 as usize)
            .is_none_or(|&f| (f & REG_FLAG_USE_DEF) != 0)
    }

    fn is_entry_invariant(&self, function: &SelectedFunction, reg: VirtualRegisterId) -> bool {
        let idx = reg.0 as usize;
        let Some(vreg) = function.virtual_registers.get(idx) else {
            return false;
        };
        if self.defs[idx] == 0 {
            return matches!(
                vreg.origin,
                VirtualRegisterOrigin::StructuralParameter { .. }
                    | VirtualRegisterOrigin::EntryParameter { .. }
            );
        }
        self.defs[idx] == 1
            && (self.flags[idx] & (REG_FLAG_DEF_IN_ENTRY | REG_FLAG_FIXED_DEF | REG_FLAG_USE_DEF))
                == REG_FLAG_DEF_IN_ENTRY
    }
}

fn same_register_class(
    function: &SelectedFunction,
    a: VirtualRegisterId,
    b: VirtualRegisterId,
) -> bool {
    let Some(va) = function.virtual_registers.get(a.0 as usize) else {
        return false;
    };
    let Some(vb) = function.virtual_registers.get(b.0 as usize) else {
        return false;
    };
    va.class == vb.class
}

fn local_slots_written_outside_entry(
    function: &SelectedFunction,
    entry_idx: usize,
) -> Vec<LocalStorageSlotId> {
    let max_entry_inst = function
        .blocks
        .get(entry_idx)
        .into_iter()
        .flat_map(|b| b.instructions.iter())
        .map(|inst| inst.id.0 as usize + 1)
        .max()
        .unwrap_or(0);
    let mut entry_insts = vec![false; max_entry_inst];
    if let Some(entry_block) = function.blocks.get(entry_idx) {
        for inst in &entry_block.instructions {
            entry_insts[inst.id.0 as usize] = true;
        }
    }
    let mut written: Vec<LocalStorageSlotId> = Vec::new();
    for (b_idx, block) in function.blocks.iter().enumerate() {
        if b_idx == entry_idx {
            continue;
        }
        for inst in &block.instructions {
            if let SelectedInstructionKind::Store64 {
                slot: FrameStorageSlotId::Local(slot),
                ..
            } = inst.kind
            {
                written.push(slot);
            }
        }
    }
    for access in &function.memory_accesses {
        if entry_insts
            .get(access.instruction.0 as usize)
            .copied()
            .unwrap_or(false)
        {
            continue;
        }
        if let SelectedMemoryAccessRole::WriteLocal { slot } = access.role {
            written.push(slot);
        }
    }
    if !written.is_sorted() {
        written.sort_unstable();
    }
    written.dedup();
    written
}

fn is_whole_value_invariant_source(
    function: &SelectedFunction,
    reg: VirtualRegisterId,
    access: StructuralAccess,
    addresses: &WholeSlotAddresses,
    reg_stats: &RegisterUsageStats,
    written_outside_entry: &[LocalStorageSlotId],
) -> bool {
    // Only borrowed views (whose descriptor bytes are immutable after establishment)
    // qualify as function-invariant WholeValue sources without dominance checking.
    if !matches!(
        access,
        StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow
    ) {
        return false;
    }
    if !reg_stats.is_entry_invariant(function, reg) {
        return false;
    }
    if let Some(local_slot) = addresses.of(function, reg) {
        return !matches!(
            local_slot,
            LocalStorageSlotId::StructuralBlockParameter { .. }
        ) && written_outside_entry.binary_search(&local_slot).is_err();
    }
    let Some(vreg) = function.virtual_registers.get(reg.0 as usize) else {
        return false;
    };
    matches!(
        vreg.origin,
        VirtualRegisterOrigin::StructuralParameter { .. }
            | VirtualRegisterOrigin::AbiTransport { .. }
    )
}

struct Dominators {
    dom_tin: Vec<u32>, // Euler-tour entry timestamps on the dominator tree; 0 marks unreachable blocks.
    dom_tout: Vec<u32>, // Euler-tour exit timestamps; `a` dominates `b` iff `tin[a] <= tin[b]` and `tout[b] <= tout[a]`.
}

impl Dominators {
    fn dominates(&self, dominator: usize, node: usize) -> bool {
        if dominator >= self.dom_tin.len() || node >= self.dom_tin.len() {
            return false;
        }
        let dom_in = self.dom_tin[dominator];
        let node_in = self.dom_tin[node];
        dom_in != 0
            && node_in != 0
            && dom_in <= node_in
            && self.dom_tout[node] <= self.dom_tout[dominator]
    }
}

fn compute_dominators_from_csr(
    block_count: usize,
    entry_idx: usize,
    succ_offsets: &[u32],
    succ_targets: &[u32],
    pred_offsets: &[u32],
    pred_targets: &[u32],
) -> Dominators {
    const NONE_BLOCK: u32 = u32::MAX;
    if block_count == 0 || entry_idx >= block_count || block_count >= NONE_BLOCK as usize {
        return Dominators {
            dom_tin: vec![0u32; block_count],
            dom_tout: vec![0u32; block_count],
        };
    }

    // Iterative postorder DFS from entry to build RPO without deep recursion.
    let mut visited = vec![false; block_count];
    let mut postorder: Vec<u32> = Vec::with_capacity(block_count);
    let mut dfs_stack: Vec<(u32, u32)> = Vec::with_capacity(block_count.min(64));
    visited[entry_idx] = true;
    dfs_stack.push((entry_idx as u32, 0));
    while let Some((node_u32, next_edge)) = dfs_stack.pop() {
        let node = node_u32 as usize;
        let succ_start = succ_offsets[node];
        let succ_end = succ_offsets[node + 1];
        let edge_pos = succ_start + next_edge;
        if edge_pos < succ_end {
            dfs_stack.push((node_u32, next_edge + 1));
            let target_u32 = succ_targets[edge_pos as usize];
            let target = target_u32 as usize;
            if !visited[target] {
                visited[target] = true;
                dfs_stack.push((target_u32, 0));
            }
        } else {
            postorder.push(node_u32);
        }
    }
    postorder.reverse();
    let rpo = postorder;
    if rpo.len() <= 1 {
        let mut dom_tin = vec![0u32; block_count];
        let mut dom_tout = vec![0u32; block_count];
        dom_tin[entry_idx] = 1;
        dom_tout[entry_idx] = 1;
        return Dominators { dom_tin, dom_tout };
    }

    let mut rpo_num = vec![NONE_BLOCK; block_count];
    for (order, &node) in rpo.iter().enumerate() {
        rpo_num[node as usize] = order as u32;
    }

    // Cooper-Harvey-Kennedy iterative immediate dominators in O(B) space.
    let mut idom = vec![NONE_BLOCK; block_count];
    idom[entry_idx] = entry_idx as u32;
    let intersect = |mut a: u32, mut b: u32, idom: &[u32]| -> u32 {
        while a != b {
            while rpo_num[a as usize] > rpo_num[b as usize] {
                a = idom[a as usize];
            }
            while rpo_num[b as usize] > rpo_num[a as usize] {
                b = idom[b as usize];
            }
        }
        a
    };
    let mut changed = true;
    while changed {
        changed = false;
        for &block_u32 in rpo.iter().skip(1) {
            let block = block_u32 as usize;
            let mut new_idom = NONE_BLOCK;
            let p_start = pred_offsets[block] as usize;
            let p_end = pred_offsets[block + 1] as usize;
            for &pred in &pred_targets[p_start..p_end] {
                if idom[pred as usize] != NONE_BLOCK {
                    new_idom = if new_idom == NONE_BLOCK {
                        pred
                    } else {
                        intersect(pred, new_idom, &idom)
                    };
                }
            }
            if new_idom != NONE_BLOCK && idom[block] != new_idom {
                idom[block] = new_idom;
                changed = true;
            }
        }
    }

    // Build flat CSR dominator-tree children and compute Euler-tour intervals for O(1) queries.
    let mut child_counts = vec![0u32; block_count];
    for (block_index, &dom) in idom.iter().enumerate() {
        if block_index != entry_idx && dom != NONE_BLOCK {
            child_counts[dom as usize] += 1;
        }
    }
    let mut child_offsets = vec![0u32; block_count + 1];
    for block_index in 0..block_count {
        child_offsets[block_index + 1] = child_offsets[block_index] + child_counts[block_index];
    }
    child_counts.copy_from_slice(&child_offsets[..block_count]);
    let mut child_targets = vec![0u32; child_offsets[block_count] as usize];
    for (block_index, &dom) in idom.iter().enumerate() {
        if block_index != entry_idx && dom != NONE_BLOCK {
            let dom_idx = dom as usize;
            let write_pos = child_counts[dom_idx] as usize;
            child_targets[write_pos] = block_index as u32;
            child_counts[dom_idx] += 1;
        }
    }

    let mut dom_tin = vec![0u32; block_count];
    let mut dom_tout = vec![0u32; block_count];
    let mut timer = 0u32;
    dfs_stack.clear();
    dfs_stack.push((entry_idx as u32, 0));
    while let Some((node_u32, next_child)) = dfs_stack.pop() {
        let node = node_u32 as usize;
        if next_child == 0 {
            timer += 1;
            dom_tin[node] = timer;
        }
        let child_start = child_offsets[node];
        let child_end = child_offsets[node + 1];
        let child_pos = child_start + next_child;
        if child_pos < child_end {
            dfs_stack.push((node_u32, next_child + 1));
            dfs_stack.push((child_targets[child_pos as usize], 0));
        } else {
            dom_tout[node] = timer;
        }
    }

    Dominators { dom_tin, dom_tout }
}

fn compute_dominators(function: &SelectedFunction) -> Dominators {
    const NONE_BLOCK: u32 = u32::MAX;
    let n = function.blocks.len();
    if n == 0 || n >= NONE_BLOCK as usize {
        return Dominators {
            dom_tin: Vec::new(),
            dom_tout: Vec::new(),
        };
    }
    let max_id = function
        .blocks
        .iter()
        .map(|b| b.id.0 as usize + 1)
        .max()
        .unwrap_or(0);
    let mut id_to_idx: Vec<u32> = vec![NONE_BLOCK; max_id];
    for (idx, block) in function.blocks.iter().enumerate() {
        id_to_idx[block.id.0 as usize] = idx as u32;
    }
    let entry_idx_u32 = id_to_idx
        .get(function.entry_block.0 as usize)
        .copied()
        .unwrap_or(NONE_BLOCK);
    let entry_idx = if entry_idx_u32 == NONE_BLOCK {
        0
    } else {
        entry_idx_u32 as usize
    };

    // Build flat u32 CSR successor and predecessor lists (4 flat Vecs instead of 2 * N Vecs).
    let mut succ_offsets: Vec<u32> = Vec::with_capacity(n + 1);
    let mut succ_targets: Vec<u32> = Vec::with_capacity(n.saturating_mul(2));
    let mut pred_counts = vec![0u32; n];
    for block in &function.blocks {
        let Ok(offset) = u32::try_from(succ_targets.len()) else {
            return Dominators {
                dom_tin: Vec::new(),
                dom_tout: Vec::new(),
            };
        };
        succ_offsets.push(offset);
        for succ in crate::instruction_selection::selection::transport::TerminatorSuccessors::from_terminator(&block.terminator) {
            let dst_u32 = id_to_idx
                .get(succ.block.0 as usize)
                .copied()
                .unwrap_or(NONE_BLOCK);
            if dst_u32 != NONE_BLOCK {
                succ_targets.push(dst_u32);
                pred_counts[dst_u32 as usize] += 1;
            }
        }
    }
    let Ok(total_edges) = u32::try_from(succ_targets.len()) else {
        return Dominators {
            dom_tin: Vec::new(),
            dom_tout: Vec::new(),
        };
    };
    succ_offsets.push(total_edges);

    let mut pred_offsets: Vec<u32> = Vec::with_capacity(n + 1);
    let mut running_edges = 0u32;
    for &count in &pred_counts {
        pred_offsets.push(running_edges);
        running_edges += count;
    }
    pred_offsets.push(running_edges);
    let mut pred_targets = vec![0u32; running_edges as usize];
    pred_counts.copy_from_slice(&pred_offsets[..n]);
    for src in 0..n {
        let start = succ_offsets[src] as usize;
        let end = succ_offsets[src + 1] as usize;
        for &dst_u32 in &succ_targets[start..end] {
            let dst = dst_u32 as usize;
            let cursor = pred_counts[dst] as usize;
            pred_targets[cursor] = src as u32;
            pred_counts[dst] += 1;
        }
    }

    compute_dominators_from_csr(
        n,
        entry_idx,
        &succ_offsets,
        &succ_targets,
        &pred_offsets,
        &pred_targets,
    )
}

fn pending_edge_instructions(
    edge_work: &[EdgeWork],
) -> impl Iterator<Item = &selected_instructions::SelectedInstruction> {
    edge_work
        .iter()
        .flat_map(|work| work.preparation.iter().chain(&work.cleanup))
}

/// Dissolves each owned copy whose source parameter and result are never
/// written: the result moves into the parameter's slot, and its loads and
/// stores are left for `drop_copies`.
fn dissolve(
    function: &mut SelectedFunction,
    copies: &[OwnedCopy],
    reg_stats: &RegisterUsageStats,
    edge_work: &[EdgeWork],
) -> Dissolved {
    if copies.is_empty() {
        return Dissolved::default();
    }
    let mut renames: Vec<(LocalStorageSlotId, LocalStorageSlotId)> = Vec::new();
    let mut dissolved = Dissolved::default();
    // Nothing renames a slot until the loop ends, so one table serves it.
    let addresses = WholeSlotAddresses::new(function);
    let block_parameter_lookup = BlockParameterDeclarationIndex::new(function);
    let local_slot_sizes = LocalSlotByteSizeLookup::new(&function.local_storage_slots);
    // Edge preparation and cleanup are still detached at this point. Slot
    // renaming cannot reach their frame references or derived addresses.
    let mut pending_slots = Vec::new();
    for row in pending_edge_instructions(edge_work) {
        if let SelectedInstructionKind::FrameAddress {
            slot: FrameStorageSlotId::Local(slot),
            ..
        }
        | SelectedInstructionKind::Store64 {
            slot: FrameStorageSlotId::Local(slot),
            ..
        } = row.kind
        {
            pending_slots.push(slot);
        }
        pending_slots.extend(
            row.vreg_uses()
                .filter_map(|register| addresses.of(function, register)),
        );
    }
    pending_slots.sort_unstable();
    pending_slots.dedup();
    for copy in copies {
        let Some(
            from @ LocalStorageSlotId::StructuralBlockParameter {
                block,
                place: from_place,
            },
        ) = addresses.of(function, copy.source)
        else {
            continue;
        };
        let owned = block_parameter_lookup
            .find(block, from_place)
            .is_some_and(|row| row.access == StructuralAccess::Owned);
        let Some(byte_size) = local_slot_sizes.byte_size(from) else {
            continue;
        };
        if !owned
            || Some(byte_size) != local_slot_sizes.byte_size(copy.slot)
            || pending_slots.binary_search(&copy.slot).is_ok()
            || pending_slots.binary_search(&from).is_ok()
            || !copying_only(function, copy, byte_size, &addresses, reg_stats)
            || !copy_unwritten(function, copy, &addresses)
            || !unwritten(
                function,
                from,
                from_place,
                StructuralAccess::Owned,
                &dissolved.operations,
            )
        {
            continue;
        }
        renames.push((copy.slot, from));
        dissolved.instructions.push(copy.instructions.clone());
        dissolved.operations.push(copy.operation);
    }
    rename(function, &renames);
    dissolved
}

/// `leaf_copy::copy` records only the fresh instructions emitted by one
/// whole-parameter transfer. They must still form one complete sequence in
/// the block. A missing instruction may have moved into separate edge work.
fn copying_only(
    function: &SelectedFunction,
    copy: &OwnedCopy,
    byte_size: u32,
    addresses: &WholeSlotAddresses,
    reg_stats: &RegisterUsageStats,
) -> bool {
    let range = &copy.instructions;
    if range.is_empty() {
        return false;
    }
    let Some(rows) = function.blocks.iter().find_map(|block| {
        let start = block
            .instructions
            .iter()
            .position(|row| row.id.0 == range.start)?;
        block.instructions[start..].get(..range.len())
    }) else {
        return false;
    };
    if !rows.iter().map(|row| row.id.0).eq(range.clone()) {
        return false;
    }
    // byte_copy::bulk emits a fresh count register followed immediately by
    // its only use. The count, source and destination must describe this
    // exact copy before either instruction can disappear.
    if let [count, transfer] = rows
        && let SelectedInstructionKind::MaterializeI64 {
            value: IntegerValue::Unsigned(extent),
        } = count.kind
        && let [definition] = count.operands.as_slice()
        && let [source, destination, length, _, _] = transfer.operands.as_slice()
    {
        return matches!(transfer.kind, SelectedInstructionKind::CopyBytes)
            && extent == u128::from(byte_size)
            && definition.access == RegisterOperandAccess::Def
            && length.access == RegisterOperandAccess::Use
            && definition.virtual_register == length.virtual_register
            && reg_stats.def_count(length.virtual_register) == 1
            && reg_stats.total_uses(length.virtual_register) == 1
            && source.virtual_register == copy.source
            && addresses.of(function, destination.virtual_register) == Some(copy.slot);
    }
    rows.iter().all(|row| {
        matches!(
            row.kind,
            SelectedInstructionKind::Load64 { .. }
                | SelectedInstructionKind::Load32 { .. }
                | SelectedInstructionKind::Load16 { .. }
                | SelectedInstructionKind::Load8 { .. }
                | SelectedInstructionKind::Store { .. }
                | SelectedInstructionKind::PackedLoad128 { .. }
                | SelectedInstructionKind::PackedStore128 { .. }
                | SelectedInstructionKind::PackedLoad256 { .. }
                | SelectedInstructionKind::PackedStore256 { .. }
                | SelectedInstructionKind::PackedLoad512 { .. }
                | SelectedInstructionKind::PackedStore512 { .. }
                | SelectedInstructionKind::AddressOffset { .. }
        )
    })
}

/// Only the copy writes its slot or place, and only the copy and edges take
/// the slot's address.
fn copy_unwritten(
    function: &SelectedFunction,
    copy: &OwnedCopy,
    addresses: &WholeSlotAddresses,
) -> bool {
    let slot = copy.slot;
    let own = SelectedMemoryAccessOrigin::Operation(copy.operation);
    // A cached frame address can escape to a call without a second
    // AddressLocal. Only the transfer itself may use that address directly.
    // Whole-value edge bindings are separate from instruction operands.
    let exposed = function.instructions_and_terminators().any(|row| {
        matches!(row.kind,
            SelectedInstructionKind::Store64 { slot: FrameStorageSlotId::Local(local), .. }
                if local == slot)
            || (!copy.instructions.contains(&row.id.0)
                && row
                    .vreg_uses()
                    .any(|register| addresses.of(function, register) == Some(slot)))
    });
    let dispatched = function.blocks.iter().any(|row| {
        crate::instruction_selection::selection::transport::TerminatorSuccessors::from_terminator(
            &row.terminator,
        )
        .iter()
        .any(|successor| {
            successor
                .structural_case
                .as_ref()
                .is_some_and(|case| match case.source {
                    SelectedCaseDispatchSource::Local { slot: local } => local == slot,
                    SelectedCaseDispatchSource::Borrowed { pointer, .. } => {
                        addresses.of(function, pointer) == Some(slot)
                    }
                })
                || successor.structural_bindings.iter().any(|binding| {
                    let base = match binding.transport {
                        SelectedStructuralTransport::Address { base, .. }
                        | SelectedStructuralTransport::ScalarReference { base, .. } => base,
                        SelectedStructuralTransport::Unused
                        | SelectedStructuralTransport::WholeValue { .. } => return false,
                    };
                    match base {
                        SelectedAddressBase::Local(local) => local == slot,
                        SelectedAddressBase::Register(register) => {
                            addresses.of(function, register) == Some(slot)
                        }
                    }
                })
        })
    });
    !exposed
        && !dispatched
        && function
            .memory_accesses
            .iter()
            .all(|access| match access.role {
                SelectedMemoryAccessRole::AddressLocal { slot: local }
                | SelectedMemoryAccessRole::ReadLocal { slot: local }
                    if local == slot =>
                {
                    access.origin == own
                        || matches!(access.origin, SelectedMemoryAccessOrigin::Edge(_))
                }
                SelectedMemoryAccessRole::WriteLocal { slot: local } => local != slot,
                SelectedMemoryAccessRole::WritePlace
                | SelectedMemoryAccessRole::WriteIndexedPrimitive { .. }
                | SelectedMemoryAccessRole::WriteIndexedStructural { .. }
                | SelectedMemoryAccessRole::WriteByteSpan { .. }
                | SelectedMemoryAccessRole::WriteByteSequence { .. }
                | SelectedMemoryAccessRole::WriteElementView { .. }
                | SelectedMemoryAccessRole::WriteBacking
                | SelectedMemoryAccessRole::WriteBackingSpan => {
                    access.place != copy.place || copy.instructions.contains(&access.instruction.0)
                }
                SelectedMemoryAccessRole::ReadReturnedView { .. }
                | SelectedMemoryAccessRole::ReadByteSpan { .. }
                | SelectedMemoryAccessRole::ReadByteSequence { .. }
                | SelectedMemoryAccessRole::ReadMeasuredSpan { .. }
                | SelectedMemoryAccessRole::ReadIndexedPrimitive { .. }
                | SelectedMemoryAccessRole::ReadElementView { .. }
                | SelectedMemoryAccessRole::ReadPlace
                | SelectedMemoryAccessRole::ReadBacking
                | SelectedMemoryAccessRole::ReadBackingSpan
                | SelectedMemoryAccessRole::ReadLocal { .. }
                | SelectedMemoryAccessRole::AddressLocal { .. }
                | SelectedMemoryAccessRole::WriteOutgoing { .. }
                | SelectedMemoryAccessRole::AddressOutgoing { .. } => true,
            })
}

fn rename(function: &mut SelectedFunction, shared: &[(LocalStorageSlotId, LocalStorageSlotId)]) {
    if shared.is_empty() {
        return;
    }
    let sorted_shared: Vec<(LocalStorageSlotId, LocalStorageSlotId)> = if shared.len() > 8 {
        let mut sorted = shared.to_vec();
        sorted.sort_by_key(|(from, _)| *from);
        sorted.dedup_by_key(|(from, _)| *from);
        sorted
    } else {
        Vec::new()
    };
    let lookup_target = |slot: LocalStorageSlotId| -> Option<LocalStorageSlotId> {
        if !sorted_shared.is_empty() {
            sorted_shared
                .binary_search_by_key(&slot, |(from, _)| *from)
                .ok()
                .map(|pos| sorted_shared[pos].1)
        } else {
            shared
                .iter()
                .find(|(from, _)| *from == slot)
                .map(|&(_, to)| to)
        }
    };
    let map = |slot: &mut LocalStorageSlotId| {
        if let Some(to) = lookup_target(*slot) {
            *slot = to;
        }
    };
    let contracts = std::sync::Arc::make_mut(&mut function.contracts);
    contracts
        .local_storage_slots
        .retain(|slot| lookup_target(slot.id).is_none());
    for access in &mut contracts.memory_accesses {
        if let SelectedMemoryAccessRole::ReadLocal { slot }
        | SelectedMemoryAccessRole::WriteLocal { slot }
        | SelectedMemoryAccessRole::AddressLocal { slot } = &mut access.role
        {
            map(slot);
        }
    }
    for block in function.blocks.iter_mut() {
        for instruction in block.instructions.iter_mut() {
            if let SelectedInstructionKind::Store64 {
                slot: FrameStorageSlotId::Local(local),
                ..
            }
            | SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(local),
                ..
            } = &mut instruction.kind
            {
                map(local);
            }
        }
        for successor in terminator_successors_mut(&mut block.terminator) {
            for binding in &mut successor.structural_bindings {
                match &mut binding.transport {
                    SelectedStructuralTransport::Address { destination, .. }
                    | SelectedStructuralTransport::WholeValue { destination, .. }
                    | SelectedStructuralTransport::ScalarReference { destination, .. } => {
                        map(destination)
                    }
                    SelectedStructuralTransport::Unused => {}
                }
            }
        }
    }
}

const SHARED_PARAMETER_LOOKUP_INLINE_THRESHOLD: usize = 16;

struct BlockParameterDeclarationIndex<'a> {
    function: &'a SelectedFunction,
    sorted: Vec<((BlockId, PlaceId), &'a StructuralParameterDeclaration)>,
}

impl<'a> BlockParameterDeclarationIndex<'a> {
    fn new(function: &'a SelectedFunction) -> Self {
        let total_parameters: usize = function
            .structural_block_parameters
            .iter()
            .map(|(_, rows)| rows.len())
            .sum();
        if total_parameters <= SHARED_PARAMETER_LOOKUP_INLINE_THRESHOLD {
            return Self {
                function,
                sorted: Vec::new(),
            };
        }
        let mut sorted = Vec::with_capacity(total_parameters);
        for (block, rows) in &function.structural_block_parameters {
            for row in rows.iter() {
                sorted.push(((*block, row.place), row));
            }
        }
        // Stable sort preserves first-match semantics if a key appears more than once.
        sorted.sort_by_key(|&(key, _)| key);
        sorted.dedup_by_key(|(key, _)| *key);
        Self { function, sorted }
    }

    fn find(&self, block: BlockId, place: PlaceId) -> Option<&'a StructuralParameterDeclaration> {
        if self.sorted.is_empty() {
            let (_, rows) = self
                .function
                .structural_block_parameters
                .iter()
                .find(|(owner, _)| *owner == block)?;
            return rows.iter().find(|row| row.place == place);
        }
        self.sorted
            .binary_search_by_key(&(block, place), |&(key, _)| key)
            .ok()
            .map(|entry_index| self.sorted[entry_index].1)
    }
}

struct LocalSlotByteSizeLookup<'a> {
    slots: &'a [selected_instructions::SelectedLocalStorageSlot],
    sorted: Vec<(LocalStorageSlotId, u32)>,
}

impl<'a> LocalSlotByteSizeLookup<'a> {
    fn new(slots: &'a [selected_instructions::SelectedLocalStorageSlot]) -> Self {
        if slots.len() <= SHARED_PARAMETER_LOOKUP_INLINE_THRESHOLD {
            return Self {
                slots,
                sorted: Vec::new(),
            };
        }
        let mut sorted: Vec<(LocalStorageSlotId, u32)> =
            slots.iter().map(|slot| (slot.id, slot.byte_size)).collect();
        sorted.sort_by_key(|&(slot_id, _)| slot_id);
        sorted.dedup_by_key(|(slot_id, _)| *slot_id);
        Self { slots, sorted }
    }

    fn byte_size(&self, slot_id: LocalStorageSlotId) -> Option<u32> {
        if self.sorted.is_empty() {
            return self
                .slots
                .iter()
                .find(|slot| slot.id == slot_id)
                .map(|slot| slot.byte_size);
        }
        self.sorted
            .binary_search_by_key(&slot_id, |&(existing_id, _)| existing_id)
            .ok()
            .map(|entry_index| self.sorted[entry_index].1)
    }
}

/// The local slot each instruction addresses at offset 0 when it is a
/// `FrameAddress`, indexed by instruction id. Sharing asks this for every copy
/// source and every edge binding, so it reads one table per pass instead of
/// scanning the function for each pointer's defining instruction.
struct WholeSlotAddresses {
    slots: Vec<Option<LocalStorageSlotId>>,
    has_any: bool,
}

impl WholeSlotAddresses {
    fn new(function: &SelectedFunction) -> Self {
        let length = function
            .instructions_and_terminators()
            .map(|row| row.id.0 as usize + 1)
            .max()
            .unwrap_or(0);
        let mut slots = vec![None; length];
        let mut defined = vec![false; length];
        let mut has_any = false;
        for row in function.instructions_and_terminators() {
            // The first instruction in block order with an id is its definition.
            if std::mem::replace(&mut defined[row.id.0 as usize], true) {
                continue;
            }
            if let SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot),
                byte_offset: 0,
            } = row.kind
            {
                slots[row.id.0 as usize] = Some(slot);
                has_any = true;
            }
        }
        Self { slots, has_any }
    }

    /// The local slot `pointer` addresses at offset 0, through the
    /// `FrameAddress` that defines it.
    fn of(
        &self,
        function: &SelectedFunction,
        pointer: VirtualRegisterId,
    ) -> Option<LocalStorageSlotId> {
        self.of_regs(&function.virtual_registers, pointer)
    }

    fn of_regs(
        &self,
        registers: &[VirtualRegister],
        pointer: VirtualRegisterId,
    ) -> Option<LocalStorageSlotId> {
        if !self.has_any {
            return None;
        }
        let (VirtualRegisterOrigin::InstructionResult { instruction, .. }
        | VirtualRegisterOrigin::AbiTransport { instruction, .. }) =
            registers.get(pointer.0 as usize)?.origin
        else {
            return None;
        };
        self.slots.get(instruction.0 as usize).copied().flatten()
    }
}

/// Maps a register defined by `Load64(0, FrameAddress(Local(slot), 0))` back to `slot`.
struct LoadedPointerSlots(Vec<Option<LocalStorageSlotId>>);

impl LoadedPointerSlots {
    fn new(function: &SelectedFunction, addresses: &WholeSlotAddresses) -> Self {
        if !addresses.has_any {
            return Self(Vec::new());
        }
        let length = function
            .instructions_and_terminators()
            .map(|row| row.id.0 as usize + 1)
            .max()
            .unwrap_or(0);
        let mut slots = vec![None; length];
        let mut defined = vec![false; length];
        for row in function.instructions_and_terminators() {
            if std::mem::replace(&mut defined[row.id.0 as usize], true) {
                continue;
            }
            if let SelectedInstructionKind::Load64 { byte_offset: 0 } = row.kind
                && row.operands.len() == 2
                && row.operands[0].access == RegisterOperandAccess::Use
                && let Some(slot) = addresses.of(function, row.operands[0].virtual_register)
            {
                slots[row.id.0 as usize] = Some(slot);
            }
        }
        Self(slots)
    }

    fn of_regs(
        &self,
        registers: &[VirtualRegister],
        pointer: VirtualRegisterId,
    ) -> Option<LocalStorageSlotId> {
        let (VirtualRegisterOrigin::InstructionResult { instruction, .. }
        | VirtualRegisterOrigin::AbiTransport { instruction, .. }) =
            registers.get(pointer.0 as usize)?.origin
        else {
            return None;
        };
        self.0.get(instruction.0 as usize).copied().flatten()
    }
}

struct SlotWriteSummary {
    disallowed_slots: Vec<LocalStorageSlotId>,
    written_places: Vec<PlaceId>,
}

impl SlotWriteSummary {
    fn new(function: &SelectedFunction, dissolved: &[OperationId]) -> Self {
        let mut disallowed_slots: Vec<LocalStorageSlotId> = Vec::new();
        let mut written_places: Vec<PlaceId> = Vec::new();
        for row in function.instructions_and_terminators() {
            if let SelectedInstructionKind::Store64 {
                slot: FrameStorageSlotId::Local(local),
                ..
            } = row.kind
            {
                disallowed_slots.push(local);
            }
        }
        for access in &function.memory_accesses {
            match access.role {
                SelectedMemoryAccessRole::AddressLocal { slot: local }
                | SelectedMemoryAccessRole::ReadLocal { slot: local } => {
                    if let LocalStorageSlotId::StructuralBlockParameter { block, .. } = local {
                        let allowed = access.origin == SelectedMemoryAccessOrigin::Block(block)
                            || matches!(
                                access.origin,
                                SelectedMemoryAccessOrigin::Operation(operation)
                                    if dissolved.contains(&operation)
                            );
                        if !allowed {
                            disallowed_slots.push(local);
                        }
                    }
                }
                SelectedMemoryAccessRole::WriteLocal { slot: local } => {
                    disallowed_slots.push(local);
                }
                SelectedMemoryAccessRole::WritePlace
                | SelectedMemoryAccessRole::WriteIndexedPrimitive { .. }
                | SelectedMemoryAccessRole::WriteIndexedStructural { .. }
                | SelectedMemoryAccessRole::WriteByteSpan { .. }
                | SelectedMemoryAccessRole::WriteByteSequence { .. }
                | SelectedMemoryAccessRole::WriteElementView { .. }
                | SelectedMemoryAccessRole::WriteBacking
                | SelectedMemoryAccessRole::WriteBackingSpan => {
                    written_places.push(access.place);
                }
                SelectedMemoryAccessRole::ReadReturnedView { .. }
                | SelectedMemoryAccessRole::ReadByteSpan { .. }
                | SelectedMemoryAccessRole::ReadByteSequence { .. }
                | SelectedMemoryAccessRole::ReadMeasuredSpan { .. }
                | SelectedMemoryAccessRole::ReadIndexedPrimitive { .. }
                | SelectedMemoryAccessRole::ReadElementView { .. }
                | SelectedMemoryAccessRole::ReadPlace
                | SelectedMemoryAccessRole::ReadBacking
                | SelectedMemoryAccessRole::ReadBackingSpan
                | SelectedMemoryAccessRole::WriteOutgoing { .. }
                | SelectedMemoryAccessRole::AddressOutgoing { .. } => {}
            }
        }
        if !disallowed_slots.is_sorted() {
            disallowed_slots.sort_unstable();
        }
        disallowed_slots.dedup();
        if !written_places.is_sorted() {
            written_places.sort_unstable();
        }
        written_places.dedup();
        Self {
            disallowed_slots,
            written_places,
        }
    }

    fn is_unwritten(
        &self,
        slot: LocalStorageSlotId,
        place: PlaceId,
        access: StructuralAccess,
    ) -> bool {
        if !matches!(slot, LocalStorageSlotId::StructuralBlockParameter { .. }) {
            return false;
        }
        if self.disallowed_slots.binary_search(&slot).is_ok() {
            return false;
        }
        let descriptor = matches!(
            access,
            StructuralAccess::SharedBorrow
                | StructuralAccess::MutableBorrow
                | StructuralAccess::WriteOnlyBorrow
        );
        descriptor || self.written_places.binary_search(&place).is_err()
    }
}

/// Only the parameter's own block entry, or a dissolved copy now living in
/// the slot, takes the slot's address, nothing stores to it directly, and an
/// owned value's place is never written.
fn unwritten(
    function: &SelectedFunction,
    slot: LocalStorageSlotId,
    place: PlaceId,
    access: StructuralAccess,
    dissolved: &[OperationId],
) -> bool {
    let LocalStorageSlotId::StructuralBlockParameter { block, .. } = slot else {
        return false;
    };
    let descriptor = matches!(
        access,
        StructuralAccess::SharedBorrow
            | StructuralAccess::MutableBorrow
            | StructuralAccess::WriteOnlyBorrow
    );
    let stored = function.instructions_and_terminators().any(|row| {
        matches!(row.kind,
            SelectedInstructionKind::Store64 { slot: FrameStorageSlotId::Local(local), .. }
                if local == slot)
    });
    !stored
        && function
            .memory_accesses
            .iter()
            .all(|access| match access.role {
                SelectedMemoryAccessRole::AddressLocal { slot: local }
                | SelectedMemoryAccessRole::ReadLocal { slot: local }
                    if local == slot =>
                {
                    access.origin == SelectedMemoryAccessOrigin::Block(block)
                        || matches!(access.origin,
                            SelectedMemoryAccessOrigin::Operation(operation)
                                if dissolved.contains(&operation))
                }
                SelectedMemoryAccessRole::WriteLocal { slot: local } => local != slot,
                SelectedMemoryAccessRole::WritePlace
                | SelectedMemoryAccessRole::WriteIndexedPrimitive { .. }
                | SelectedMemoryAccessRole::WriteIndexedStructural { .. }
                | SelectedMemoryAccessRole::WriteByteSpan { .. }
                | SelectedMemoryAccessRole::WriteByteSequence { .. }
                | SelectedMemoryAccessRole::WriteElementView { .. }
                | SelectedMemoryAccessRole::WriteBacking
                | SelectedMemoryAccessRole::WriteBackingSpan => descriptor || access.place != place,
                SelectedMemoryAccessRole::ReadReturnedView { .. }
                | SelectedMemoryAccessRole::ReadByteSpan { .. }
                | SelectedMemoryAccessRole::ReadByteSequence { .. }
                | SelectedMemoryAccessRole::ReadMeasuredSpan { .. }
                | SelectedMemoryAccessRole::ReadIndexedPrimitive { .. }
                | SelectedMemoryAccessRole::ReadElementView { .. }
                | SelectedMemoryAccessRole::ReadPlace
                | SelectedMemoryAccessRole::ReadBacking
                | SelectedMemoryAccessRole::ReadBackingSpan
                | SelectedMemoryAccessRole::ReadLocal { .. }
                | SelectedMemoryAccessRole::AddressLocal { .. }
                | SelectedMemoryAccessRole::WriteOutgoing { .. }
                | SelectedMemoryAccessRole::AddressOutgoing { .. } => true,
            })
}

#[cfg(test)]
mod tests {
    use super::*;
    use selected_instructions::{
        SelectedBlock, SelectedBlockId, SelectedFunctionContracts, SelectedInstruction,
        SelectedLocalStorageSlot, SelectedStructuralBinding, SelectedSuccessor,
        SelectedSuccessorRole, SelectedTerminator,
    };
    use semantic_vocabulary::{EdgeId, MachineId, ValueId};
    use std::sync::Arc;
    use target::NativeTarget;
    use target_vocabulary::TerminalPsiProvenance;

    fn test_env() -> (
        register_environment::ValidatedTargetRegisterEnvironment,
        SelectedConstraintKeys,
        register_model::RegisterClassId,
        register_model::RegisterViewId,
    ) {
        let env =
            register_environment::baseline_target_register_environment(NativeTarget::windows_x64())
                .expect("windows_x64 register environment");
        let constraints = env.selected_keys();
        let gp_class = crate::instruction_selection::selection::constraints::row(
            env.constraints(),
            constraints.copy_i64,
        )
        .expect("copy_i64 row")
        .operands[0]
            .class;
        let entry_view = register_model::RegisterViewId(0);
        (env, constraints, gp_class, entry_view)
    }

    fn ptr_scalar() -> ScalarType {
        ScalarType::Integer(IntegerType::address(64).expect("64-bit address"))
    }

    fn param_decl(
        place: PlaceId,
        structural_type: StructuralTypeId,
        access: StructuralAccess,
    ) -> StructuralParameterDeclaration {
        StructuralParameterDeclaration {
            place,
            position: 0,
            structural_type,
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            access,
            qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
            additional_input_qualifications: Vec::new(),
        }
    }

    fn jump_term(
        id: u32,
        target: SelectedBlockId,
        source_target: BlockId,
        edge: EdgeId,
        structural_bindings: Vec<SelectedStructuralBinding>,
        constraints: &SelectedConstraintKeys,
        catalog: &PreparedRegisterConstraintCatalog,
    ) -> SelectedTerminator {
        SelectedTerminator::Jump {
            instruction: crate::instruction_selection::selection::constraints::instruction(
                SelectedInstructionId(id),
                SelectedInstructionKind::Jump,
                constraints.jump,
                &[],
                SelectedInstructionProvenance::default(),
                catalog,
            )
            .expect("jump"),
            successor: SelectedSuccessor {
                role: SelectedSuccessorRole::Semantic,
                psi_edge: Some(edge),
                block: target,
                source_target,
                bindings: Vec::new(),
                structural_bindings,
                structural_case: None,
                work: Vec::new(),
            },
        }
    }

    fn branch_term(
        id: u32,
        when_nonzero: SelectedSuccessor,
        when_zero: SelectedSuccessor,
        constraints: &SelectedConstraintKeys,
        catalog: &PreparedRegisterConstraintCatalog,
    ) -> SelectedTerminator {
        SelectedTerminator::ConditionalBranch {
            instruction: crate::instruction_selection::selection::constraints::instruction(
                SelectedInstructionId(id),
                SelectedInstructionKind::ConditionalBranchNonZero,
                constraints.conditional_branch,
                &[],
                SelectedInstructionProvenance::default(),
                catalog,
            )
            .expect("branch"),
            when_nonzero,
            when_zero,
        }
    }

    fn ret_void_term(
        id: u32,
        psi_return_edge: EdgeId,
        constraints: &SelectedConstraintKeys,
        catalog: &PreparedRegisterConstraintCatalog,
    ) -> SelectedTerminator {
        SelectedTerminator::Return {
            instruction: crate::instruction_selection::selection::constraints::instruction(
                SelectedInstructionId(id),
                SelectedInstructionKind::ReturnUnit,
                constraints.return_unit,
                &[],
                SelectedInstructionProvenance::default(),
                catalog,
            )
            .expect("return unit"),
            psi_return_edge,
        }
    }

    fn addr_binding(
        parameter: PlaceId,
        arg_place: PlaceId,
        ptr: VirtualRegisterId,
        destination: LocalStorageSlotId,
    ) -> SelectedStructuralBinding {
        SelectedStructuralBinding {
            semantic: operation_operands::values::AbstractStructuralBinding {
                parameter,
                argument: terminal_psi::StructuralArgument::whole(
                    arg_place,
                    StructuralAccess::MutableBorrow,
                ),
            },
            transport: SelectedStructuralTransport::Address {
                base: SelectedAddressBase::Register(ptr),
                byte_offset: 0,
                byte_count: 1024,
                destination,
            },
            source_indices: Vec::new(),
        }
    }

    fn whole_binding(
        parameter: PlaceId,
        arg_place: PlaceId,
        argument: VirtualRegisterId,
        destination: LocalStorageSlotId,
        access: StructuralAccess,
        byte_size: u32,
    ) -> SelectedStructuralBinding {
        SelectedStructuralBinding {
            semantic: operation_operands::values::AbstractStructuralBinding {
                parameter,
                argument: terminal_psi::StructuralArgument::whole(arg_place, access),
            },
            transport: SelectedStructuralTransport::WholeValue {
                argument,
                source_byte_offset: 0,
                destination,
                byte_size,
                alignment: 8,
            },
            source_indices: Vec::new(),
        }
    }

    fn build_cyclic_address_function(
        conflicting_external: bool,
    ) -> (
        SelectedFunction,
        SelectedConstraintKeys,
        register_environment::ValidatedTargetRegisterEnvironment,
        LocalStorageSlotId,
        LocalStorageSlotId,
    ) {
        let (env, constraints, gp_class, entry_view) = test_env();
        let catalog = env.constraints();
        let frame_key = constraints.frame_address.expect("frame_address");
        let load_key = constraints.load64.expect("load64");

        let b0 = BlockId::new(1).unwrap();
        let b1 = BlockId::new(2).unwrap();
        let b2 = BlockId::new(3).unwrap();
        let b3 = BlockId::new(4).unwrap();
        let p_in_a = PlaceId::new(10).unwrap();
        let p_in_b = PlaceId::new(11).unwrap();
        let p1 = PlaceId::new(12).unwrap();
        let p2 = PlaceId::new(13).unwrap();
        let st = StructuralTypeId::new(1).unwrap();
        let s1 = LocalStorageSlotId::StructuralBlockParameter {
            block: b1,
            place: p1,
        };
        let s2 = LocalStorageSlotId::StructuralBlockParameter {
            block: b2,
            place: p2,
        };

        // Virtual registers:
        // 0: r_in_a (entry fixed ABI param)
        // 1: r_cond (entry scalar cond)
        // 2: r_in_b (second entry param, used when conflicting_external)
        // 3: r_addr1 (FrameAddress s1)
        // 4: r_ref1  (Load64 s1)
        // 5: r_use1  (Load64(0, r_ref1))
        // 6: r_addr2 (FrameAddress s2)
        // 7: r_ref2  (Load64 s2)
        // 8: r_use2  (Load64(0, r_ref2))
        let vregs = vec![
            VirtualRegister {
                id: VirtualRegisterId(0),
                scalar_type: ptr_scalar(),
                class: gp_class,
                origin: VirtualRegisterOrigin::StructuralParameter {
                    place: p_in_a,
                    parameter_index: 0,
                },
                definition_site: None,
                entry_fixed_view: Some(entry_view),
            },
            VirtualRegister {
                id: VirtualRegisterId(1),
                scalar_type: ptr_scalar(),
                class: gp_class,
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(1).unwrap(),
                    parameter_index: 1,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(2),
                scalar_type: ptr_scalar(),
                class: gp_class,
                origin: VirtualRegisterOrigin::StructuralParameter {
                    place: p_in_b,
                    parameter_index: 2,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(3),
                scalar_type: ptr_scalar(),
                class: gp_class,
                origin: VirtualRegisterOrigin::AbiTransport {
                    instruction: SelectedInstructionId(1),
                    place: p1,
                    byte_offset: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(4),
                scalar_type: ptr_scalar(),
                class: gp_class,
                origin: VirtualRegisterOrigin::AbiTransport {
                    instruction: SelectedInstructionId(2),
                    place: p1,
                    byte_offset: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(5),
                scalar_type: ptr_scalar(),
                class: gp_class,
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(3),
                    source_value: ValueId::new(2).unwrap(),
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(6),
                scalar_type: ptr_scalar(),
                class: gp_class,
                origin: VirtualRegisterOrigin::AbiTransport {
                    instruction: SelectedInstructionId(5),
                    place: p2,
                    byte_offset: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(7),
                scalar_type: ptr_scalar(),
                class: gp_class,
                origin: VirtualRegisterOrigin::AbiTransport {
                    instruction: SelectedInstructionId(6),
                    place: p2,
                    byte_offset: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(8),
                scalar_type: ptr_scalar(),
                class: gp_class,
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(7),
                    source_value: ValueId::new(3).unwrap(),
                },
                definition_site: None,
                entry_fixed_view: None,
            },
        ];

        let e01 = EdgeId::new(1).unwrap();
        let e02 = EdgeId::new(2).unwrap();
        let e12 = EdgeId::new(3).unwrap();
        let e21 = EdgeId::new(4).unwrap();
        let e23 = EdgeId::new(5).unwrap();
        let e_ret = EdgeId::new(6).unwrap();

        let b0_term = if conflicting_external {
            branch_term(
                0,
                SelectedSuccessor {
                    role: SelectedSuccessorRole::Semantic,
                    psi_edge: Some(e01),
                    block: SelectedBlockId(1),
                    source_target: b1,
                    bindings: Vec::new(),
                    structural_bindings: vec![addr_binding(p1, p_in_a, VirtualRegisterId(0), s1)],
                    structural_case: None,
                    work: Vec::new(),
                },
                SelectedSuccessor {
                    role: SelectedSuccessorRole::Semantic,
                    psi_edge: Some(e02),
                    block: SelectedBlockId(2),
                    source_target: b2,
                    bindings: Vec::new(),
                    structural_bindings: vec![addr_binding(p2, p_in_b, VirtualRegisterId(2), s2)],
                    structural_case: None,
                    work: Vec::new(),
                },
                &constraints,
                catalog,
            )
        } else {
            jump_term(
                0,
                SelectedBlockId(1),
                b1,
                e01,
                vec![addr_binding(p1, p_in_a, VirtualRegisterId(0), s1)],
                &constraints,
                catalog,
            )
        };

        let make_inst = |id, kind, key, regs: &[VirtualRegisterId]| -> SelectedInstruction {
            crate::instruction_selection::selection::constraints::instruction(
                SelectedInstructionId(id),
                kind,
                key,
                regs,
                SelectedInstructionProvenance::default(),
                catalog,
            )
            .expect("instruction")
        };

        let block0 = SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(b0),
            instructions: Vec::new(),
            terminator: b0_term,
        };
        let block1 = SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(b1),
            instructions: vec![
                make_inst(
                    1,
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(s1),
                        byte_offset: 0,
                    },
                    frame_key,
                    &[VirtualRegisterId(3)],
                ),
                make_inst(
                    2,
                    SelectedInstructionKind::Load64 { byte_offset: 0 },
                    load_key,
                    &[VirtualRegisterId(3), VirtualRegisterId(4)],
                ),
                make_inst(
                    3,
                    SelectedInstructionKind::Load64 { byte_offset: 0 },
                    load_key,
                    &[VirtualRegisterId(4), VirtualRegisterId(5)],
                ),
            ],
            terminator: jump_term(
                4,
                SelectedBlockId(2),
                b2,
                e12,
                vec![addr_binding(p2, p1, VirtualRegisterId(4), s2)],
                &constraints,
                catalog,
            ),
        };
        let block2 = SelectedBlock {
            id: SelectedBlockId(2),
            origin: SelectedBlockOrigin::Source(b2),
            instructions: vec![
                make_inst(
                    5,
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(s2),
                        byte_offset: 0,
                    },
                    frame_key,
                    &[VirtualRegisterId(6)],
                ),
                make_inst(
                    6,
                    SelectedInstructionKind::Load64 { byte_offset: 0 },
                    load_key,
                    &[VirtualRegisterId(6), VirtualRegisterId(7)],
                ),
                make_inst(
                    7,
                    SelectedInstructionKind::Load64 { byte_offset: 0 },
                    load_key,
                    &[VirtualRegisterId(7), VirtualRegisterId(8)],
                ),
            ],
            terminator: branch_term(
                8,
                SelectedSuccessor {
                    role: SelectedSuccessorRole::Semantic,
                    psi_edge: Some(e21),
                    block: SelectedBlockId(1),
                    source_target: b1,
                    bindings: Vec::new(),
                    structural_bindings: vec![addr_binding(p1, p2, VirtualRegisterId(7), s1)],
                    structural_case: None,
                    work: Vec::new(),
                },
                SelectedSuccessor {
                    role: SelectedSuccessorRole::Semantic,
                    psi_edge: Some(e23),
                    block: SelectedBlockId(3),
                    source_target: b3,
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
                &constraints,
                catalog,
            ),
        };
        let block3 = SelectedBlock {
            id: SelectedBlockId(3),
            origin: SelectedBlockOrigin::Source(b3),
            instructions: Vec::new(),
            terminator: ret_void_term(9, e_ret, &constraints, catalog),
        };

        let function = SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: TerminalPsiProvenance {
                    operations: Vec::new(),
                    edges: vec![e01, e02, e12, e21, e23, e_ret],
                },
                structural: None,
                structural_block_parameters: vec![
                    (
                        b1,
                        Arc::from(vec![param_decl(p1, st, StructuralAccess::MutableBorrow)]),
                    ),
                    (
                        b2,
                        Arc::from(vec![param_decl(p2, st, StructuralAccess::MutableBorrow)]),
                    ),
                ],
                local_storage_slots: vec![
                    SelectedLocalStorageSlot {
                        id: s1,
                        byte_size: 8,
                        alignment: 8,
                        reason: selected_instructions::StackSlotReason::for_test_slot(s1),
                    },
                    SelectedLocalStorageSlot {
                        id: s2,
                        byte_size: 8,
                        alignment: 8,
                        reason: selected_instructions::StackSlotReason::for_test_slot(s2),
                    },
                ],
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: vec![
                    SelectedMemoryAccess {
                        instruction: SelectedInstructionId(1),
                        origin: SelectedMemoryAccessOrigin::Block(b1),
                        place: p1,
                        byte_offset: 0,
                        byte_count: 8,
                        role: SelectedMemoryAccessRole::AddressLocal { slot: s1 },
                    },
                    SelectedMemoryAccess {
                        instruction: SelectedInstructionId(2),
                        origin: SelectedMemoryAccessOrigin::Block(b1),
                        place: p1,
                        byte_offset: 0,
                        byte_count: 8,
                        role: SelectedMemoryAccessRole::ReadPlace,
                    },
                    SelectedMemoryAccess {
                        instruction: SelectedInstructionId(5),
                        origin: SelectedMemoryAccessOrigin::Block(b2),
                        place: p2,
                        byte_offset: 0,
                        byte_count: 8,
                        role: SelectedMemoryAccessRole::AddressLocal { slot: s2 },
                    },
                    SelectedMemoryAccess {
                        instruction: SelectedInstructionId(6),
                        origin: SelectedMemoryAccessOrigin::Block(b2),
                        place: p2,
                        byte_offset: 0,
                        byte_count: 8,
                        role: SelectedMemoryAccessRole::ReadPlace,
                    },
                ],
                boundary_settlements: Vec::new(),
                virtual_registers: vregs,
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![block0, block1, block2, block3].into(),
        };
        (function, constraints, env, s1, s2)
    }

    #[test]
    fn promotes_cyclic_address_block_parameters_to_unpinned_entry_register() {
        let (mut function, constraints, env, _s1, _s2) = build_cyclic_address_function(false);
        let dissolved = share(0, &mut function, &[], &[], &constraints, env.constraints())
            .expect("share succeeds");
        drop_copies(&mut function, dissolved);

        // Both per-block Address slots must be completely eliminated.
        assert!(function.local_storage_slots.is_empty());

        // Entry block must contain one unpinned CopyI64 from the fixed entry parameter.
        assert_eq!(function.blocks[0].instructions.len(), 1);
        let entry_copy = &function.blocks[0].instructions[0];
        assert!(matches!(entry_copy.kind, SelectedInstructionKind::CopyI64));
        let promoted_reg = entry_copy.operands[1].virtual_register;
        assert!(
            function.virtual_registers[promoted_reg.0 as usize]
                .entry_fixed_view
                .is_none()
        );

        // Blocks B1 and B2 must only retain their user Load64, both reading `promoted_reg`.
        assert_eq!(function.blocks[1].instructions.len(), 1);
        assert_eq!(
            function.blocks[1].instructions[0].operands[0].virtual_register,
            promoted_reg
        );
        assert_eq!(function.blocks[2].instructions.len(), 1);
        assert_eq!(
            function.blocks[2].instructions[0].operands[0].virtual_register,
            promoted_reg
        );

        // All incoming structural Address bindings must be cleared to Unused.
        for block in &function.blocks {
            for succ in crate::instruction_selection::selection::transport::TerminatorSuccessors::from_terminator(&block.terminator) {
                for binding in &succ.structural_bindings {
                    assert!(matches!(
                        binding.transport,
                        SelectedStructuralTransport::Unused
                    ));
                }
            }
        }
    }

    #[test]
    fn refuses_conflicting_external_sources_for_cyclic_address_parameters() {
        let (mut function, constraints, env, s1, s2) = build_cyclic_address_function(true);
        let dissolved = share(0, &mut function, &[], &[], &constraints, env.constraints())
            .expect("share succeeds");
        drop_copies(&mut function, dissolved);

        // Neither slot may be promoted or merged when two distinct external pointers enter.
        assert_eq!(function.local_storage_slots.len(), 2);
        assert!(function.local_storage_slots.iter().any(|s| s.id == s1));
        assert!(function.local_storage_slots.iter().any(|s| s.id == s2));
        assert!(function.blocks[0].instructions.is_empty());
        assert_eq!(function.blocks[1].instructions.len(), 3);
        assert_eq!(function.blocks[2].instructions.len(), 3);
    }

    #[test]
    fn shares_cyclic_whole_value_views_into_one_slot_and_clears_self_copies() {
        check_whole_value_cycle(StructuralAccess::SharedBorrow, 16);
    }

    #[test]
    fn dissolves_a_bulk_copy_before_sharing_the_owned_backedge() {
        check_whole_value_cycle(StructuralAccess::Owned, 96);
    }

    fn check_whole_value_cycle(access: StructuralAccess, byte_size: u32) {
        let (env, constraints, gp_class, _entry_view) = test_env();
        let catalog = env.constraints();
        let frame_key = constraints.frame_address.expect("frame_address");
        let load_key = constraints.load64.expect("load64");

        let b0 = BlockId::new(1).unwrap();
        let b1 = BlockId::new(2).unwrap();
        let b2 = BlockId::new(3).unwrap();
        let b3 = BlockId::new(4).unwrap();
        let p_in = PlaceId::new(10).unwrap();
        let p1 = PlaceId::new(11).unwrap();
        let p2 = PlaceId::new(12).unwrap();
        let st = StructuralTypeId::new(2).unwrap();
        let s1 = LocalStorageSlotId::StructuralBlockParameter {
            block: b1,
            place: p1,
        };
        let s2 = LocalStorageSlotId::StructuralBlockParameter {
            block: b2,
            place: p2,
        };

        let vregs = vec![
            VirtualRegister {
                id: VirtualRegisterId(0),
                scalar_type: ptr_scalar(),
                class: gp_class,
                origin: VirtualRegisterOrigin::StructuralParameter {
                    place: p_in,
                    parameter_index: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(1),
                scalar_type: ptr_scalar(),
                class: gp_class,
                origin: VirtualRegisterOrigin::AbiTransport {
                    instruction: SelectedInstructionId(1),
                    place: p1,
                    byte_offset: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(2),
                scalar_type: ptr_scalar(),
                class: gp_class,
                origin: VirtualRegisterOrigin::AbiTransport {
                    instruction: SelectedInstructionId(3),
                    place: p2,
                    byte_offset: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(3),
                scalar_type: ptr_scalar(),
                class: gp_class,
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(4),
                    source_value: ValueId::new(1).unwrap(),
                },
                definition_site: None,
                entry_fixed_view: None,
            },
        ];

        let e01 = EdgeId::new(1).unwrap();
        let e12 = EdgeId::new(2).unwrap();
        let e21 = EdgeId::new(3).unwrap();
        let e23 = EdgeId::new(4).unwrap();
        let e_ret = EdgeId::new(5).unwrap();

        let make_inst = |id, kind, key, regs: &[VirtualRegisterId]| -> SelectedInstruction {
            crate::instruction_selection::selection::constraints::instruction(
                SelectedInstructionId(id),
                kind,
                key,
                regs,
                SelectedInstructionProvenance::default(),
                catalog,
            )
            .expect("instruction")
        };

        let mut function = SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: TerminalPsiProvenance {
                    operations: Vec::new(),
                    edges: vec![e01, e12, e21, e23, e_ret],
                },
                structural: None,
                structural_block_parameters: vec![
                    (b1, Arc::from(vec![param_decl(p1, st, access)])),
                    (b2, Arc::from(vec![param_decl(p2, st, access)])),
                ],
                local_storage_slots: vec![
                    SelectedLocalStorageSlot {
                        id: s1,
                        byte_size,
                        alignment: 8,
                        reason: selected_instructions::StackSlotReason::for_test_slot(s1),
                    },
                    SelectedLocalStorageSlot {
                        id: s2,
                        byte_size,
                        alignment: 8,
                        reason: selected_instructions::StackSlotReason::for_test_slot(s2),
                    },
                ],
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: vec![
                    SelectedMemoryAccess {
                        instruction: SelectedInstructionId(1),
                        origin: SelectedMemoryAccessOrigin::Block(b1),
                        place: p1,
                        byte_offset: 0,
                        byte_count: byte_size,
                        role: SelectedMemoryAccessRole::AddressLocal { slot: s1 },
                    },
                    SelectedMemoryAccess {
                        instruction: SelectedInstructionId(3),
                        origin: SelectedMemoryAccessOrigin::Block(b2),
                        place: p2,
                        byte_offset: 0,
                        byte_count: byte_size,
                        role: SelectedMemoryAccessRole::AddressLocal { slot: s2 },
                    },
                ],
                boundary_settlements: Vec::new(),
                virtual_registers: vregs,
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![
                SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(b0),
                    instructions: Vec::new(),
                    terminator: jump_term(
                        0,
                        SelectedBlockId(1),
                        b1,
                        e01,
                        vec![whole_binding(
                            p1,
                            p_in,
                            VirtualRegisterId(0),
                            s1,
                            access,
                            byte_size,
                        )],
                        &constraints,
                        catalog,
                    ),
                },
                SelectedBlock {
                    id: SelectedBlockId(1),
                    origin: SelectedBlockOrigin::Source(b1),
                    instructions: vec![make_inst(
                        1,
                        SelectedInstructionKind::FrameAddress {
                            slot: FrameStorageSlotId::Local(s1),
                            byte_offset: 0,
                        },
                        frame_key,
                        &[VirtualRegisterId(1)],
                    )],
                    terminator: jump_term(
                        2,
                        SelectedBlockId(2),
                        b2,
                        e12,
                        vec![whole_binding(
                            p2,
                            p1,
                            VirtualRegisterId(1),
                            s2,
                            access,
                            byte_size,
                        )],
                        &constraints,
                        catalog,
                    ),
                },
                SelectedBlock {
                    id: SelectedBlockId(2),
                    origin: SelectedBlockOrigin::Source(b2),
                    instructions: vec![
                        make_inst(
                            3,
                            SelectedInstructionKind::FrameAddress {
                                slot: FrameStorageSlotId::Local(s2),
                                byte_offset: 0,
                            },
                            frame_key,
                            &[VirtualRegisterId(2)],
                        ),
                        make_inst(
                            4,
                            SelectedInstructionKind::Load64 { byte_offset: 0 },
                            load_key,
                            &[VirtualRegisterId(2), VirtualRegisterId(3)],
                        ),
                    ],
                    terminator: branch_term(
                        5,
                        SelectedSuccessor {
                            role: SelectedSuccessorRole::Semantic,
                            psi_edge: Some(e21),
                            block: SelectedBlockId(1),
                            source_target: b1,
                            bindings: Vec::new(),
                            structural_bindings: vec![whole_binding(
                                p1,
                                p2,
                                VirtualRegisterId(2),
                                s1,
                                access,
                                byte_size,
                            )],
                            structural_case: None,
                            work: Vec::new(),
                        },
                        SelectedSuccessor {
                            role: SelectedSuccessorRole::Semantic,
                            psi_edge: Some(e23),
                            block: SelectedBlockId(3),
                            source_target: b3,
                            bindings: Vec::new(),
                            structural_bindings: Vec::new(),
                            structural_case: None,
                            work: Vec::new(),
                        },
                        &constraints,
                        catalog,
                    ),
                },
                SelectedBlock {
                    id: SelectedBlockId(3),
                    origin: SelectedBlockOrigin::Source(b3),
                    instructions: Vec::new(),
                    terminator: ret_void_term(6, e_ret, &constraints, catalog),
                },
            ]
            .into(),
        };

        let mut copies = Vec::new();
        if access == StructuralAccess::Owned {
            // Forward the backedge through a fresh owned slot as leaf_copy does.
            let operation = OperationId::new(1).unwrap();
            let place = PlaceId::new(13).unwrap();
            let slot = LocalStorageSlotId::Structural { operation, place };
            let source = VirtualRegisterId(2);
            let destination = VirtualRegisterId(4);
            let length = VirtualRegisterId(5);
            let contracts = Arc::make_mut(&mut function.contracts);
            contracts
                .local_storage_slots
                .push(SelectedLocalStorageSlot {
                    id: slot,
                    byte_size,
                    alignment: 8,
                    reason: selected_instructions::StackSlotReason::for_test_slot(slot),
                });
            for (id, instruction) in [(destination, 7), (length, 8)] {
                contracts.virtual_registers.push(VirtualRegister {
                    id,
                    scalar_type: ptr_scalar(),
                    class: gp_class,
                    origin: VirtualRegisterOrigin::AbiTransport {
                        instruction: SelectedInstructionId(instruction),
                        place,
                        byte_offset: 0,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                });
            }
            let copy_key = constraints.copy_bytes.expect("bulk copy");
            let operands = crate::instruction_selection::selection::extent_copy::bulk_operands(
                SelectedInstructionId(9),
                [source, destination, length],
                copy_key,
                catalog,
                &mut contracts.virtual_registers,
            )
            .unwrap();
            let block = &mut function.blocks[2];
            block.instructions.extend([
                make_inst(
                    7,
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(slot),
                        byte_offset: 0,
                    },
                    frame_key,
                    &[destination],
                ),
                make_inst(
                    8,
                    SelectedInstructionKind::MaterializeI64 {
                        value: IntegerValue::Unsigned(byte_size.into()),
                    },
                    constraints.materialize_i64,
                    &[length],
                ),
                make_inst(9, SelectedInstructionKind::CopyBytes, copy_key, &operands),
            ]);
            terminator_successors_mut(&mut block.terminator)[0].structural_bindings[0] =
                whole_binding(p1, place, destination, s1, access, byte_size);
            for (instruction, role) in [
                (7, SelectedMemoryAccessRole::AddressLocal { slot }),
                (9, SelectedMemoryAccessRole::WritePlace),
            ] {
                contracts.memory_accesses.push(SelectedMemoryAccess {
                    instruction: SelectedInstructionId(instruction),
                    origin: SelectedMemoryAccessOrigin::Operation(operation),
                    place,
                    byte_offset: 0,
                    byte_count: byte_size,
                    role,
                });
            }
            copies.push(OwnedCopy {
                operation,
                slot,
                place,
                source,
                instructions: 8..10,
            });

            // A partial extent, an independently live count or a later write
            // must keep the private storage and the actual transfer.
            let rejects = |mut changed: SelectedFunction, work: &[EdgeWork]| {
                let dissolved =
                    share(0, &mut changed, work, &copies, &constraints, catalog).unwrap();
                assert!(dissolved.operations.is_empty());
                assert!(
                    changed
                        .local_storage_slots
                        .iter()
                        .any(|local| local.id == slot)
                );
            };
            let mut partial = function.clone();
            partial.blocks[2].instructions[3].kind = SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(u128::from(byte_size - 1)),
            };
            rejects(partial, &[]);
            let mut wrong_destination = function.clone();
            wrong_destination.blocks[2].instructions[4].operands[1].virtual_register = source;
            rejects(wrong_destination, &[]);
            let mut live = function.clone();
            live.blocks[2].instructions.push(make_inst(
                10,
                SelectedInstructionKind::CopyI64,
                constraints.copy_i64,
                &[length, VirtualRegisterId(3)],
            ));
            rejects(live, &[]);
            let mut escaped = function.clone();
            escaped.blocks[2].instructions.push(make_inst(
                10,
                SelectedInstructionKind::CopyI64,
                constraints.copy_i64,
                &[destination, VirtualRegisterId(3)],
            ));
            let mut work = EdgeWork {
                edge: e21,
                wide_case_payload: false,
                preparation: vec![escaped.blocks[2].instructions.last().unwrap().clone()],
                cleanup: Vec::new(),
            };
            rejects(escaped, &[]);
            rejects(function.clone(), std::slice::from_ref(&work));
            std::mem::swap(&mut work.preparation, &mut work.cleanup);
            rejects(function.clone(), &[work]);
            for written in [place, p2] {
                let mut changed = function.clone();
                Arc::make_mut(&mut changed.contracts)
                    .memory_accesses
                    .push(SelectedMemoryAccess {
                        instruction: SelectedInstructionId(10),
                        origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(2).unwrap()),
                        place: written,
                        byte_offset: 0,
                        byte_count: 8,
                        role: SelectedMemoryAccessRole::WritePlace,
                    });
                rejects(changed, &[]);
            }
        }
        let dissolved = share(
            0,
            &mut function,
            &[],
            &copies,
            &constraints,
            env.constraints(),
        )
        .expect("share succeeds");
        assert_eq!(dissolved.operations.len(), copies.len());
        drop_copies(&mut function, dissolved);
        assert!(function.instructions_and_terminators().all(|row| !matches!(
            row.kind,
            SelectedInstructionKind::CopyBytes | SelectedInstructionKind::MaterializeI64 { .. }
        )));

        // S2 must be merged into S1, leaving 1 canonical StructuralBlockParameter slot.
        assert_eq!(function.local_storage_slots.len(), 1);
        assert_eq!(function.local_storage_slots[0].id, s1);

        // Entry edge keeps its WholeValue copy into S1.
        let b0_succs = crate::instruction_selection::selection::transport::TerminatorSuccessors::from_terminator(&function.blocks[0].terminator);
        assert!(matches!(
            b0_succs.get(0).unwrap().structural_bindings[0].transport,
            SelectedStructuralTransport::WholeValue { destination, .. } if destination == s1
        ));

        // Both cyclic internal edges (B1 -> B2 and B2 -> B1) must be cleared to Unused.
        let b1_succs = crate::instruction_selection::selection::transport::TerminatorSuccessors::from_terminator(&function.blocks[1].terminator);
        assert!(matches!(
            b1_succs.get(0).unwrap().structural_bindings[0].transport,
            SelectedStructuralTransport::Unused
        ));
        let b2_succs = crate::instruction_selection::selection::transport::TerminatorSuccessors::from_terminator(&function.blocks[2].terminator);
        assert!(matches!(
            b2_succs.get(0).unwrap().structural_bindings[0].transport,
            SelectedStructuralTransport::Unused
        ));
    }

    #[test]
    fn dominators_euler_handles_diamond_loop_and_unreachable_blocks() {
        // CFG: 0 -> {1, 2}, 1 -> {3}, 2 -> {3}, 3 -> {4, 5}, 4 -> {3}, block 6 unreachable.
        let succ_offsets = [0, 2, 3, 4, 6, 7, 7, 7];
        let succ_targets = [1, 2, 3, 3, 4, 5, 3];
        let pred_offsets = [0, 0, 1, 2, 5, 6, 7, 7];
        let pred_targets = [0, 0, 1, 2, 4, 3, 3];
        let dom = compute_dominators_from_csr(
            7,
            0,
            &succ_offsets,
            &succ_targets,
            &pred_offsets,
            &pred_targets,
        );
        for target in 0..6 {
            assert!(dom.dominates(0, target));
        }
        assert!(dom.dominates(3, 4));
        assert!(dom.dominates(3, 5));
        assert!(!dom.dominates(1, 3));
        assert!(!dom.dominates(2, 3));
        assert!(!dom.dominates(4, 5));
        assert!(!dom.dominates(3, 0));
        assert!(!dom.dominates(0, 6));
        assert!(!dom.dominates(6, 6));
        assert!(!dom.dominates(6, 0));
    }

    #[test]
    fn local_slot_address_table_rehashes_and_preserves_first_entry() {
        let mut table = LocalSlotAddressTable::default();
        for step in (1u32..=36).rev() {
            let slot = LocalStorageSlotId::InvocationResult {
                edge: semantic_vocabulary::EdgeId::new(u64::from(step * 5)).unwrap(),
            };
            table.insert_if_absent(slot, VirtualRegisterId(step));
            table.insert_if_absent(slot, VirtualRegisterId(step + 500));
        }
        assert!(table.slots.is_some());
        for step in 1u32..=36 {
            let slot = LocalStorageSlotId::InvocationResult {
                edge: semantic_vocabulary::EdgeId::new(u64::from(step * 5)).unwrap(),
            };
            assert_eq!(table.get(slot), Some(VirtualRegisterId(step)));
        }
        let missing = LocalStorageSlotId::InvocationResult {
            edge: semantic_vocabulary::EdgeId::new(9999).unwrap(),
        };
        assert_eq!(table.get(missing), None);
    }

    #[test]
    fn local_slot_byte_size_lookup_preserves_first_match_for_inline_and_sorted_paths() {
        let make_slot =
            |raw: u64, byte_size: u32| selected_instructions::SelectedLocalStorageSlot {
                id: LocalStorageSlotId::InvocationResult {
                    edge: semantic_vocabulary::EdgeId::new(raw).unwrap(),
                },
                byte_size,
                alignment: 8,
                reason: selected_instructions::StackSlotReason::for_test_slot(
                    LocalStorageSlotId::InvocationResult {
                        edge: semantic_vocabulary::EdgeId::new(raw).unwrap(),
                    },
                ),
            };
        let small = vec![make_slot(5, 16), make_slot(2, 8), make_slot(5, 64)];
        let small_lookup = LocalSlotByteSizeLookup::new(&small);
        assert!(small_lookup.sorted.is_empty());
        assert_eq!(small_lookup.byte_size(small[0].id), Some(16));
        assert_eq!(small_lookup.byte_size(small[1].id), Some(8));

        let mut large: Vec<_> = (1u64..=24)
            .rev()
            .map(|k| make_slot(k, (k as u32) * 8))
            .collect();
        large.push(make_slot(7, 999));
        let large_lookup = LocalSlotByteSizeLookup::new(&large);
        assert!(!large_lookup.sorted.is_empty());
        assert_eq!(
            large_lookup.byte_size(LocalStorageSlotId::InvocationResult {
                edge: semantic_vocabulary::EdgeId::new(7).unwrap(),
            }),
            Some(56)
        );
        assert_eq!(
            large_lookup.byte_size(LocalStorageSlotId::InvocationResult {
                edge: semantic_vocabulary::EdgeId::new(99).unwrap(),
            }),
            None
        );
    }

    #[test]
    fn solve_roots_does_not_freeze_non_invariant_join_on_transient_invariant() {
        let make_slot = |raw: u64, has_opaque_edge: bool| SlotInfo {
            slot_id: LocalStorageSlotId::InvocationResult {
                edge: semantic_vocabulary::EdgeId::new(raw).unwrap(),
            },
            block_idx: raw as u32,
            byte_size: 16,
            alignment: 8,
            structural_type: StructuralTypeId::new(1).unwrap(),
            access: StructuralAccess::Owned,
            kind: SlotKind::WholeValue,
            unwritten: true,
            has_case_dispatch: false,
            address_promotable: false,
            has_opaque_edge,
        };
        // Slot 0: Pass-1 invariant Register(77).
        // Slot 1: Anchor (opaque edge).
        // Slot 2: Propagates Anchor(1) from Slot 1 (starts Top in Pass 2).
        // Slot 3: Join of Slot 0 (Invariant(77)) and Slot 2 (Top -> Anchor(1)).
        // When Slot 3 pops before Slot 2, it transiently evaluates to Invariant(77)
        // and MUST still be re-enqueued and lowered to Bottom once Slot 2 settles.
        let analysis = SlotAnalysis {
            entry_idx: 0,
            entry_has_preds: false,
            slots: vec![
                make_slot(1, false),
                make_slot(2, true),
                make_slot(3, false),
                make_slot(4, false),
            ],
            incoming_offsets: vec![0, 1, 2, 3, 5],
            incoming_edges: vec![
                EdgeSource::Invariant(InvariantSource::Register(VirtualRegisterId(77))),
                EdgeSource::Opaque,
                EdgeSource::BlockSlot(1),
                EdgeSource::BlockSlot(0),
                EdgeSource::BlockSlot(2),
            ],
        };
        let solved = solve_roots(&analysis);
        assert_eq!(
            solved[0],
            Lattice::Single(Root::Invariant(InvariantSource::Register(
                VirtualRegisterId(77)
            )))
        );
        assert_eq!(solved[1], Lattice::Single(Root::AnchorSlot(1)));
        assert_eq!(solved[2], Lattice::Single(Root::AnchorSlot(1)));
        assert_eq!(solved[3], Lattice::Bottom);
    }
}
