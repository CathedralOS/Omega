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
        .filter(|edge_work| !edge_work.preparation.is_empty() || !edge_work.cleanup.is_empty())
        .map(|edge_work| edge_work.edge)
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
        .position(|block| block.id == function.entry_block)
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
    slots: Option<std::sync::Arc<[u32]>>,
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
        let mut slots = vec![EMPTY_SLOT; slot_count];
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
        self.slots = Some(std::sync::Arc::from(slots));
    }

    fn place_slot(&mut self, entry_index: usize) {
        let entry_slot =
            u32::try_from(entry_index).expect("invariant canonical table exceeded u32 limit");
        assert!(
            entry_slot != EMPTY_SLOT,
            "invariant canonical table exceeded u32 limit"
        );
        let key_hash = self.entries[entry_index].0;
        let Some(slots) = self.slots.as_mut().and_then(std::sync::Arc::get_mut) else {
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
    slots: Option<std::sync::Arc<[u32]>>,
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
        let mut slots = vec![EMPTY_SLOT; slot_count];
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
        self.slots = Some(std::sync::Arc::from(slots));
    }

    fn place_slot(&mut self, entry_index: usize) {
        let entry_slot =
            u32::try_from(entry_index).expect("local slot address table exceeded u32 limit");
        assert!(
            entry_slot != EMPTY_SLOT,
            "local slot address table exceeded u32 limit"
        );
        let slot_hash = hash_key(&self.entries[entry_index].0);
        let Some(slots) = self.slots.as_mut().and_then(std::sync::Arc::get_mut) else {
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
            (Self::Top, candidate) | (candidate, Self::Top) => candidate,
            (Self::Single(first_value), Self::Single(second_value))
                if first_value == second_value =>
            {
                Self::Single(first_value)
            }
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
    incoming_start: u32,
    incoming_end: u32,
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
    incoming_edges: Vec<EdgeSource>,
}

impl SlotAnalysis {
    fn empty() -> Self {
        Self {
            entry_idx: 0,
            entry_has_preds: false,
            slots: Vec::new(),
            incoming_edges: Vec::new(),
        }
    }

    fn incoming(&self, slot_idx: usize) -> &[EdgeSource] {
        let slot = &self.slots[slot_idx];
        &self.incoming_edges[slot.incoming_start as usize..slot.incoming_end as usize]
    }
}

const REG_FLAG_DEF_IN_ENTRY: u8 = 1 << 0;
const REG_FLAG_FIXED_DEF: u8 = 1 << 1;
const REG_FLAG_USE_DEF: u8 = 1 << 2;

#[derive(Clone, Copy, Default)]
struct RegisterUsageStat {
    defs: u32,
    uses: u32,
    flags: u8,
}

struct RegisterUsageStats {
    regs: Vec<RegisterUsageStat>,
}

struct Dominators {
    euler: Vec<(u32, u32)>, // `(tin, tout)` Euler-tour timestamps on the dominator tree; `tin == 0` marks unreachable blocks.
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

mod dissolve_and_slot_sharing;
mod slot_analysis;
#[cfg(test)]
mod tests;

#[cfg(test)]
use dissolve_and_slot_sharing::compute_dominators_from_csr;
use dissolve_and_slot_sharing::{
    compute_dominators, dissolve, is_whole_value_invariant_source,
    local_slots_written_outside_entry, pending_edge_instructions, rename, same_register_class,
};
use slot_analysis::{
    analyze_slots, apply_address_promotions, clear_noop_edge_bindings, solve_roots,
};
