// Position-indexed loan CSRs and lazily prepared operation, terminator, and
// cleanup storage effects shared across conflict checks in `loans`.

use super::*;

/// How one effect touches storage a retained loan may cover.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Touch {
    NativeWrite,
    /// The checked callee can upgrade the shared view supplied at this call.
    CallUpgrade,
    Read,
    Change,
    /// A write-only call argument replaces its storage without reading it.
    Replace,
    /// An atomic access changes storage that a shared loan may also observe.
    AtomicChange,
}

/// Flat CSR mapping distinct sorted `DescriptorPosition` keys to deduplicated
/// ascending loan indices. Shared by `ActiveLoanIndex` and `PostRetentionLoanIndex`
/// so queries perform a single lookup over unique positions and return a
/// contiguous slice.
#[derive(Default)]
pub(super) struct PositionBucketCsr {
    positions: Vec<terminal_semantics::descriptor_lifetimes::DescriptorPosition>,
    offsets: Vec<u32>,
    indices: Vec<usize>,
}

impl PositionBucketCsr {
    pub(super) fn build(
        mut pairs: Vec<(
            terminal_semantics::descriptor_lifetimes::DescriptorPosition,
            usize,
        )>,
    ) -> Self {
        if pairs.is_empty() {
            return Self::default();
        }
        if pairs.len() > 1 {
            if !pairs.is_sorted() {
                pairs.sort_unstable();
            }
            pairs.dedup();
        }
        let mut positions = Vec::new();
        let mut offsets = Vec::new();
        let mut indices = Vec::with_capacity(pairs.len());
        let mut cursor = 0;
        while cursor < pairs.len() {
            let position = pairs[cursor].0;
            offsets.push(indices.len() as u32);
            positions.push(position);
            while cursor < pairs.len() && pairs[cursor].0 == position {
                indices.push(pairs[cursor].1);
                cursor += 1;
            }
        }
        offsets.push(indices.len() as u32);
        Self {
            positions,
            offsets,
            indices,
        }
    }

    pub(super) fn indices_at(
        &self,
        position: terminal_semantics::descriptor_lifetimes::DescriptorPosition,
    ) -> &[usize] {
        if self.positions.is_empty() {
            return &[];
        }
        let slot = if self.positions.len() <= 8 {
            self.positions.iter().position(|&entry| entry == position)
        } else {
            self.positions.binary_search(&position).ok()
        };
        let Some(slot) = slot else {
            return &[];
        };
        let start = self.offsets[slot] as usize;
        let end = self.offsets[slot + 1] as usize;
        &self.indices[start..end]
    }
}

pub(super) struct ActiveLoanIndex {
    buckets: PositionBucketCsr,
    pub(super) by_obligation: Vec<Option<usize>>,
}

impl ActiveLoanIndex {
    pub(super) fn build(formed: &[Formed], obligation_count: usize) -> Self {
        if formed.is_empty() {
            return Self {
                buckets: PositionBucketCsr::default(),
                by_obligation: Vec::new(),
            };
        }
        let mut entries = Vec::new();
        let mut by_obligation = vec![None; obligation_count];
        for (loan_index, loan) in formed.iter().enumerate() {
            let slot = index(loan.obligation.get());
            if slot < by_obligation.len() {
                by_obligation[slot] = Some(loan_index);
            }
            let Some(life) = &loan.lifetime else {
                continue;
            };
            if life
                .authorized
                .values()
                .all(terminal_semantics::descriptor_results::FlatIdSet::is_empty)
            {
                continue;
            }
            for &position in life.authorized.keys().chain(life.surviving.keys()) {
                entries.push((position, loan_index));
            }
        }
        Self {
            buckets: PositionBucketCsr::build(entries),
            by_obligation,
        }
    }

    pub(super) fn by_obligation(&self) -> &[Option<usize>] {
        &self.by_obligation
    }

    pub(super) fn at(
        &self,
        position: terminal_semantics::descriptor_lifetimes::DescriptorPosition,
    ) -> impl Iterator<Item = usize> + '_ {
        self.buckets.indices_at(position).iter().copied()
    }
}

pub(super) struct PostRetentionLoanIndex<'a> {
    holding: PositionBucketCsr,
    formed: PositionBucketCsr,
    pub(super) by_invocation: Vec<(InvocationId, usize)>,
    pub(super) by_obligation: &'a [Option<usize>],
}

impl<'a> PostRetentionLoanIndex<'a> {
    pub(super) fn build(formed: &[Formed], by_obligation: &'a [Option<usize>]) -> Self {
        let mut holding_pairs = Vec::new();
        let mut formed_pairs = Vec::with_capacity(formed.len());
        let mut by_invocation = Vec::new();
        for (loan_index, loan) in formed.iter().enumerate() {
            formed_pairs.push((loan.at, loan_index));
            if let Some(invocation) = loan.invocation {
                by_invocation.push((invocation, loan_index));
            }
            let Some(life) = &loan.lifetime else {
                continue;
            };
            for &position in &life.live {
                holding_pairs.push((position, loan_index));
            }
            for (&position, names) in &life.surviving {
                if !names.is_empty() {
                    holding_pairs.push((position, loan_index));
                }
            }
        }
        if by_invocation.len() > 1 && !by_invocation.is_sorted() {
            by_invocation.sort_unstable();
        }
        Self {
            holding: PositionBucketCsr::build(holding_pairs),
            formed: PositionBucketCsr::build(formed_pairs),
            by_invocation,
            by_obligation,
        }
    }

    pub(super) fn holding_at(
        &self,
        position: terminal_semantics::descriptor_lifetimes::DescriptorPosition,
    ) -> &[usize] {
        self.holding.indices_at(position)
    }

    pub(super) fn formed_at(
        &self,
        position: terminal_semantics::descriptor_lifetimes::DescriptorPosition,
    ) -> &[usize] {
        self.formed.indices_at(position)
    }

    /// Populates `loan_bits` with the set of earlier loan indices (`< at`) that
    /// may run concurrently with `loan`. Uses an inline `u64` bitmask fast path
    /// for `<= 64` loans (single-instruction `|=`, no sort/dedup) with
    /// transparent growable spill for `> 64` loans.
    pub(super) fn concurrent_earlier(
        &self,
        at: usize,
        loan: &Formed,
        loan_bits: &mut super::super::InlineBitset,
    ) {
        loan_bits.clear_dirty();
        if let Some(invocation) = loan.invocation {
            let start = self
                .by_invocation
                .partition_point(|(inv, _)| *inv < invocation);
            for &(inv, loan_index) in &self.by_invocation[start..] {
                if inv != invocation || loan_index >= at {
                    break;
                }
                loan_bits.insert(loan_index);
            }
        }
        for &loan_index in self.holding_at(loan.at) {
            if loan_index >= at {
                break;
            }
            loan_bits.insert(loan_index);
        }
        if let Some(life) = &loan.lifetime {
            for &position in &life.live {
                for &loan_index in self.formed_at(position) {
                    if loan_index >= at {
                        break;
                    }
                    loan_bits.insert(loan_index);
                }
            }
            for (&position, names) in &life.surviving {
                if !names.is_empty() {
                    for &loan_index in self.formed_at(position) {
                        if loan_index >= at {
                            break;
                        }
                        loan_bits.insert(loan_index);
                    }
                }
            }
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum LoanCheckEvent {
    Release {
        release_idx: usize,
    },
    Operation,
    Terminator,
    Cleanup {
        edge_pos: usize,
        edge: EdgeId,
        ordinal: u32,
        action_idx: usize,
    },
}

pub(super) struct PreparedReleaseOp {
    pub(super) block_idx: usize,
    pub(super) pos: u32,
    pub(super) at: terminal_semantics::descriptor_lifetimes::DescriptorPosition,
    pub(super) concerns: Construct,
    pub(super) descriptor: DescriptorLocation,
}

pub(super) struct PreparedOperationEffects {
    pub(super) concerns: Construct,
    pub(super) touches: Vec<(super::super::Lineage, LoanRegion, Touch)>,
}

pub(super) struct PreparedCleanupEffects {
    pub(super) cleaned: LoanRegion,
    pub(super) accesses: Option<Vec<(super::super::Lineage, LoanRegion, ReferenceAccess)>>,
}

#[inline]
fn cleanup_site_slot_hash(edge_raw: u64, ordinal: u32) -> u64 {
    let low = edge_raw & 0xFFFF_FFFF;
    let high = edge_raw >> 32;
    let ord = ordinal as u64;
    let mixed_a = edge_raw ^ (low << 17) ^ (high << 23) ^ (ord << 13) ^ (ord >> 5);
    let mixed_b = mixed_a ^ (mixed_a >> 33);
    mixed_b ^ (mixed_b >> 16)
}

const EMPTY_CLEANUP_EFFECT_SLOT: u32 = u32::MAX;

/// Open-addressed power-of-two linear-probing table mapping `(EdgeId, u32)`
/// cleanup action coordinates to prepared cleanup effects in O(1) amortized
/// time without O(C^2) `Vec::insert` shifts.
pub(super) struct CleanupEffectTable<T> {
    entries: Vec<(EdgeId, u32, T)>,
    slots: Vec<u32>, // Power-of-two open-addressed table storing indices into `entries`, or `EMPTY_CLEANUP_EFFECT_SLOT`.
}

impl<T> Default for CleanupEffectTable<T> {
    fn default() -> Self {
        Self {
            entries: Vec::new(),
            slots: Vec::new(),
        }
    }
}

impl<T> CleanupEffectTable<T> {
    fn encode_slot(entry_index: usize) -> u32 {
        u32::try_from(entry_index)
            .ok()
            .filter(|&slot| slot != EMPTY_CLEANUP_EFFECT_SLOT)
            .expect("CleanupEffectTable entry index fits in u32 slot")
    }

    fn lookup_index(&self, edge: EdgeId, ordinal: u32) -> Option<usize> {
        if self.slots.is_empty() {
            return None;
        }
        let mask = self.slots.len() - 1;
        let mut slot_index = (cleanup_site_slot_hash(edge.get(), ordinal) as usize) & mask;
        loop {
            let slot_value = self.slots[slot_index];
            if slot_value == EMPTY_CLEANUP_EFFECT_SLOT {
                return None;
            }
            let entry_index = slot_value as usize;
            let (existing_edge, existing_ordinal, _) = &self.entries[entry_index];
            if *existing_edge == edge && *existing_ordinal == ordinal {
                return Some(entry_index);
            }
            slot_index = (slot_index + 1) & mask;
        }
    }

    fn insert(&mut self, edge: EdgeId, ordinal: u32, value: T) -> usize {
        let entry_index = self.entries.len();
        self.entries.push((edge, ordinal, value));
        if self.slots.is_empty() {
            self.rehash(8);
        } else if self.entries.len() * 2 > self.slots.len() {
            self.rehash(self.slots.len() * 2);
        }
        let mask = self.slots.len() - 1;
        let mut slot_index = (cleanup_site_slot_hash(edge.get(), ordinal) as usize) & mask;
        while self.slots[slot_index] != EMPTY_CLEANUP_EFFECT_SLOT {
            slot_index = (slot_index + 1) & mask;
        }
        self.slots[slot_index] = Self::encode_slot(entry_index);
        entry_index
    }

    fn rehash(&mut self, new_slot_count: usize) {
        let mut next_slots = vec![EMPTY_CLEANUP_EFFECT_SLOT; new_slot_count];
        let mask = new_slot_count - 1;
        for slot_value in self.slots.drain(..) {
            if slot_value == EMPTY_CLEANUP_EFFECT_SLOT {
                continue;
            }
            let (edge, ordinal, _) = &self.entries[slot_value as usize];
            let mut slot_index = (cleanup_site_slot_hash(edge.get(), *ordinal) as usize) & mask;
            while next_slots[slot_index] != EMPTY_CLEANUP_EFFECT_SLOT {
                slot_index = (slot_index + 1) & mask;
            }
            next_slots[slot_index] = slot_value;
        }
        self.slots = next_slots;
    }

    fn get(&self, entry_index: usize) -> &T {
        &self.entries[entry_index].2
    }
}

const EMPTY_BLOCK_SLOT: u32 = u32::MAX;

pub(super) struct PreparedSiteEffects {
    block_slot: Vec<u32>, // Indexed by `block.id - 1`; `EMPTY_BLOCK_SLOT` when absent.
    block_op_offsets: Vec<u32>, // Base index into `op_effects` for each block's operations.
    pub(super) release_ops: Vec<PreparedReleaseOp>, // Sorted by `(block_idx, pos)` in authored order for binary search.
    pub(super) op_effects: Vec<Option<PreparedOperationEffects>>,
    pub(super) term_effects: Vec<Option<PreparedOperationEffects>>,
    cleanup_effects: CleanupEffectTable<PreparedCleanupEffects>,
}

impl PreparedSiteEffects {
    pub(super) fn new(
        storage: &super::super::Storage<'_>,
        has_retained_loans: bool,
    ) -> Checked<Self> {
        if !has_retained_loans {
            return Ok(Self {
                block_slot: Vec::new(),
                block_op_offsets: Vec::new(),
                release_ops: Vec::new(),
                op_effects: Vec::new(),
                term_effects: Vec::new(),
                cleanup_effects: CleanupEffectTable::default(),
            });
        }
        let mut max_block_slot = 0usize;
        for block in &storage.lowered.blocks {
            max_block_slot = max_block_slot.max(index(block.id.get()) + 1);
        }
        let mut block_slot = vec![EMPTY_BLOCK_SLOT; max_block_slot];
        let mut block_op_offsets = Vec::with_capacity(storage.lowered.blocks.len());
        let mut total_ops = 0usize;
        let mut release_ops = Vec::new();
        for (block_idx, block) in storage.lowered.blocks.iter().enumerate() {
            block_slot[index(block.id.get())] = u32::try_from(block_idx)
                .ok()
                .filter(|&slot| slot != EMPTY_BLOCK_SLOT)
                .expect("block index fits in u32 slot");
            block_op_offsets.push(u32::try_from(total_ops).expect("operation offset fits in u32"));
            total_ops += block.operations.len();
            for (position, operation) in block.operations.iter().enumerate() {
                if let terminal_psi::OperationKind::ReleaseReference { source, path } =
                    &operation.kind
                {
                    let operation_position = crate::position(position, storage.machine)?;
                    let concerns = Construct::Operation(operation.id);
                    let descriptor = storage
                        .released_reference(*source, path, concerns)?
                        .descriptor_location()
                        .ok_or_else(|| {
                            storage.foreign(
                                concerns,
                                "reference release has no exact descriptor identity",
                            )
                        })?;
                    release_ops.push(PreparedReleaseOp {
                        block_idx,
                        pos: operation_position,
                        at: (block.id, operation_position),
                        concerns,
                        descriptor,
                    });
                }
            }
        }
        Ok(Self {
            block_slot,
            block_op_offsets,
            release_ops,
            op_effects: (0..total_ops).map(|_| None).collect(),
            term_effects: (0..storage.lowered.blocks.len()).map(|_| None).collect(),
            cleanup_effects: CleanupEffectTable::default(),
        })
    }

    pub(super) fn block_index(&self, block: semantic_vocabulary::BlockId) -> Option<usize> {
        self.block_slot
            .get(index(block.get()))
            .copied()
            .filter(|&slot| slot != EMPTY_BLOCK_SLOT)
            .map(|slot| slot as usize)
    }

    pub(super) fn operation_effects<'a>(
        &mut self,
        storage: &super::super::Storage<'a>,
        references: &mut super::super::DescriptorAnalysis<'a>,
        block_index: usize,
        operation_position: u32,
    ) -> Checked<&PreparedOperationEffects> {
        let slot = self.block_op_offsets[block_index] as usize + operation_position as usize;
        if self.op_effects[slot].is_none() {
            let block = &storage.lowered.blocks[block_index];
            let operation = &block.operations[operation_position as usize];
            let at = (block.id, operation_position);
            let concerns = Construct::Operation(operation.id);
            let atomic_change = matches!(
                operation.kind,
                terminal_psi::OperationKind::AtomicAccess { .. }
            );
            let mut touches = Vec::new();
            for effect in storage.operation_read_effects(operation)? {
                touches.push(resolve_effect(
                    storage,
                    references,
                    effect,
                    Touch::Read,
                    at,
                    concerns,
                )?);
            }
            let change_touch = if atomic_change {
                Touch::AtomicChange
            } else {
                Touch::Change
            };
            for effect in storage.operation_changes(operation)? {
                touches.push(resolve_effect(
                    storage,
                    references,
                    effect,
                    change_touch,
                    at,
                    concerns,
                )?);
            }
            self.op_effects[slot] = Some(PreparedOperationEffects { concerns, touches });
        }
        Ok(self.op_effects[slot].as_ref().expect("just initialized"))
    }

    pub(super) fn terminator_effects<'a>(
        &mut self,
        storage: &super::super::Storage<'a>,
        references: &mut super::super::DescriptorAnalysis<'a>,
        block_index: usize,
        terminator_position: u32,
    ) -> Checked<&PreparedOperationEffects> {
        if self.term_effects[block_index].is_none() {
            let block = &storage.lowered.blocks[block_index];
            let at = (block.id, terminator_position);
            let concerns = match &block.terminator {
                terminal_psi::Terminator::StructuralCase { .. } => Construct::Block(block.id),
                terminator @ terminal_psi::Terminator::EliminateEmpty { .. }
                | terminator @ terminal_psi::Terminator::InvokeNoNormal { .. }
                | terminator @ terminal_psi::Terminator::ExternalCompletion { .. }
                | terminator @ terminal_psi::Terminator::Jump { .. }
                | terminator @ terminal_psi::Terminator::Conditional { .. }
                | terminator @ terminal_psi::Terminator::Return { .. }
                | terminator @ terminal_psi::Terminator::ReturnUnit { .. }
                | terminator @ terminal_psi::Terminator::ReturnStructural { .. }
                | terminator @ terminal_psi::Terminator::Crash { .. }
                | terminator @ terminal_psi::Terminator::PrivilegeExit { .. } => terminator
                    .edges()
                    .next()
                    .map_or(Construct::Block(block.id), Construct::Edge),
            };
            let (reads, changes) = storage.terminator_effects(block)?;
            let mut touches = Vec::with_capacity(reads.len() + changes.len());
            for place in reads {
                touches.push(resolve_effect(
                    storage,
                    references,
                    super::super::StorageEffect::Storage(place),
                    Touch::Read,
                    at,
                    concerns,
                )?);
            }
            for place in changes {
                touches.push(resolve_effect(
                    storage,
                    references,
                    super::super::StorageEffect::Storage(place),
                    Touch::Change,
                    at,
                    concerns,
                )?);
            }
            self.term_effects[block_index] = Some(PreparedOperationEffects { concerns, touches });
        }
        Ok(self.term_effects[block_index]
            .as_ref()
            .expect("just initialized"))
    }

    pub(super) fn cleanup_effects<'a>(
        &mut self,
        storage: &super::super::Storage<'a>,
        references: &mut super::super::DescriptorAnalysis<'a>,
        block_index: usize,
        edge_pos: usize,
        edge: EdgeId,
        ordinal: u32,
        action_index: usize,
    ) -> Checked<&PreparedCleanupEffects> {
        let entry_index = if let Some(existing) = self.cleanup_effects.lookup_index(edge, ordinal) {
            existing
        } else {
            let concerns = Construct::Edge(edge);
            let (_, actions) = storage.lowered.blocks[block_index]
                .terminator
                .cleanup_rosters()
                .nth(edge_pos)
                .ok_or_else(|| {
                    storage.foreign(concerns, "cleanup cohort references missing roster")
                })?;
            let action = &actions[action_index];
            let cleaned = storage.stored_at(action.place(), action.path(), concerns)?;
            let cleaned_region = LoanRegion::storage_only(
                storage.cleanup_backing(references, &cleaned, edge, ordinal, concerns)?,
            );
            let accesses =
                if let terminal_psi::TerminalAffineCleanupAction::InvokeOwned(cleanup) = action {
                    Some(storage.cleanup_reference_accesses(references, edge, ordinal, cleanup)?)
                } else {
                    None
                };
            self.cleanup_effects.insert(
                edge,
                ordinal,
                PreparedCleanupEffects {
                    cleaned: cleaned_region,
                    accesses,
                },
            )
        };
        Ok(self.cleanup_effects.get(entry_index))
    }
}

pub(super) fn resolve_effect<'a>(
    storage: &super::super::Storage<'a>,
    references: &mut super::super::DescriptorAnalysis<'a>,
    effect: super::super::StorageEffect,
    touch: Touch,
    at: terminal_semantics::descriptor_lifetimes::DescriptorPosition,
    concerns: Construct,
) -> Checked<(super::super::Lineage, LoanRegion, Touch)> {
    let (place, backing) = match effect {
        super::super::StorageEffect::NativeWrite(place, backing) => {
            return Ok((place, LoanRegion::storage_only(backing), Touch::NativeWrite));
        }
        super::super::StorageEffect::CallWrite {
            place,
            backing,
            access,
        } => {
            let region =
                match storage.provider_referent_with_backing(references, &place, at, concerns)? {
                    Some((_, access, owner_backing)) => {
                        LoanRegion::provider_with_backing(access, owner_backing)
                    }
                    None => LoanRegion::storage_only(backing),
                };
            let touch = match access {
                super::super::CallWriteAccess::Ordinary => touch,
                super::super::CallWriteAccess::BorrowUpgrade => Touch::CallUpgrade,
                super::super::CallWriteAccess::SharedAtomic => Touch::AtomicChange,
                super::super::CallWriteAccess::WriteOnly => Touch::Replace,
            };
            return Ok((place, region, touch));
        }
        super::super::StorageEffect::Payload { place, path } => {
            let backing = storage.borrow_backing(
                references,
                &place,
                &path,
                BorrowedResource::ViewPayload,
                at,
                concerns,
            )?;
            (place, backing)
        }
        super::super::StorageEffect::Storage(place) => {
            let backing = storage.storage_loan_region(references, &place, at, concerns)?;
            (place, backing)
        }
    };
    Ok((place, backing, touch))
}

/// Whether a loan with `lifetime` is still held at `at`: while a carrier
/// still holds it (until its release, even after its last observation), and
/// wherever a later use still depends on it. A view whose origin is unknown,
/// such as one an opaque boundary returned from its input, has no carrier
/// that names the input's loan, yet the input stays borrowed until the view's
/// last use (lifetimes.md, "Returned views": the source must "remain live for
/// the result's use").
pub(super) fn holds(
    lifetime: &terminal_semantics::descriptor_lifetimes::DescriptorLifetime,
    at: &terminal_semantics::descriptor_lifetimes::DescriptorPosition,
) -> bool {
    lifetime.live.contains(at)
        || lifetime
            .surviving
            .get(at)
            .is_some_and(|names| !names.is_empty())
}

#[cfg(test)]
mod site_effects_csr_tests {
    use super::{CleanupEffectTable, PositionBucketCsr};
    use semantic_vocabulary::{BlockId, EdgeId};

    #[test]
    fn position_bucket_csr_deduplicates_and_groups_indices_per_position() {
        let block_1 = BlockId::new(1).expect("b1");
        let block_2 = BlockId::new(2).expect("b2");
        let csr = PositionBucketCsr::build(vec![
            ((block_2, 1), 4),
            ((block_1, 0), 2),
            ((block_2, 1), 1),
            ((block_2, 1), 4),
            ((block_1, 0), 0),
        ]);
        assert_eq!(csr.indices_at((block_1, 0)), &[0, 2]);
        assert_eq!(csr.indices_at((block_2, 1)), &[1, 4]);
        assert_eq!(csr.indices_at((block_1, 3)), &[]);
    }

    #[test]
    fn cleanup_effect_table_inserts_looks_up_and_rehashes_cleanly() {
        let mut table: CleanupEffectTable<usize> = CleanupEffectTable::default();
        assert!(table.lookup_index(EdgeId::new(1).expect("e1"), 0).is_none());
        for raw in 1..=24u64 {
            let edge = EdgeId::new(raw).expect("edge");
            let entry_index = table.insert(edge, (raw % 3) as u32, raw as usize * 10);
            assert_eq!(
                table.lookup_index(edge, (raw % 3) as u32),
                Some(entry_index)
            );
            assert_eq!(*table.get(entry_index), raw as usize * 10);
        }
        assert!(table.slots.len() >= 64);
        let edge_5 = EdgeId::new(5).expect("e5");
        let idx5 = table.lookup_index(edge_5, 2).expect("edge 5 present");
        assert_eq!(*table.get(idx5), 50);
        assert!(table.lookup_index(edge_5, 0).is_none());
    }
}
