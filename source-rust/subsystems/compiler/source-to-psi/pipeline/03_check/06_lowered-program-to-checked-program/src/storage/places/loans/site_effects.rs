use super::*;

/// Whether a loan with `lifetime` is still held at `at`: while a carrier
/// still holds it (until its release, even after its last observation), and
/// wherever a later use still depends on it. A view whose origin is unknown,
/// such as one an opaque boundary returned from its input, has no carrier
/// that names the input's loan, yet the input stays borrowed until the view's
/// last use (lifetimes.md, "Returned views": the source must "remain live for
/// the result's use").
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

pub(super) struct ActiveLoanIndex {
    pub(super) entries: Vec<(
        terminal_semantics::descriptor_lifetimes::DescriptorPosition,
        usize,
    )>,
    pub(super) by_obligation: Vec<Option<usize>>,
}

impl ActiveLoanIndex {
    pub(super) fn build(formed: &[Formed], obligation_count: usize) -> Self {
        let mut entries = Vec::new();
        let mut by_obligation = vec![None; obligation_count];
        for (idx, loan) in formed.iter().enumerate() {
            let slot = index(loan.obligation.get());
            if slot < by_obligation.len() {
                by_obligation[slot] = Some(idx);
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
            for &pos in life.authorized.keys().chain(life.surviving.keys()) {
                entries.push((pos, idx));
            }
        }
        if entries.len() > 1 {
            if !entries.is_sorted() {
                entries.sort_unstable();
            }
            entries.dedup();
        }
        Self {
            entries,
            by_obligation,
        }
    }

    pub(super) fn by_obligation(&self) -> &[Option<usize>] {
        &self.by_obligation
    }

    pub(super) fn at(
        &self,
        pos: terminal_semantics::descriptor_lifetimes::DescriptorPosition,
    ) -> impl Iterator<Item = usize> + '_ {
        let start = self
            .entries
            .partition_point(|(entry_pos, _)| *entry_pos < pos);
        let end = start + self.entries[start..].partition_point(|(entry_pos, _)| *entry_pos <= pos);
        self.entries[start..end].iter().map(|&(_, idx)| idx)
    }
}

pub(super) struct PostRetentionLoanIndex<'a> {
    pub(super) holding_positions: Vec<terminal_semantics::descriptor_lifetimes::DescriptorPosition>,
    pub(super) holding_ranges: Vec<(usize, usize)>,
    pub(super) holding_indices: Vec<usize>,
    pub(super) formed_positions: Vec<terminal_semantics::descriptor_lifetimes::DescriptorPosition>,
    pub(super) formed_ranges: Vec<(usize, usize)>,
    pub(super) formed_indices: Vec<usize>,
    pub(super) by_invocation: Vec<(InvocationId, usize)>,
    pub(super) by_obligation: &'a [Option<usize>],
}

pub(super) fn build_position_buckets(
    mut pairs: Vec<(
        terminal_semantics::descriptor_lifetimes::DescriptorPosition,
        usize,
    )>,
) -> (
    Vec<terminal_semantics::descriptor_lifetimes::DescriptorPosition>,
    Vec<(usize, usize)>,
    Vec<usize>,
) {
    if pairs.is_empty() {
        return (Vec::new(), Vec::new(), Vec::new());
    }
    if pairs.len() > 1 {
        if !pairs.is_sorted() {
            pairs.sort_unstable();
        }
        pairs.dedup();
    }
    let mut positions = Vec::new();
    let mut ranges = Vec::new();
    let mut indices = Vec::with_capacity(pairs.len());
    let mut cursor = 0;
    while cursor < pairs.len() {
        let pos = pairs[cursor].0;
        let start = indices.len();
        while cursor < pairs.len() && pairs[cursor].0 == pos {
            indices.push(pairs[cursor].1);
            cursor += 1;
        }
        positions.push(pos);
        ranges.push((start, indices.len()));
    }
    (positions, ranges, indices)
}

impl<'a> PostRetentionLoanIndex<'a> {
    pub(super) fn build(formed: &[Formed], by_obligation: &'a [Option<usize>]) -> Self {
        let mut holding_pairs = Vec::new();
        let mut formed_pairs = Vec::with_capacity(formed.len());
        let mut by_invocation = Vec::new();
        for (idx, loan) in formed.iter().enumerate() {
            formed_pairs.push((loan.at, idx));
            if let Some(invocation) = loan.invocation {
                by_invocation.push((invocation, idx));
            }
            let Some(life) = &loan.lifetime else {
                continue;
            };
            for &pos in &life.live {
                holding_pairs.push((pos, idx));
            }
            for (&pos, names) in &life.surviving {
                if !names.is_empty() {
                    holding_pairs.push((pos, idx));
                }
            }
        }
        if by_invocation.len() > 1 && !by_invocation.is_sorted() {
            by_invocation.sort_unstable();
        }
        let (holding_positions, holding_ranges, holding_indices) =
            build_position_buckets(holding_pairs);
        let (formed_positions, formed_ranges, formed_indices) =
            build_position_buckets(formed_pairs);
        Self {
            holding_positions,
            holding_ranges,
            holding_indices,
            formed_positions,
            formed_ranges,
            formed_indices,
            by_invocation,
            by_obligation,
        }
    }

    pub(super) fn holding_at(
        &self,
        pos: terminal_semantics::descriptor_lifetimes::DescriptorPosition,
    ) -> &[usize] {
        match self.holding_positions.binary_search(&pos) {
            Ok(slot) => {
                let (start, end) = self.holding_ranges[slot];
                &self.holding_indices[start..end]
            }
            Err(_) => &[],
        }
    }

    pub(super) fn formed_at(
        &self,
        pos: terminal_semantics::descriptor_lifetimes::DescriptorPosition,
    ) -> &[usize] {
        match self.formed_positions.binary_search(&pos) {
            Ok(slot) => {
                let (start, end) = self.formed_ranges[slot];
                &self.formed_indices[start..end]
            }
            Err(_) => &[],
        }
    }

    pub(super) fn concurrent_earlier(&self, at: usize, loan: &Formed, out: &mut Vec<usize>) {
        out.clear();
        if let Some(invocation) = loan.invocation {
            let start = self
                .by_invocation
                .partition_point(|(inv, _)| *inv < invocation);
            for &(inv, idx) in &self.by_invocation[start..] {
                if inv != invocation || idx >= at {
                    break;
                }
                out.push(idx);
            }
        }
        for &idx in self.holding_at(loan.at) {
            if idx >= at {
                break;
            }
            out.push(idx);
        }
        if let Some(life) = &loan.lifetime {
            for &pos in &life.live {
                for &idx in self.formed_at(pos) {
                    if idx >= at {
                        break;
                    }
                    out.push(idx);
                }
            }
            for (&pos, names) in &life.surviving {
                if !names.is_empty() {
                    for &idx in self.formed_at(pos) {
                        if idx >= at {
                            break;
                        }
                        out.push(idx);
                    }
                }
            }
        }
        if out.len() > 1 {
            if !out.is_sorted() {
                out.sort_unstable();
            }
            out.dedup();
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

pub(super) struct PreparedSiteEffects {
    pub(super) block_slot: Vec<Option<usize>>,
    pub(super) block_op_offsets: Vec<usize>,
    pub(super) release_ops: Vec<PreparedReleaseOp>,
    pub(super) op_effects: Vec<Option<PreparedOperationEffects>>,
    pub(super) term_effects: Vec<Option<PreparedOperationEffects>>,
    pub(super) cleanup_effects: Vec<((EdgeId, u32), PreparedCleanupEffects)>,
}

impl PreparedSiteEffects {
    pub(super) fn new(
        storage: &super::super::Storage<'_>,
        has_retained_loans: bool,
    ) -> Checked<Self> {
        let mut max_block_slot = 0usize;
        for block in &storage.lowered.blocks {
            max_block_slot = max_block_slot.max(index(block.id.get()) + 1);
        }
        let mut block_slot = vec![None; max_block_slot];
        let mut block_op_offsets = Vec::with_capacity(storage.lowered.blocks.len());
        let mut total_ops = 0usize;
        let mut release_ops = Vec::new();
        for (block_idx, block) in storage.lowered.blocks.iter().enumerate() {
            block_slot[index(block.id.get())] = Some(block_idx);
            block_op_offsets.push(total_ops);
            total_ops += block.operations.len();
            if !has_retained_loans {
                continue;
            }
            for (position, operation) in block.operations.iter().enumerate() {
                if let terminal_psi::OperationKind::ReleaseReference { source, path } =
                    &operation.kind
                {
                    let pos = crate::position(position, storage.machine)?;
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
                        pos,
                        at: (block.id, pos),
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
            cleanup_effects: Vec::new(),
        })
    }

    pub(super) fn block_index(&self, block: semantic_vocabulary::BlockId) -> Option<usize> {
        self.block_slot.get(index(block.get())).copied().flatten()
    }

    pub(super) fn operation_effects<'a>(
        &mut self,
        storage: &super::super::Storage<'a>,
        references: &mut super::super::DescriptorAnalysis<'a>,
        block_idx: usize,
        pos: u32,
    ) -> Checked<&PreparedOperationEffects> {
        let slot = self.block_op_offsets[block_idx] + pos as usize;
        if self.op_effects[slot].is_none() {
            let block = &storage.lowered.blocks[block_idx];
            let operation = &block.operations[pos as usize];
            let at = (block.id, pos);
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
        block_idx: usize,
        pos: u32,
    ) -> Checked<&PreparedOperationEffects> {
        if self.term_effects[block_idx].is_none() {
            let block = &storage.lowered.blocks[block_idx];
            let at = (block.id, pos);
            let concerns = match &block.terminator {
                terminal_psi::Terminator::StructuralCase { .. } => Construct::Block(block.id),
                terminator => terminator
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
            self.term_effects[block_idx] = Some(PreparedOperationEffects { concerns, touches });
        }
        Ok(self.term_effects[block_idx]
            .as_ref()
            .expect("just initialized"))
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn cleanup_effects<'a>(
        &mut self,
        storage: &super::super::Storage<'a>,
        references: &mut super::super::DescriptorAnalysis<'a>,
        block_idx: usize,
        edge_pos: usize,
        edge: EdgeId,
        ordinal: u32,
        action_idx: usize,
    ) -> Checked<&PreparedCleanupEffects> {
        let key = (edge, ordinal);
        let pos = match self
            .cleanup_effects
            .binary_search_by_key(&key, |(existing, _)| *existing)
        {
            Ok(pos) => pos,
            Err(pos) => {
                let concerns = Construct::Edge(edge);
                let (_, actions) = storage.lowered.blocks[block_idx]
                    .terminator
                    .cleanup_rosters()
                    .nth(edge_pos)
                    .ok_or_else(|| {
                        storage.foreign(concerns, "cleanup cohort references missing roster")
                    })?;
                let action = &actions[action_idx];
                let cleaned = storage.stored_at(action.place(), action.path(), concerns)?;
                let cleaned_region = LoanRegion::Storage(
                    storage.cleanup_backing(references, &cleaned, edge, ordinal, concerns)?,
                );
                let accesses =
                    if let terminal_psi::TerminalAffineCleanupAction::InvokeOwned(cleanup) = action
                    {
                        Some(
                            storage
                                .cleanup_reference_accesses(references, edge, ordinal, cleanup)?,
                        )
                    } else {
                        None
                    };
                self.cleanup_effects.insert(
                    pos,
                    (
                        key,
                        PreparedCleanupEffects {
                            cleaned: cleaned_region,
                            accesses,
                        },
                    ),
                );
                pos
            }
        };
        Ok(&self.cleanup_effects[pos].1)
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
            return Ok((place, LoanRegion::Storage(backing), Touch::NativeWrite));
        }
        super::super::StorageEffect::CallWrite {
            place,
            backing,
            access,
        } => {
            let region = match storage.provider_referent(references, &place, at, concerns)? {
                Some((_, access)) => LoanRegion::Provider(access),
                None => LoanRegion::Storage(backing),
            };
            let touch = match access {
                super::super::CallWriteAccess::Ordinary => touch,
                super::super::CallWriteAccess::BorrowUpgrade => Touch::CallUpgrade,
                super::super::CallWriteAccess::SharedAtomic => Touch::AtomicChange,
                super::super::CallWriteAccess::WriteOnly => Touch::Replace,
            };
            return Ok((place, region, touch));
        }
        super::super::StorageEffect::Payload(place) => {
            let backing = storage.borrow_backing(
                references,
                &place,
                &[],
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
