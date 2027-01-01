// Walks one basic block through its operations, terminators, call fences,
// reference restorations, and normal-edge disposals to produce outgoing arrivals.

use super::*;

pub(super) struct BlockWalkInput<'a> {
    pub(super) live: &'a LiveBits,
    pub(super) bound_output: bool,
    pub(super) pass: FrontierPass<'a>,
}

/// A nonreturning call into a checked privilege transfer ends the caller's
/// frame too. Follow terminal calls through ordinary wrappers, but leave
/// crashes, divergence and external process exit their abandonment semantics.
fn reaches_privilege_exit(
    module: &terminal_psi::TerminalModule,
    module_bodies: ModuleBodies<'_>,
    callee: semantic_vocabulary::MachineId,
) -> bool {
    use terminal_psi::Terminator;
    use terminal_psi::machines::body_slab::TermTag;
    let mut pending = vec![callee];
    let mut visited = IdSet::default();
    while let Some(id) = pending.pop() {
        let Some((_, body)) = module_bodies.for_machine_id(module, id) else {
            continue;
        };
        if !visited.insert(id) {
            continue;
        }
        match body {
            BodyView::Blocks(blocks) => {
                for block in blocks {
                    match block.terminator {
                        Terminator::PrivilegeExit { .. } => return true,
                        Terminator::InvokeNoNormal { callee, .. } => pending.push(callee),
                        Terminator::EliminateEmpty { .. }
                        | Terminator::ExternalCompletion { .. }
                        | Terminator::Jump { .. }
                        | Terminator::Conditional { .. }
                        | Terminator::StructuralCase { .. }
                        | Terminator::Return { .. }
                        | Terminator::ReturnUnit { .. }
                        | Terminator::ReturnStructural { .. }
                        | Terminator::Crash { .. } => {}
                    }
                }
            }
            BodyView::Slab { slab, span } => {
                for block_row in slab.blocks(span) {
                    let term_row = slab.terminator(block_row);
                    let Some(tag) = term_row.term_tag() else {
                        continue;
                    };
                    match tag {
                        TermTag::PrivilegeExit => return true,
                        TermTag::InvokeNoNormal => {
                            if let Some(next_callee) = term_row.direct_callee(slab) {
                                pending.push(next_callee);
                            }
                        }
                        TermTag::EliminateEmpty
                        | TermTag::ExternalCompletion
                        | TermTag::Jump
                        | TermTag::Conditional
                        | TermTag::StructuralCase
                        | TermTag::Return
                        | TermTag::ReturnUnit
                        | TermTag::ReturnStructural
                        | TermTag::Crash => {}
                    }
                }
            }
        }
    }
    false
}

impl<'a> Analysis<'a> {
    pub(super) fn prepare_residences(
        &mut self,
        module: &terminal_psi::TerminalModule,
    ) -> Result<(), Error> {
        use crate::descriptor_lifetimes::{
            DescriptorLocation, descriptor_residence_live_positions,
        };
        let body = self
            .body
            .ok_or(Error::malformed("a residence has no machine"))?;
        let references = self
            .references
            .as_mut()
            .ok_or(Error::malformed("a residence has no reference analysis"))?;
        let mut rules = match self.body_view {
            BodyView::Blocks(_) => crate::descriptor_results::terminal_residence_rules(
                module,
                references.type_index(),
                body,
            ),
            BodyView::Slab { slab, span } => {
                crate::descriptor_results::terminal_flow::residence_rules_slab(
                    module,
                    references.type_index(),
                    body,
                    slab,
                    span,
                )
            }
        }
        .ok_or(Error::unsupported(
            "captured storage has no complete residence rules",
        ))?;
        let Some(flow) = references
            .residence_flow_if_needed(body.id, &mut rules)
            .map_err(|failure| {
                let detail = failure
                    .detail()
                    .unwrap_or("captured storage has no complete residence flow");
                let site = (failure.machine() == body.id)
                    .then(|| {
                        failure
                            .position()
                            .and_then(|pos| self.body_view.operation_id_at(pos))
                    })
                    .flatten()
                    .map(Site::Operation);
                if matches!(
                    failure,
                    crate::descriptor_results::DescriptorGraphError::MissingOrAmbiguousMachine(_)
                ) {
                    Error::Malformed { detail, site }
                } else {
                    Error::Unsupported { detail, site }
                }
            })?
        else {
            self.residences.clear();
            return Ok(());
        };
        if rules.captures.is_empty() {
            self.residences.clear();
            return Ok(());
        }
        let mut births = vec![None; self.roots.len()];
        let mut dispositions = Vec::new();
        for parameter in &body.structural_parameters {
            births[index(parameter.place.get())?] = Some(((body.entry, 0), true));
        }
        for block_slot in 0..self.body_view.block_count() {
            let block_id = self.body_view.block_id_at(block_slot);
            for parameter in self.body_view.block_structural_parameters(block_slot) {
                births[index(parameter.place.get())?] = Some(((block_id, 0), true));
            }
            let op_count = self.body_view.block_op_count(block_slot);
            if body_view::return_structural_edge(self.body_view, block_slot)?.is_some() {
                dispositions.push((
                    block_id,
                    u32::try_from(op_count)
                        .map_err(|_| Error::malformed("residence terminal position overflows"))?,
                ));
            }
            for ordinal in 0..op_count {
                let is_release = match self.body_view.slab_op_row(block_slot, ordinal) {
                    Some((_, row)) => {
                        let Some(tag) = row.op_tag() else {
                            return Err(Error::malformed("corrupt wave slab operation tag"));
                        };
                        tag == terminal_psi::machines::body_slab::OpTag::ReleaseReference
                    }
                    None => matches!(
                        self.body_view.op_ref_at(block_slot, ordinal)?.kind,
                        terminal_psi::OperationKind::ReleaseReference { .. }
                    ),
                };
                if is_release {
                    dispositions.push((
                        block_id,
                        u32::try_from(ordinal).map_err(|_| {
                            Error::malformed("residence release position overflows")
                        })?,
                    ));
                }
                if let Some(result) = self.body_view.op_structural_result_at(block_slot, ordinal) {
                    births[index(result.place.get())?] = Some((
                        (
                            block_id,
                            u32::try_from(ordinal).map_err(|_| {
                                Error::malformed("residence birth position overflows")
                            })?,
                        ),
                        false,
                    ));
                }
            }
        }
        if dispositions.len() > 1 && dispositions.windows(2).any(|pair| pair[0] >= pair[1]) {
            dispositions.sort_unstable();
            dispositions.dedup();
        }
        let mut captured = rules
            .captures
            .iter()
            .map(|(_, source, _)| source.clone())
            .collect::<Vec<_>>();
        if captured.len() > 1 && captured.windows(2).any(|pair| pair[0] >= pair[1]) {
            captured.sort();
            captured.dedup();
        }
        let mut residences = Vec::with_capacity(captured.len());
        for source in captured {
            let Some(root) = self.root(source.root)?.filter(|root| root.owned) else {
                continue;
            };
            // A captured path that still crosses `Referent` after resolution
            // points into caller-owned storage (via an incoming machine or
            // block reference parameter), not an inline region of this frame.
            if source
                .path
                .contains(&crate::descriptor_lifetimes::DescriptorPathSegment::Referent)
            {
                continue;
            }
            let raw = index(source.root.get())?;
            let (birth, at_entry) = births[raw].ok_or(Error::malformed(
                "a captured home has no exact establishment",
            ))?;
            let path = self
                .type_index
                .descriptor_path(root.structural_type, &source.path)
                .and_then(|path| {
                    crate::canonical_inline_region(self.type_index, root.structural_type, &path)
                })
                .ok_or(Error::unsupported(
                    "a captured home has no exact inline region",
                ))?;
            let live = descriptor_residence_live_positions(
                &flow,
                &rules,
                birth,
                &source,
                at_entry,
                |at, _: &DescriptorLocation| dispositions.binary_search(&at).is_ok(),
            );
            // Machine parameters already exist at entry. Every other
            // entry birth is a structural successor parameter.
            let bound_by = (at_entry && birth.0 != body.entry).then_some(birth.0);
            residences.push((
                raw,
                Residence {
                    bound_by,
                    path,
                    live,
                },
            ));
        }
        if residences.len() > 1 && !residences.is_sorted_by_key(|(raw, _)| *raw) {
            residences.sort_by_key(|(raw, _)| *raw);
        }
        self.residences = residences;
        Ok(())
    }

    fn residences_at(&self, raw: usize) -> &[(usize, Residence)] {
        if self.residences.is_empty() {
            return &[];
        }
        let start_index = self.residences.partition_point(|(place, _)| *place < raw);
        let mut end_index = start_index;
        while end_index < self.residences.len() && self.residences[end_index].0 == raw {
            end_index += 1;
        }
        &self.residences[start_index..end_index]
    }

    /// The storage holding an open borrowed-storage window at the current
    /// position, if any: a home captured by a live reference whose captured
    /// region is not available, or a lent affine parameter that is not whole.
    /// Every fence on an open window asks this one question.
    pub(super) fn open_window(&self, state: &WorkState) -> Result<Option<PlaceId>, Error> {
        if let Some(place) = state.residents.vacant_owner() {
            return Ok(Some(place));
        }
        let raw = if self.residences.is_empty() {
            None
        } else {
            self.position.and_then(|at| {
                self.residences.iter().find_map(|(raw, capture)| {
                    let region = state.regions[*raw];
                    if region == RegionHandle::WHOLE_AVAILABLE {
                        return None;
                    }
                    (capture.live.binary_search(&at).is_ok()
                        && !(region.is_some()
                            && self.regions.available_static(region, &capture.path)))
                    .then_some(*raw)
                })
            })
        }
        .or_else(|| {
            if !state.has_any_non_whole() {
                return None;
            }
            if state.bitsets_synced
                && self.lent_window_roots_bits.len() == state.non_whole_bits.len()
            {
                // Scanning `non_whole_bits` in ascending word/bit order yields the
                // lowest matching `raw` immediately without scanning all roots.
                for (word_index, &non_whole) in state.non_whole_bits.iter().enumerate() {
                    let mut mask = non_whole;
                    if mask == 0 {
                        continue;
                    }
                    let lent_word = self.lent_window_roots_bits[word_index];
                    let base = word_index << 6;
                    while mask != 0 {
                        let bit = mask.trailing_zeros() as usize;
                        mask &= mask - 1;
                        let raw = base + bit;
                        let region = state.regions[raw];
                        if region.is_some() && !self.regions.is_whole(region) {
                            let is_lent = (lent_word & (1u64 << bit)) != 0;
                            if is_lent
                                || self.regions.initializing_at_root(region)
                                || self.regions.is_window_vacant(region)
                            {
                                return Some(raw);
                            }
                        }
                    }
                }
                return None;
            }
            let mut earliest: Option<usize> = None;
            for &raw in &self.lent_window_roots {
                let region = state.regions[raw];
                if region.is_some() && !self.regions.is_whole(region) {
                    earliest = Some(earliest.map_or(raw, |best| best.min(raw)));
                }
            }
            for &raw in &self.borrowed_roots {
                let region = state.regions[raw];
                if region.is_some()
                    && !self.regions.is_whole(region)
                    && self.regions.initializing_at_root(region)
                {
                    earliest = Some(earliest.map_or(raw, |best| best.min(raw)));
                }
            }
            for &place in &state.active {
                let raw = (place.get() - 1) as usize;
                let region = state.regions[raw];
                if region.is_some()
                    && !self.regions.is_whole(region)
                    && (self.regions.initializing_at_root(region)
                        || self.regions.is_window_vacant(region))
                {
                    earliest = Some(earliest.map_or(raw, |best| best.min(raw)));
                }
            }
            earliest
        });
        raw.map(|raw| {
            u64::try_from(raw)
                .ok()
                .and_then(|raw| raw.checked_add(1))
                .and_then(PlaceId::new)
                .ok_or(Error::malformed("place position is outside its identity"))
        })
        .transpose()
    }

    /// A call made while a window is open, unless the callee's contract
    /// rules out observing the incomplete owner (`fences`). The arguments
    /// are judged by the ordinary use check of the call itself. Without the
    /// module the callee's contract is unavailable, which is a malformed handoff.
    pub(super) fn fenced(
        &self,
        state: &WorkState,
        reach: fences::Reach,
        site: Site,
    ) -> Result<Option<Unavailable>, Error> {
        if matches!(reach, fences::Reach::Plain) {
            return Ok(None);
        }
        let Some(place) = self.open_window(state)? else {
            return Ok(None);
        };
        let fences = || {
            self.fences.ok_or(
                Error::malformed(
                    "a call while an owned value is out of borrowed storage needs its exact module",
                )
                .at(site),
            )
        };
        let fence = match reach {
            fences::Reach::Plain => None,
            fences::Reach::Calls(callee) => fences()?.machine(callee),
            fences::Reach::Boundary(boundary) => fences()?.boundary(boundary),
            fences::Reach::Fenced(fence) => Some(fence),
        };
        Ok(fence.map(|fence| {
            let region =
                state.regions[index(place.get()).expect("open window named a valid place")];
            Unavailable {
                site,
                place,
                reason: if region.is_some() && self.regions.initializing_at_root(region) {
                    UnavailableReason::Uninitialized
                } else {
                    UnavailableReason::FencedCall(fence)
                },
            }
        }))
    }

    /// Returning a reference returns the captured region, rather than just
    /// disposing a pointer-sized carrier. Availability is read from the same
    /// frontier that the extraction and receiving store update.
    pub(super) fn restore_reference(
        &mut self,
        state: &WorkState,
        source: PlaceId,
        path: &[StructuralPathSegment],
        site: Site,
        exit: ReferenceExit,
    ) -> Result<(), Error> {
        if self.references.is_none() {
            return Ok(());
        }
        let mut referent = path.to_vec();
        referent.push(StructuralPathSegment::Referent);
        let backings = self.backings(state, source, &referent, site, Some(path))?;
        for (root, captured) in backings.targets() {
            let Some(lender) = self.root(*root)? else {
                continue;
            };
            // A reference that dies here hands its loan back to this
            // activation. A hole in a lent parameter's storage stays owed by
            // that parameter, whose returning edges require it filled
            // (terminal-psi/ownership.md#borrowed-storage-restoration).
            if exit == ReferenceExit::Ended
                && lender.parameter
                && lender.exclusive
                && !lender.owned
                && lender.affine
            {
                continue;
            }
            let (captured, inline) = self.observed(*root, captured)?;
            // Indirect storage cannot hold a tracked vacancy. Its loan
            // still has to pass the reference checker's restoration rules.
            let available = if inline {
                let block = self.position.map(|(block, _)| block);
                let mut rel = Self::relation_fn(
                    &mut self.index_relations,
                    self.body,
                    self.body_view,
                    self.module,
                    block,
                );
                let stored = state.regions[index(root.get())?];
                stored.is_some() && self.regions.available_with(stored, &captured, &mut rel)
            } else {
                true
            };
            if inline && !available {
                self.plan.unavailable.push(Unavailable {
                    site,
                    place: *root,
                    reason: UnavailableReason::Unrestored,
                });
            }
        }
        Ok(())
    }

    pub(super) fn end_references(
        &mut self,
        state: &mut WorkState,
        at: crate::descriptor_lifetimes::DescriptorPosition,
        site: Site,
    ) -> Result<(), Error> {
        let Some(candidates) = self
            .reference_candidates
            .and_then(|candidates| candidates.get(&at))
        else {
            return Ok(());
        };
        for candidate in candidates {
            let argument = &candidate.argument;
            let Some(root) = self.root(argument.place)?.filter(|root| root.owned) else {
                continue;
            };
            let structural_type = root.structural_type;
            let path = self.canonical(argument.place, &argument.path)?;
            let affine = static_path(&path);
            let stored = state.regions[index(argument.place.get())?];
            if !(stored.is_some()
                && self.regions.available_static(stored, &path)
                && !self.regions.initializing_at(stored, &affine))
            {
                continue;
            }
            // An intact nominal wrapper still owes its complete selected
            // consumer. Ending one dead descriptor would create an unauthorized
            // partial value before that ordinary owned call can receive it.
            if !self.nominal_ancestors_partitioned(state, argument.place, &affine)? {
                continue;
            }
            self.restore_reference_leaves(
                state,
                argument.place,
                &argument.path,
                site,
                ReferenceExit::Ended,
            )?;
            self.vacate(state, argument.place, &affine)?;
            self.plan.reference_ends.push(ReferenceEnd {
                at,
                source: argument.clone(),
                structural_type,
            });
        }
        Ok(())
    }

    pub(super) fn restore_reference_leaves(
        &mut self,
        state: &WorkState,
        source: PlaceId,
        path: &[StructuralPathSegment],
        site: Site,
        exit: ReferenceExit,
    ) -> Result<(), Error> {
        if self.references.is_none() {
            return Ok(());
        }
        let body = self
            .body
            .ok_or(Error::malformed("reference closure has no machine"))?;
        let root_type = body
            .structural_place_type(source)
            .ok_or(Error::malformed("reference closure has no carrier type"))?;
        let selected = match crate::runtime_read_projection_tip(self.type_index, root_type, path) {
            Some(crate::Position::Declared(ty)) => ty,
            Some(crate::Position::ScalarField(_) | crate::Position::ByteElement) => return Ok(()),
            None => {
                return Err(Error::malformed(
                    "reference closure has no selected carrier type",
                ));
            }
        };
        let inventory = crate::ReferenceInventory::for_restoration(
            self.type_index,
            body,
            source,
            path,
            selected,
        )
        .ok_or(Error::unsupported(
            "reference closure has no complete contents inventory",
        ))?;
        for unknown in inventory.unknown_contents {
            let mut carrier = path.to_vec();
            carrier.extend(unknown.path);
            // A call borrows hidden contents as a whole. Check each possible
            // lender before handing it on, including a lender reached through
            // a field that holds a reference.
            let backing = self.backings(state, source, &carrier, site, None)?;
            for (root, path) in backing.targets() {
                let (region, _) = self.observed(*root, path)?;
                let block = self.position.map(|(block, _)| block);
                let mut rel = Self::relation_fn(
                    &mut self.index_relations,
                    self.body,
                    self.body_view,
                    self.module,
                    block,
                );
                let stored = state.regions[index(root.get())?];
                if !(stored.is_some() && self.regions.available_with(stored, &region, &mut rel)) {
                    self.plan.unavailable.push(Unavailable {
                        site,
                        place: *root,
                        reason: UnavailableReason::Unrestored,
                    });
                }
            }
        }
        for leaf in inventory.references {
            let declaration = self
                .types
                .get(index(leaf.structural_type.get())?)
                .filter(|declaration| declaration.id == leaf.structural_type)
                .ok_or(Error::malformed(
                    "reference closure lost the leaf declaration",
                ))?;
            // Only a mutable loan can leave a hole. Shared byte recasts
            // retain the lender's storage through loan checking, without
            // turning their alternate presentation into an owned path.
            if !matches!(
                declaration.shape,
                StructuralTypeShape::Reference {
                    access: StructuralAccess::MutableBorrow,
                    ..
                }
            ) {
                continue;
            }
            let mut exact = path.to_vec();
            exact.extend(leaf.path);
            self.restore_reference(state, source, &exact, site, exit)?;
        }
        Ok(())
    }

    /// Walks one block from `state` and returns its normal edges, each with
    /// the frontier it carries and the disposals it performs. An unread root
    /// is disposed of only when its remaining value permits implicit cleanup;
    /// other obligations remain live across internal edges. With
    /// `entering`, the fixpoint's frontiers, a root the successor reads but
    /// does not own is disposed of too: another arrival transferred it.
    #[cfg(test)]
    pub(super) fn walk(
        &mut self,
        machine: &TerminalMachine,
        block_id: semantic_vocabulary::BlockId,
        mut state: WorkState,
        live: &LiveBits,
        bound_output: bool,
        pass: FrontierPass<'_>,
    ) -> Result<ArrivalPool, Error> {
        let mut arrivals = ArrivalPool::default();
        self.walk_into(
            machine,
            block_id,
            &mut state,
            BlockWalkInput {
                live,
                bound_output,
                pass,
            },
            &mut arrivals,
        )?;
        Ok(arrivals)
    }

    #[inline]
    fn body_view_for<'b>(&self, machine: &'b TerminalMachine) -> BodyView<'b>
    where
        'a: 'b,
    {
        match self.body_view {
            BodyView::Slab { slab, span } => BodyView::Slab { slab, span },
            BodyView::Blocks(_) => BodyView::Blocks(&machine.blocks),
        }
    }

    pub(super) fn walk_into(
        &mut self,
        machine: &TerminalMachine,
        block_id: semantic_vocabulary::BlockId,
        state: &mut WorkState,
        input: BlockWalkInput<'_>,
        arrivals: &mut ArrivalPool,
    ) -> Result<(), Error> {
        let BlockWalkInput {
            live,
            bound_output,
            pass,
        } = input;
        use terminal_psi::Terminator;
        self.successor = None;
        let active_body = self.body_view_for(machine);
        let block_slot = active_body
            .block_at_identity(block_id)
            .ok_or(Error::malformed("block is not at its identity"))?;
        let op_count = active_body.block_op_count(block_slot);
        for ordinal in 0..op_count {
            let at = (
                block_id,
                u32::try_from(ordinal)
                    .map_err(|_| Error::malformed("operation position overflows"))?,
            );
            self.position = Some(at);
            let op_id = active_body.op_id_at(block_slot, ordinal);
            let site = Site::Operation(op_id);
            self.end_references(state, at, site)
                .map_err(|error| error.at(site))?;
            if let Some((slab, row)) = active_body.slab_op_row(block_slot, ordinal) {
                let Some(tag) = row.op_tag() else {
                    return Err(Error::malformed("corrupt wave slab operation tag").at(site));
                };
                if body_view::op_tag_is_plain_affine_scalar_noop(tag)
                    && row.result_kind != 2
                    && row.header(slab).suspension_crossing.is_none()
                    && self.claim_flow.is_none()
                {
                    continue;
                }
            }
            let operation = active_body.op_ref_at(block_slot, ordinal)?;
            // "Suspension must retain the exclusive loan, exact hole,
            // removed-value custody, and restoration obligation without
            // exposing the incomplete owner. Its resume and cancellation
            // paths must satisfy their ordinary carry and cleanup contracts;
            // otherwise suspension with the window open rejects." A
            // suspension plan states none of that yet, so a crossing reached
            // with lent storage partly vacant is not served.
            if operation.suspension_crossing.is_some() && self.open_window(state)?.is_some() {
                return Err(Error::unsupported(
                    "a possibly suspending call while an owned value is out of borrowed storage",
                )
                .at(site));
            }
            // Judged on the frontier the call starts from, reported after
            // the call's own argument uses, which name the storage directly.
            let stable_accessor = if self.placed_transfers {
                self.module
                    .and_then(|module| placed::stable_accessor(module, &operation.kind))
            } else {
                None
            };
            let fence = if stable_accessor.is_some() {
                fences::Reach::Plain
            } else {
                fences::operation(&operation.kind)
            };
            let fenced = self.fenced(state, fence, site)?;
            self.operation_with_accessor(state, &operation, stable_accessor, pass.settled())
                .map_err(|error| error.at(site))?;
            if let Some(flow) = &mut self.claim_flow
                && !state.residents.is_empty()
            {
                state.claims.check_resident_claims(
                    state.residents.installed_claims(),
                    &mut flow.resident_claim_words,
                )?;
            }
            self.plan.unavailable.extend(fenced);
        }
        let at = (
            block_id,
            u32::try_from(op_count).map_err(|_| Error::malformed("terminal position overflows"))?,
        );
        self.position = Some(at);
        let block_terminator = active_body.term_ref_at(block_slot)?;
        let site = Site::Edge(
            block_terminator
                .edges()
                .next()
                .ok_or(Error::malformed("terminator has no edge"))?,
        );
        let fenced = self.fenced(state, fences::terminator(&block_terminator), site)?;
        self.plan.unavailable.extend(fenced);
        if matches!(
            *block_terminator,
            Terminator::Return { .. }
                | Terminator::ReturnUnit { .. }
                | Terminator::ReturnStructural { .. }
        ) && let Some(place) = state.residents.vacant_owner()
        {
            return Err(Error::Unavailable(Unavailable {
                place,
                site,
                reason: UnavailableReason::Unrestored,
            }));
        }
        if let Some(flow) = &mut self.claim_flow {
            flow.terminal(&mut state.claims, &block_terminator, pass.settled())
                .map_err(|error| error.at(site))?;
        }
        // End dead descriptors before a successor or non-returning call borrows
        // their lenders. The flow observes every edge argument here, so a
        // descriptor transferred or used on any successor stays available.
        if matches!(
            *block_terminator,
            Terminator::Jump { .. }
                | Terminator::Conditional { .. }
                | Terminator::Return { .. }
                | Terminator::ReturnUnit { .. }
                | Terminator::ReturnStructural { .. }
                | Terminator::StructuralCase { .. }
                | Terminator::EliminateEmpty { .. }
                | Terminator::InvokeNoNormal { .. }
                | Terminator::ExternalCompletion { .. }
        ) {
            self.end_references(state, at, site)?;
        }
        if let Some(call) = block_terminator.module_invocation() {
            self.erased_observations(state, call.erased_arguments, site)?;
        }
        match &*block_terminator {
            Terminator::StructuralCase {
                source,
                path,
                cases,
            } => {
                if self.root(*source)?.is_some() {
                    let (mut selected, exact) = self
                        .observed(*source, path)
                        .map_err(|error| error.at(site))?;
                    if exact {
                        // Moving a payload field leaves its sum's tag intact. Each arm
                        // still needs the scalar fields it passes to its successor.
                        let block = self.position.map(|(block, _)| block);
                        let (tag_ok, initializing) = {
                            let mut rel = Self::relation_fn(
                                &mut self.index_relations,
                                self.body,
                                self.body_view,
                                self.module,
                                block,
                            );
                            let stored = state
                                .regions
                                .get(index(source.get())?)
                                .copied()
                                .unwrap_or(RegionHandle::NONE);
                            if stored.is_some() {
                                (
                                    self.regions.tag_available_with(stored, &selected, &mut rel),
                                    self.regions.initializing_with(stored, &selected, &mut rel),
                                )
                            } else {
                                (false, false)
                            }
                        };
                        let unavailable = if initializing {
                            Some(UnavailableReason::Uninitialized)
                        } else if !tag_ok {
                            Some(UnavailableReason::Use)
                        } else {
                            None
                        };
                        self.record_read_result(*source, site, unavailable)?;
                        for case in cases {
                            selected.push(AffineSegment::Static(Segment::Case(case.case)));
                            for field in &case.payload_fields {
                                selected.push(AffineSegment::Static(Segment::Field(*field)));
                                self.read(state, *source, &selected, Site::Edge(case.edge))?;
                                selected.pop();
                            }
                            selected.pop();
                        }
                    } else {
                        self.read(state, *source, &selected, site)?;
                    }
                }
            }
            Terminator::EliminateEmpty { source, path, .. } => {
                let observed = crate::inhabitation::observed_storage_path(path);
                self.argument(
                    state,
                    &StructuralArgument {
                        place: *source,
                        path: observed.into(),
                        access: StructuralAccess::SharedBorrow,
                    },
                    site,
                    false,
                )?;
            }
            Terminator::ReturnStructural { source, .. } => {
                self.argument(
                    state,
                    &StructuralArgument::whole(*source, StructuralAccess::Owned),
                    site,
                    true,
                )?;
            }
            Terminator::InvokeNoNormal {
                structural_arguments,
                ..
            }
            | Terminator::ExternalCompletion {
                structural_arguments,
                ..
            } => {
                for argument in structural_arguments {
                    self.resident_call_argument(state, argument, site)?;
                    self.restore_reference_leaves(
                        state,
                        argument.place,
                        &argument.path,
                        site,
                        ReferenceExit::Handed,
                    )?;
                    self.argument(state, argument, site, true)?;
                }
            }
            Terminator::PrivilegeExit {
                restored_registers: Some(argument),
                ..
            } => {
                self.resident_call_argument(state, argument, site)?;
                self.restore_reference_leaves(
                    state,
                    argument.place,
                    &argument.path,
                    site,
                    ReferenceExit::Handed,
                )?;
                self.argument(state, argument, site, true)?;
            }
            Terminator::Jump { .. }
            | Terminator::Conditional { .. }
            | Terminator::Return { .. }
            | Terminator::ReturnUnit { .. }
            | Terminator::Crash { .. }
            | Terminator::PrivilegeExit {
                restored_registers: None,
                ..
            } => {}
        }
        let privilege_exit = match *block_terminator {
            Terminator::PrivilegeExit { edge, .. } => Some(edge),
            Terminator::InvokeNoNormal { edge, callee, .. }
                if self.module.is_some_and(|module| {
                    reaches_privilege_exit(module, self.module_bodies, callee)
                }) =>
            {
                Some(edge)
            }
            _ => None,
        };
        if let Some(edge) = privilege_exit {
            // Non-local trap/privilege exits (`iretq`, `sysretq`) do not run
            // ordinary drop cleanups, and they must honor every open
            // restoration window and linear obligation (including an enclosing
            // interrupt-entry acknowledgement obligation) before leaving.
            for &raw in &self.borrowed_roots {
                let region = state.regions[raw];
                if region.is_none() || self.regions.available_static(region, &[]) {
                    continue;
                }
                let root = self.roots[raw].as_ref().expect("borrowed root row");
                let lent = root.parameter && (root.affine || self.placed_transfers);
                let borrowed_initializer = self.regions.initializing_at_root(region);
                if lent || borrowed_initializer {
                    let place = u64::try_from(raw)
                        .ok()
                        .and_then(|raw| raw.checked_add(1))
                        .and_then(PlaceId::new)
                        .ok_or(Error::malformed("place position is outside its identity"))?;
                    self.plan.unavailable.push(Unavailable {
                        site: Site::Edge(edge),
                        place,
                        reason: if borrowed_initializer {
                            UnavailableReason::Uninitialized
                        } else {
                            UnavailableReason::Unrestored
                        },
                    });
                }
            }
            let block_index = index(block_id.get())?;
            let can_assembly_dispose = self
                .must_effect_out
                .get(block_index)
                .copied()
                .unwrap_or(false);
            self.assembly_disposed_scratch.clear();
            arrivals.clear();
            for active_index in (0..state.active.len()).rev() {
                let place = state.active[active_index];
                let raw = index(place.get())?;
                let region = state.regions[raw];
                if region.is_some() {
                    if self.regions.is_window_vacant(region) {
                        self.record_unrestored(Site::Edge(edge), place);
                        state.set_region(raw, RegionHandle::NONE);
                        continue;
                    }
                    let root = self
                        .root(place)?
                        .ok_or(Error::malformed("allocated home has no ownership row"))?;
                    if !root.affine {
                        continue;
                    }
                    if can_assembly_dispose
                        && self.regions.is_whole(region)
                        && self.assembly_disposed_parameters.contains(place)
                    {
                        state.set_region(raw, RegionHandle::NONE);
                        self.assembly_disposed_scratch.push(place);
                    } else {
                        arrivals.actions.clear();
                        self.dispose_with_known_need_into(
                            place,
                            region,
                            0,
                            None,
                            &mut arrivals.actions,
                        )
                        .map_err(|error| error.at(Site::Edge(edge)))?;
                        state.set_region(raw, RegionHandle::NONE);
                    }
                }
            }
            state.active.clear();
            if let Some(_flow) = &mut self.claim_flow {
                for &place in &self.assembly_disposed_scratch {
                    state.claims.retire_assembly_disposed(place);
                }
                state
                    .claims
                    .require_empty_return()
                    .map_err(|error| error.at(Site::Edge(edge)))?;
            }
            arrivals.clear();
            return Ok(());
        }
        if matches!(
            *block_terminator,
            Terminator::Crash { .. }
                | Terminator::EliminateEmpty { .. }
                | Terminator::InvokeNoNormal { .. }
                | Terminator::ExternalCompletion { .. }
        ) {
            arrivals.clear();
            return Ok(());
        }
        // Edge IDs are machine-wide and untrusted here. Index only the
        // actual local successors, never allocate up to a serialized raw ID.
        let mut target_iter = block_terminator.successor_edge_transfers();
        let mut inline_targets: [Option<(EdgeId, BlockId, &[StructuralArgument])>; 2] =
            [None, None];
        let mut inline_target_len = 0usize;
        let mut many_targets = Vec::new();
        if let Some(first) = target_iter.next() {
            if let Some(second) = target_iter.next() {
                if let Some(third) = target_iter.next() {
                    many_targets.push(first);
                    many_targets.push(second);
                    many_targets.push(third);
                    many_targets.extend(target_iter);
                } else {
                    if first.0 == second.0 {
                        return Err(Error::malformed("successor edge has two binding rosters"));
                    }
                    inline_targets[0] = Some(first);
                    inline_targets[1] = Some(second);
                    inline_target_len = 2;
                }
            } else {
                inline_targets[0] = Some(first);
                inline_target_len = 1;
            }
        }
        if !many_targets.is_empty() {
            if !many_targets.is_sorted_by_key(|(edge, _, _)| *edge) {
                many_targets.sort_by_key(|(edge, _, _)| *edge);
            }
            if many_targets.windows(2).any(|pair| pair[0].0 == pair[1].0) {
                return Err(Error::malformed("successor edge has two binding rosters"));
            }
        }
        let mut roster_iter = block_terminator.cleanup_rosters();
        let mut inline_rosters: [Option<(EdgeId, &[TerminalAffineCleanupAction])>; 2] =
            [None, None];
        let mut inline_len = 0usize;
        let mut many_rosters = Vec::new();
        if let Some(first) = roster_iter.next() {
            if let Some(second) = roster_iter.next() {
                if let Some(third) = roster_iter.next() {
                    many_rosters.push(first);
                    many_rosters.push(second);
                    many_rosters.push(third);
                    many_rosters.extend(roster_iter);
                } else {
                    inline_rosters[0] = Some(first);
                    inline_rosters[1] = Some(second);
                    inline_len = 2;
                }
            } else {
                inline_rosters[0] = Some(first);
                inline_len = 1;
            }
        }
        let roster_count = if many_rosters.is_empty() {
            inline_len
        } else {
            many_rosters.len()
        };
        arrivals.clear();
        arrivals.ensure_state_slots(roster_count);
        let ArrivalPool {
            headers,
            states,
            actions,
            borrowed_header_ends,
        } = arrivals;
        for ordinal in 0..roster_count {
            let (edge, supplied) = if many_rosters.is_empty() {
                inline_rosters[ordinal].expect("inline cleanup roster within inline_len")
            } else {
                many_rosters[ordinal]
            };
            let mut residual_budget = if bound_output {
                supplied
                    .iter()
                    .filter(|action| {
                        matches!(
                            action,
                            TerminalAffineCleanupAction::DiscardResidual(_)
                                | TerminalAffineCleanupAction::InvokeOwned(_)
                        )
                    })
                    .count()
            } else {
                usize::MAX
            };
            let outgoing = &mut states[ordinal];
            if ordinal + 1 == roster_count {
                std::mem::swap(outgoing, state);
            } else {
                outgoing.copy_from_sparse(state, &self.borrowed_roots);
            }
            let actions_start = actions.len();
            let borrowed_ends_start = borrowed_header_ends.len();
            if let Some(flow) = &self.claim_flow {
                flow.select_case(&mut outgoing.claims, &block_terminator, edge)?;
            }
            let successor = if many_targets.is_empty() {
                inline_targets[..inline_target_len]
                    .iter()
                    .flatten()
                    .copied()
                    .find(|(candidate_edge, _, _)| *candidate_edge == edge)
            } else {
                many_targets
                    .binary_search_by_key(&edge, |(candidate_edge, _, _)| *candidate_edge)
                    .ok()
                    .map(|position| many_targets[position])
            };
            self.successor = successor.map(|_| (ordinal, edge));
            let target = successor.map(|(_, target, _)| target);
            if let Some((_, target, arguments)) = successor {
                let erased = match &*block_terminator {
                    Terminator::Jump {
                        erased_arguments, ..
                    } => erased_arguments.as_slice(),
                    Terminator::Conditional {
                        when_true,
                        when_false,
                        ..
                    } => {
                        if edge == when_true.edge {
                            &when_true.erased_arguments
                        } else {
                            &when_false.erased_arguments
                        }
                    }
                    _ => &[],
                };
                self.erased_observations(outgoing, erased, Site::Edge(edge))?;
                self.capture_successor(machine, outgoing, edge, target, arguments)
                    .map_err(|error| error.at(Site::Edge(edge)))?;
            }
            let needed_slot = target.map(|target| index(target.get())).transpose()?;
            let owned_there: Option<(&EnteringTable, usize)> = match (pass, target) {
                (FrontierPass::CheckJoins(entering), Some(target)) => {
                    let target_slot = index(target.get())?;
                    if !entering.is_present(target_slot) {
                        return Err(Error::malformed("edge target has no entering frontier"));
                    }
                    Some((entering, target_slot))
                }
                _ => None,
            };
            // ownership.md: "Every return or terminal transfer from the
            // region owing restoration ... or restoration of the borrow to
            // its parent must close the window." An edge with no target
            // leaves the machine, where every loan it was lent ends, so
            // lent storage with a part still vacant there is owed back
            // incomplete. "one repaired branch does not repair another":
            // the frontier of a join is what every arrival holds.
            if target.is_none() && outgoing.has_any_non_whole() {
                for &raw in &self.borrowed_roots {
                    let region = outgoing.regions[raw];
                    if region.is_none()
                        || region == RegionHandle::WHOLE_AVAILABLE
                        || self.regions.available_static(region, &[])
                    {
                        continue;
                    }
                    let root = self.roots[raw].as_ref().expect("borrowed root row");
                    let lent = root.parameter && (root.affine || self.placed_transfers);
                    let borrowed_initializer = self.regions.initializing_at_root(region);
                    if lent || borrowed_initializer {
                        let place = u64::try_from(raw)
                            .ok()
                            .and_then(|raw| raw.checked_add(1))
                            .and_then(PlaceId::new)
                            .ok_or(Error::malformed("place position is outside its identity"))?;
                        self.plan.unavailable.push(Unavailable {
                            site: Site::Edge(edge),
                            place,
                            reason: if borrowed_initializer {
                                UnavailableReason::Uninitialized
                            } else {
                                UnavailableReason::Unrestored
                            },
                        });
                    }
                }
            }
            // A borrowed header names captured storage; it does not own a
            // value that needs cleanup. End a dead name before the next header
            // is bound, leaving its backing and all loan checks untouched.
            // A surviving use still needs a name established on every arrival.
            if !self.borrowed_headers.is_empty() {
                if outgoing.bitsets_synced
                    && self.borrowed_headers_bits.len() == outgoing.live_bits.len()
                {
                    for word_index in 0..self.borrowed_headers_bits.len() {
                        let mut mask =
                            outgoing.live_bits[word_index] & self.borrowed_headers_bits[word_index];
                        let base = word_index << 6;
                        while mask != 0 {
                            let bit = mask.trailing_zeros() as usize;
                            mask &= mask - 1;
                            let raw = base + bit;
                            let region = outgoing.regions[raw];
                            if region.is_none() {
                                continue;
                            }
                            let place = PlaceId::new(raw as u64 + 1).ok_or(Error::malformed(
                                "place position is outside its identity",
                            ))?;
                            let unused =
                                !needed_slot.is_some_and(|slot| live.contains(slot, place));
                            let forgotten = unused
                                || owned_there.is_some_and(|(entering, slot)| {
                                    entering.region_at(slot, raw).is_none()
                                });
                            if forgotten {
                                if !self.regions.available_static(region, &[]) {
                                    return Err(Error::Violation {
                                        detail: "borrowed block storage still owes restoration at its last use",
                                        site: Some(Site::Edge(edge)),
                                    });
                                }
                                if unused && target.is_some() && bound_output && pass.settled() {
                                    borrowed_header_ends.push(place);
                                }
                                outgoing.set_region(raw, RegionHandle::NONE);
                            }
                        }
                    }
                } else {
                    for place in &self.borrowed_headers {
                        let raw = index(place.get())?;
                        let region = outgoing.regions[raw];
                        if region.is_none() {
                            continue;
                        }
                        let unused = !needed_slot.is_some_and(|slot| live.contains(slot, *place));
                        let forgotten = unused
                            || owned_there.is_some_and(|(entering, slot)| {
                                entering.region_at(slot, raw).is_none()
                            });
                        if forgotten {
                            if !self.regions.available_static(region, &[]) {
                                return Err(Error::Violation {
                                    detail: "borrowed block storage still owes restoration at its last use",
                                    site: Some(Site::Edge(edge)),
                                });
                            }
                            if unused && target.is_some() && bound_output && pass.settled() {
                                borrowed_header_ends.push(*place);
                            }
                            outgoing.set_region(raw, RegionHandle::NONE);
                        }
                    }
                }
            }
            if let Some(target) = target {
                self.scratch_selectors.clear();
                outgoing
                    .residents
                    .collect_runtime_selectors(&mut self.scratch_selectors);
                if self.regions.has_runtime_selector() && outgoing.has_any_non_whole() {
                    if outgoing.bitsets_synced {
                        for (word_index, &word) in outgoing.non_whole_bits.iter().enumerate() {
                            let mut mask = word;
                            let base = word_index << 6;
                            while mask != 0 {
                                let bit = mask.trailing_zeros() as usize;
                                mask &= mask - 1;
                                let region = outgoing.regions[base + bit];
                                if region.is_some() && self.regions.has_children(region) {
                                    self.regions.collect_runtime_selectors(
                                        region,
                                        &mut self.scratch_selectors,
                                    );
                                }
                            }
                        }
                    } else {
                        for &raw in &self.borrowed_roots {
                            let region = outgoing.regions[raw];
                            if region.is_some() && self.regions.has_children(region) {
                                self.regions
                                    .collect_runtime_selectors(region, &mut self.scratch_selectors);
                            }
                        }
                        for &place in &outgoing.active {
                            let raw = index(place.get())?;
                            let region = outgoing.regions[raw];
                            if region.is_some() && self.regions.has_children(region) {
                                self.regions
                                    .collect_runtime_selectors(region, &mut self.scratch_selectors);
                            }
                        }
                    }
                }
                if !self.scratch_selectors.is_empty() {
                    let relations = self.index_relations.get_or_insert_with(|| {
                        IndexRelations::with_module_body(machine, self.body_view, self.module)
                    });
                    for &selector in &self.scratch_selectors {
                        if !relations.survives_into(selector, target) {
                            return Err(Error::unsupported(
                                "runtime-indexed vacancy crosses the definition of its selector",
                            )
                            .at(Site::Edge(edge)));
                        }
                    }
                }
            }
            // "At joins, predecessors must agree on exact live ownership and
            // open restoration obligations; repairing one branch never repairs
            // another" (`ownership.md`). An owned root an arrival holds more
            // of is made equal on its edge by discarding the difference; lent
            // storage is not this machine's to discard, so an arrival that
            // differs from the settled frontier of its target in lent storage
            // violates the join rule.
            if let Some((entering, target_slot)) = owned_there {
                for &raw in &self.lent_window_roots {
                    if !self
                        .regions
                        .eq_handles(outgoing.regions[raw], entering.region_at(target_slot, raw))
                    {
                        return Err(Error::Violation {
                            detail: "arrivals that disagree on a window open in borrowed storage",
                            site: Some(Site::Edge(edge)),
                        });
                    }
                }
            }
            if let (Some((entering, target_slot)), Some(target)) = (owned_there, target) {
                for (raw, capture) in &self.residences {
                    if !capture.carried_into(target) {
                        continue;
                    }
                    let held_root = outgoing.regions[*raw];
                    let joined_root = entering.region_at(target_slot, *raw);
                    let agrees = match (held_root.is_some(), joined_root.is_some()) {
                        (false, false) => true,
                        (true, true) => {
                            let held = self.regions.view_static(held_root, &capture.path);
                            let joined = self.regions.view_static(joined_root, &capture.path);
                            self.regions.eq_handles(held, joined)
                        }
                        _ => false,
                    };
                    if !agrees {
                        return Err(Error::Violation {
                            detail: "arrivals that disagree on a window held by a live reference",
                            site: Some(Site::Edge(edge)),
                        });
                    }
                }
            }
            let mut has_explicit_retirements = false;
            if !supplied.is_empty() {
                self.edge_explicit_retirements
                    .clear_and_resize(self.roots.len());
                for action in supplied {
                    if let TerminalAffineCleanupAction::RetireHome(place) = action {
                        if let Ok(raw) = index(place.get())
                            && raw < self.roots.len()
                        {
                            self.edge_explicit_retirements.mark(raw as u32);
                            has_explicit_retirements = true;
                        }
                    } else if let TerminalAffineCleanupAction::InvokeOwned(cleanup) = action
                        && cleanup.subject.path.is_empty()
                        && self
                            .root(cleanup.subject.place)?
                            .is_some_and(|root| root.lexical_cleanup)
                        && let Ok(raw) = index(cleanup.subject.place.get())
                        && raw < self.roots.len()
                    {
                        // A whole nominal invocation consumes the home directly. On
                        // recheck it replaces the arm exit retirement from lowering.
                        self.edge_explicit_retirements.mark(raw as u32);
                        has_explicit_retirements = true;
                    }
                }
            }
            let block_index = index(block_id.get())?;
            let can_assembly_dispose = target.is_none()
                && matches!(*block_terminator, Terminator::ReturnUnit { .. })
                && self
                    .must_effect_out
                    .get(block_index)
                    .copied()
                    .unwrap_or(false);
            self.assembly_disposed_scratch.clear();
            let mut removed_any = false;
            for active_index in (0..outgoing.active.len()).rev() {
                let place = outgoing.active[active_index];
                let raw = index(place.get())?;
                let region = outgoing.regions[raw];
                if region.is_some() {
                    let root = self
                        .root(place)?
                        .ok_or(Error::malformed("allocated home has no ownership row"))?;
                    let structural_type = root.structural_type;
                    let explicit = root.owned
                        && has_explicit_retirements
                        && self.edge_explicit_retirements.is_marked(raw as u32);
                    let pinned = target.is_some_and(|target| {
                        self.residences_at(raw)
                            .iter()
                            .any(|(_, region)| region.carried_into(target))
                    });
                    if explicit && pinned {
                        return Err(Error::Violation {
                            detail: "a reference outlives the storage it borrows",
                            site: Some(Site::Edge(edge)),
                        });
                    }
                    if self.regions.is_window_vacant(region) {
                        if explicit {
                            return Err(Error::Violation {
                                detail: "owned storage cannot retire while a whole-referent restoration window is open",
                                site: Some(Site::Edge(edge)),
                            });
                        }
                        if target.is_none() {
                            if pass.settled() {
                                self.record_unrestored(Site::Edge(edge), place);
                            }
                            outgoing.set_region(raw, RegionHandle::NONE);
                            removed_any = true;
                            continue;
                        }
                        let there =
                            owned_there.map(|(entering, slot)| entering.region_at(slot, raw));
                        if there.is_some_and(|there_handle| {
                            there_handle.is_none() || !self.regions.eq_handles(there_handle, region)
                        }) {
                            return Err(Error::Violation {
                                detail: "arrivals that disagree on a window open in owned storage",
                                site: Some(Site::Edge(edge)),
                            });
                        }
                        continue;
                    }
                    if !root.affine {
                        let unrestricted =
                            root.multiplicity == terminal_psi::StructuralMultiplicity::Unrestricted;
                        let there_region =
                            owned_there.map(|(entering, slot)| entering.region_at(slot, raw));
                        if there_region
                            .is_some_and(|there_handle| self.regions.is_window_vacant(there_handle))
                        {
                            return Err(Error::Violation {
                                detail: "arrivals that disagree on a window open in owned storage",
                                site: Some(Site::Edge(edge)),
                            });
                        }
                        // A copied descriptor still keeps its own loan alive.
                        // Retire its dead home at its establishment position,
                        // before an older backing owner can be disposed.
                        let retired_at_join = !bound_output
                            && there_region.is_some_and(RegionHandle::is_none)
                            && unrestricted;
                        if pass.settled()
                            && (explicit || retired_at_join || target.is_none())
                            && self.regions.initializing_at_root(region)
                        {
                            self.plan.unavailable.push(Unavailable {
                                site: Site::Edge(edge),
                                place,
                                reason: UnavailableReason::Uninitialized,
                            });
                        }
                        if explicit || retired_at_join {
                            erased::retire(
                                &mut outgoing.erased_sources,
                                raw,
                                region,
                                self.type_index,
                                structural_type,
                            );
                            actions.push(TerminalAffineCleanupAction::RetireHome(place));
                            outgoing.set_region(raw, RegionHandle::NONE);
                            removed_any = true;
                        } else if unrestricted
                            && let Some(there) = there_region
                            && there.is_some()
                            && !self.regions.eq_handles(there, region)
                        {
                            let intersected = self.regions.intersection(region, there);
                            if self.regions.eq_handles(intersected, there) {
                                outgoing.set_region(raw, there);
                            }
                        }
                        continue;
                    }
                    // A named destructor is itself a use at scope exit. Explicit retirements,
                    // consumed regions and join frontiers still end the home earlier.
                    let read_there = pinned
                        || needed_slot.is_some_and(|slot| live.contains(slot, place))
                        || (root.lexical_cleanup
                            && target.is_some()
                            && !self.empty_sum_payload(place, structural_type, region)?);
                    let there = owned_there.map(|(entering, slot)| entering.region_at(slot, raw));
                    let checked_need = if !read_there && target.is_some() {
                        Some(
                            self.needs_explicit_disposition(place, region)
                                .map_err(|error| error.at(Site::Edge(edge)))?,
                        )
                    } else {
                        None
                    };
                    let still_owed = checked_need.unwrap_or(false);
                    if !explicit
                        && (read_there || still_owed)
                        && !there.is_some_and(RegionHandle::is_none)
                    {
                        if let Some(there) = there
                            && there.is_some()
                            && !self.regions.eq_handles(there, region)
                        {
                            let eq_start = actions.len();
                            self.equalize_into(place, region, there, residual_budget, actions)
                                .map_err(|error| error.at(Site::Edge(edge)))?;
                            for action in &actions[eq_start..] {
                                self.restore_reference_leaves(
                                    outgoing,
                                    action.place(),
                                    action.path(),
                                    Site::Edge(edge),
                                    ReferenceExit::Ended,
                                )?;
                            }
                            let added = actions.len() - eq_start;
                            residual_budget = residual_budget.checked_sub(added).ok_or(
                                Error::malformed("affine residual partition exceeds its output"),
                            )?;
                            outgoing.set_region(raw, there);
                        }
                    } else if can_assembly_dispose
                        && self.regions.is_whole(region)
                        && self.assembly_disposed_parameters.contains(place)
                    {
                        actions.push(TerminalAffineCleanupAction::RetireHome(place));
                        outgoing.set_region(raw, RegionHandle::NONE);
                        removed_any = true;
                        self.assembly_disposed_scratch.push(place);
                    } else {
                        if pass.settled() && self.regions.initializing_at_root(region) {
                            self.plan.unavailable.push(Unavailable {
                                site: Site::Edge(edge),
                                place,
                                reason: UnavailableReason::Uninitialized,
                            });
                        }
                        let disp_start = actions.len();
                        self.dispose_with_known_need_into(
                            place,
                            region,
                            residual_budget,
                            checked_need,
                            actions,
                        )
                        .map_err(|error| error.at(Site::Edge(edge)))?;
                        let disposal = &actions[disp_start..];
                        for action in disposal {
                            if !matches!(action, TerminalAffineCleanupAction::RetireHome(_)) {
                                self.restore_reference_leaves(
                                    outgoing,
                                    action.place(),
                                    action.path(),
                                    Site::Edge(edge),
                                    ReferenceExit::Ended,
                                )?;
                            }
                        }
                        residual_budget -= disposal
                            .iter()
                            .filter(|action| {
                                matches!(
                                    action,
                                    TerminalAffineCleanupAction::DiscardResidual(_)
                                        | TerminalAffineCleanupAction::InvokeOwned(_)
                                )
                            })
                            .count();
                        if matches!(disposal, [TerminalAffineCleanupAction::DiscardRoot(p) | TerminalAffineCleanupAction::RetireHome(p)] if *p == place)
                        {
                            erased::retire(
                                &mut outgoing.erased_sources,
                                raw,
                                region,
                                self.type_index,
                                structural_type,
                            );
                        }
                        outgoing.set_region(raw, RegionHandle::NONE);
                        removed_any = true;
                    }
                } else {
                    removed_any = true;
                }
            }
            if removed_any {
                outgoing.active.retain(|&place| {
                    index(place.get()).is_ok_and(|raw| outgoing.regions[raw].is_some())
                });
            }
            // Owned cleanup on this edge calls its cleanup machine while
            // any window the edge carries is still open.
            for action in &actions[actions_start..] {
                if let TerminalAffineCleanupAction::InvokeOwned(cleanup) = action {
                    let fenced = self.fenced(
                        outgoing,
                        fences::Reach::Calls(cleanup.cleanup_machine),
                        Site::Edge(edge),
                    )?;
                    self.plan.unavailable.extend(fenced);
                }
            }
            if let Some(flow) = &mut self.claim_flow {
                flow.cleanup(&mut outgoing.claims, edge, supplied, pass.settled())
                    .map_err(|error| error.at(Site::Edge(edge)))?;
                for &place in &self.assembly_disposed_scratch {
                    outgoing.claims.retire_assembly_disposed(place);
                }
                if target.is_none() {
                    outgoing
                        .claims
                        .require_empty_return()
                        .map_err(|error| error.at(Site::Edge(edge)))?;
                }
            }
            if let Some(target) = target {
                self.establish_successor(machine, outgoing, target, Site::Edge(edge))
                    .map_err(|error| error.at(Site::Edge(edge)))?;
            }
            headers.push(ArrivalHeader {
                edge,
                target,
                actions_len: u32::try_from(actions.len() - actions_start)
                    .expect("arrival actions length fits in u32"),
                borrowed_ends_start: u32::try_from(borrowed_ends_start)
                    .expect("borrowed header ends slab offset fits in u32"),
                borrowed_ends_len: u32::try_from(borrowed_header_ends.len() - borrowed_ends_start)
                    .expect("borrowed header ends length fits in u32"),
            });
        }
        Ok(())
    }

    /// Capture every selected successor operand before disposing the old
    /// frontier. Binding destination names happens only after that cleanup,
    /// including when an edge reuses its source names or swaps two owners.
    pub(super) fn capture_successor(
        &mut self,
        machine: &TerminalMachine,
        state: &mut WorkState,
        edge: EdgeId,
        target: semantic_vocabulary::BlockId,
        arguments: &[StructuralArgument],
    ) -> Result<(), Error> {
        let active_body = self.body_view_for(machine);
        if let Some(flow) = &mut self.claim_flow {
            flow.successor_body(&mut state.claims, active_body, target, arguments)?;
        }
        let target_slot = active_body
            .block_at_identity(target)
            .ok_or(Error::malformed("successor target is outside the machine"))?;
        for (argument, parameter) in arguments
            .iter()
            .zip(active_body.block_structural_parameters(target_slot))
        {
            self.argument(
                state,
                argument,
                Site::Edge(edge),
                parameter.access == StructuralAccess::Owned,
            )?;
        }
        Ok(())
    }

    pub(super) fn establish_successor(
        &self,
        machine: &TerminalMachine,
        state: &mut WorkState,
        target: semantic_vocabulary::BlockId,
        site: Site,
    ) -> Result<(), Error> {
        let active_body = self.body_view_for(machine);
        let target_slot = active_body
            .block_at_identity(target)
            .ok_or(Error::malformed("successor target is outside the machine"))?;
        let target_parameters = active_body.block_structural_parameters(target_slot);
        // No surviving obligation may be overwritten by a destination name.
        // Check the whole telescope before installing any of its values.
        for parameter in target_parameters {
            if self
                .root(parameter.place)?
                .is_some_and(|root| root.owned && root.affine)
                && state.regions[index(parameter.place.get())?].is_some()
            {
                return Err(Error::malformed(
                    "structural successor overwrites an allocated owner",
                ));
            }
        }
        for parameter in target_parameters {
            self.establish(state, parameter.place, true, site)?;
        }
        Ok(())
    }

    pub(super) fn establish(
        &self,
        state: &mut WorkState,
        place: PlaceId,
        initialized: bool,
        site: Site,
    ) -> Result<(), Error> {
        let Some(root) = self.root(place)? else {
            return Ok(());
        };
        if let Some(Some(retired)) = state.erased_sources.get_mut(index(place.get())?) {
            *retired = false;
        }
        state.residents.handoff(place, &[], site)?;
        let raw = index(place.get())?;
        if root.owned && state.regions[raw].is_none() {
            state.active.push(place);
        }
        state.set_region(raw, RegionHandle::from_bool(initialized));
        Ok(())
    }

    fn record_unrestored(&mut self, site: Site, place: PlaceId) {
        if !self.plan.unavailable.iter().any(|existing| {
            existing.site == site
                && existing.place == place
                && existing.reason == UnavailableReason::Unrestored
        }) {
            self.plan.unavailable.push(Unavailable {
                site,
                place,
                reason: UnavailableReason::Unrestored,
            });
        }
    }

    pub(super) fn storage_use(
        &mut self,
        state: &WorkState,
        used: terminal_psi::StructuralStorageUse<'_>,
        site: Site,
    ) -> Result<(), Error> {
        use terminal_psi::StructuralStorageUse;
        match used {
            StructuralStorageUse::Place(root) => self.read(state, root, &[], site),
            // An element observation retains its descriptor, just like a
            // length read. The descriptor owns no elements; bounds and backing
            // authority are checked by their separate storage and loan judgments.
            StructuralStorageUse::Projection(projection)
            | StructuralStorageUse::Element {
                descriptor: projection,
                ..
            } => {
                if self.root(projection.root)?.is_none() {
                    return Ok(());
                }
                // Field operands retain a final selector outside their common
                // source path. Reading the parent instead would require moved
                // siblings to be live and would lose this exact observation.
                let (path, _) =
                    self.observed_field(projection.root, projection.path, projection.field)?;
                self.read(state, projection.root, &path, site)
            }
            StructuralStorageUse::Canonical { root, path }
            | StructuralStorageUse::ObservedField { root, path, .. } => {
                let path = static_path(path);
                self.read(state, root, &path, site)
            }
            StructuralStorageUse::Type(_) => Ok(()),
        }
    }
}
