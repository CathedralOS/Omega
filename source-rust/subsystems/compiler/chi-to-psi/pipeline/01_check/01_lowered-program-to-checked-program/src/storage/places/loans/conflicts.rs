// Checks retained loans against operation, terminator, cleanup, and
// successor-edge storage uses to detect conflicting observations, mutations,
// and premature releases.

use super::site_effects::*;
use super::*;
use semantic_vocabulary::StructuralPlaceKind;

impl<'a> super::super::Storage<'a> {
    /// A retained loan constrains every use of its backing until its actual
    /// carriers are disposed, even after their last observation. Future-use
    /// liveness can propose a release, but cannot itself return custody.
    /// Only an authenticated transported descriptor may use an exclusive
    /// loan; a shared loan permits observation but no write through any alias.
    pub(super) fn uses_retained_loan(
        &self,
        references: &mut super::super::DescriptorAnalysis<'a>,
        loan_index: usize,
        loan: &Formed,
        formed: &[Formed],
        post_loans: &PostRetentionLoanIndex<'_>,
        cleanup_cohorts: &CleanupCohorts,
        prepared: &mut PreparedSiteEffects,
        events: &mut Vec<(usize, u32, LoanCheckEvent)>,
        prove_distinct: &mut impl FnMut(
            ProgramPoint,
            IndexRelation,
            IndexSelector,
            IndexSelector,
        ) -> Checked<bool>,
    ) -> Checked<Option<(Construct, LoanConflict, Option<RetainedAccess>)>> {
        let Some(lifetime) = &loan.lifetime else {
            return Ok(None);
        };
        events.clear();
        let release_maps = [&lifetime.authorized, &lifetime.surviving];
        let total_release_positions: usize = release_maps.iter().map(|map| map.len()).sum();
        if prepared.release_ops.len() <= total_release_positions {
            for (release_idx, release) in prepared.release_ops.iter().enumerate() {
                if release_maps.iter().any(|map| {
                    map.get(&release.at)
                        .is_some_and(|names| names.contains(&release.descriptor))
                }) {
                    events.push((
                        release.block_idx,
                        release.pos,
                        LoanCheckEvent::Release { release_idx },
                    ));
                }
            }
        } else {
            for map in release_maps {
                for (&at, names) in map {
                    if names.is_empty() {
                        continue;
                    }
                    let Some(block_idx) = prepared.block_index(at.0) else {
                        continue;
                    };
                    if let Ok(release_idx) = prepared
                        .release_ops
                        .binary_search_by_key(&(block_idx, at.1), |release| {
                            (release.block_idx, release.pos)
                        })
                    {
                        let release = &prepared.release_ops[release_idx];
                        if names.contains(&release.descriptor) {
                            events.push((block_idx, at.1, LoanCheckEvent::Release { release_idx }));
                        }
                    }
                }
            }
        }
        let push_position =
            |at: terminal_semantics::descriptor_lifetimes::DescriptorPosition,
             events: &mut Vec<(usize, u32, LoanCheckEvent)>| {
                let Some(block_idx) = prepared.block_index(at.0) else {
                    return;
                };
                let op_count = self.lowered.blocks[block_idx].operations.len();
                let operation_index = at.1 as usize;
                if operation_index < op_count {
                    events.push((block_idx, at.1, LoanCheckEvent::Operation));
                } else if operation_index == op_count {
                    events.push((block_idx, at.1, LoanCheckEvent::Terminator));
                }
            };
        for &at in &lifetime.live {
            push_position(at, events);
        }
        for (&at, names) in &lifetime.surviving {
            if !names.is_empty() {
                push_position(at, events);
            }
        }
        for &site in cleanup_cohorts.sites_for_loan(loan_index) {
            let block_idx = site.block_idx as usize;
            let term_pos = crate::position(
                self.lowered.blocks[block_idx].operations.len(),
                self.machine,
            )?;
            events.push((
                block_idx,
                term_pos,
                LoanCheckEvent::Cleanup {
                    edge_pos: site.edge_pos as usize,
                    edge: site.edge,
                    ordinal: site.ordinal,
                    action_idx: site.action_idx as usize,
                },
            ));
        }
        if events.len() > 1 {
            if !events.is_sorted() {
                events.sort_unstable();
            }
            events.dedup();
        }
        for &(block_idx, position, event) in events.iter() {
            let block = &self.lowered.blocks[block_idx];
            let at = (block.id, position);
            match event {
                LoanCheckEvent::Release { release_idx } => {
                    let concerns = prepared.release_ops[release_idx].concerns;
                    for &child_idx in post_loans.holding_at(at) {
                        let child = &formed[child_idx];
                        if self.may_descend(child, loan, formed, post_loans.by_obligation)? {
                            return Ok(Some((concerns, LoanConflict::ReleaseBeforeChildren, None)));
                        }
                    }
                }
                LoanCheckEvent::Operation => {
                    let effects =
                        prepared.operation_effects(self, references, block_idx, position)?;
                    let concerns = effects.concerns;
                    for (place, backing, touch) in &effects.touches {
                        if let Some(conflict) = self.prepared_conflict(
                            references,
                            loan,
                            formed,
                            post_loans,
                            place,
                            backing,
                            *touch,
                            at,
                            prove_distinct,
                        )? {
                            // Record the exact touch that conflicted. An instruction can
                            // read one field and write another, or have several operands.
                            let access = lifetime.surviving.get(&at).and_then(|holders| {
                                // Upgrading a borrow requests permission to write. No write has occurred.
                                let holder = holders.first()?;
                                (holders.len() == 1 && !matches!(touch, Touch::CallUpgrade)).then(
                                    || RetainedAccess {
                                        holder: holder.clone(),
                                        target: place.descriptor_location(),
                                    },
                                )
                            });
                            return Ok(Some((concerns, conflict, access)));
                        }
                    }
                }
                LoanCheckEvent::Terminator => {
                    let effects =
                        prepared.terminator_effects(self, references, block_idx, position)?;
                    let concerns = effects.concerns;
                    for (place, backing, touch) in &effects.touches {
                        if let Some(conflict) = self.prepared_conflict(
                            references,
                            loan,
                            formed,
                            post_loans,
                            place,
                            backing,
                            *touch,
                            at,
                            prove_distinct,
                        )? {
                            return Ok(Some((concerns, conflict, None)));
                        }
                    }
                }
                LoanCheckEvent::Cleanup {
                    edge_pos,
                    edge,
                    ordinal,
                    action_idx,
                } => {
                    let concerns = Construct::Edge(edge);
                    let effects = prepared.cleanup_effects(
                        self, references, block_idx, edge_pos, edge, ordinal, action_idx,
                    )?;
                    if competing_borrows(
                        self,
                        loan.access,
                        &loan.lineage,
                        ReferenceAccess::Mutable,
                        &effects.cleaned,
                    )
                    .is_some()
                        && !self.returned_borrow_leaves_private_carrier(
                            loan,
                            &block.terminator,
                            (edge, ordinal),
                            effects,
                            cleanup_cohorts,
                        )
                    {
                        return Ok(Some((concerns, LoanConflict::ChangeWhileBorrowed, None)));
                    }
                    if let Some(accesses) = &effects.accesses {
                        for (raw, backing, access) in accesses {
                            if competing_borrows(self, loan.access, &loan.lineage, *access, backing)
                                .is_some()
                                && ((access.is_exclusive() && !loan.access.is_exclusive())
                                    || !self.authorized_cleanup_reference(
                                        loan,
                                        raw,
                                        edge,
                                        ordinal,
                                        formed,
                                        post_loans.by_obligation,
                                        cleanup_cohorts,
                                    )?)
                            {
                                return Ok(Some((
                                    concerns,
                                    if access.is_exclusive() {
                                        LoanConflict::ChangeWhileBorrowed
                                    } else {
                                        LoanConflict::ObserveWhileExclusive
                                    },
                                    None,
                                )));
                            }
                        }
                    }
                }
            }
        }
        Ok(None)
    }

    /// Whether one prepared storage effect at `at` conflicts with a retained
    /// loan: a read of exclusively lent storage, or a change of lent storage,
    /// not made through a descriptor the loan authorizes.
    pub(super) fn prepared_conflict(
        &self,
        references: &mut super::super::DescriptorAnalysis<'a>,
        loan: &Formed,
        formed: &[Formed],
        post_loans: &PostRetentionLoanIndex<'_>,
        place: &super::super::Lineage,
        backing: &LoanRegion,
        touch: Touch,
        at: terminal_semantics::descriptor_lifetimes::DescriptorPosition,
        prove_distinct: &mut impl FnMut(
            ProgramPoint,
            IndexRelation,
            IndexSelector,
            IndexSelector,
        ) -> Checked<bool>,
    ) -> Checked<Option<LoanConflict>> {
        // A provider view stored in local storage is reached by reading the
        // reference slot that holds it. The provider permission has no
        // address, so the slot read is the use the caller's own loans see:
        // a retained exclusive loan of the holder still excludes it.
        if matches!(touch, Touch::Read | Touch::Change)
            && backing.has_provider()
            && let Some(referent) = place
                .segments
                .iter()
                .position(|segment| *segment == DescriptorPathSegment::Referent)
        {
            let carrier = super::super::Lineage {
                root: place.root,
                segments: place.segments[..referent].to_vec(),
            };
            let slot = LoanRegion::storage_only(Backing::direct(carrier.clone()));
            if let Some(conflict) = self.prepared_conflict(
                references,
                loan,
                formed,
                post_loans,
                &carrier,
                &slot,
                Touch::Read,
                at,
                prove_distinct,
            )? {
                return Ok(Some(conflict));
            }
        }
        let access = match touch {
            Touch::Read | Touch::AtomicChange => ReferenceAccess::Shared,
            Touch::Change | Touch::Replace | Touch::CallUpgrade | Touch::NativeWrite => {
                ReferenceAccess::Mutable
            }
        };
        if competing_borrows(self, loan.access, &loan.lineage, access, backing).is_none()
            // A scalar native write frame covers its allocation. The address
            // used to form it cannot narrow the effect back to one window.
            || (touch != Touch::NativeWrite
                && self.proved_distinct_elements(&loan.lineage, backing, at, prove_distinct)?)
            || (touch == Touch::Read && self.reserved_before_use(loan, at)?)
        {
            return Ok(None);
        }
        if touch == Touch::Replace && self.replacing_spares_stored_payload(loan, place) {
            return Ok(None);
        }
        // Releasing a view descriptor reads and vacates only its own slot,
        // ending that descriptor's permission. A loan already taken from the
        // lender behind it, rather than from the descriptor, is not its child
        // and covers none of the slot's bytes.
        if matches!(touch, Touch::Read | Touch::Change)
            && loan.lender == Lender::Incoming
            && self.releases_view_slot(at, place)
            && self.replacing_spares_stored_payload(loan, place)
        {
            return Ok(None);
        }
        if matches!(touch, Touch::Read | Touch::Change | Touch::Replace)
            && let Some((DescriptorPathSegment::Referent, before)) = place.segments.split_last()
            && backing.is_pure_storage()
            && let Some(touched) = backing.storage()
            && post_loans.formed_at(at).iter().any(|&loan_index| {
                let argument = &formed[loan_index];
                argument
                    .from
                    .as_ref()
                    .and_then(terminal_semantics::descriptor_results::DescriptorContentsQuery::exact_location)
                    .is_some_and(|slot| slot.root == place.root && slot.path == before)
                    && self.borrows_stored_input_through(references, argument, loan)
                    && argument.lineage.is_pure_storage()
                    && argument
                        .lineage
                        .storage()
                        .is_some_and(|target| target.same_single_region(touched))
            })
        {
            return Ok(None);
        }
        // A use through the holder of a stored view's payload loan touches
        // that payload, not the captured element whose field holds the view.
        if matches!(touch, Touch::Read | Touch::Change | Touch::Replace)
            && !place.segments.contains(&DescriptorPathSegment::Referent)
            && post_loans.holding_at(at).iter().any(|&loan_index| {
                let payload = &formed[loan_index];
                payload.lifetime.as_ref().is_some_and(|life| {
                    life.authorized
                        .get(&at)
                        .is_some_and(|names| names.contains(&DescriptorLocation::whole(place.root)))
                }) && (touch == Touch::Read || payload.access.is_exclusive())
                    && self.borrows_stored_view_through(
                        payload,
                        loan,
                        formed,
                        post_loans.by_obligation,
                    )
            })
        {
            return Ok(None);
        }
        let conflict = match touch {
            // A scalar address argument carries no reference loan. Any proven
            // overlapping live loan conflicts with this write through it.
            Touch::NativeWrite => return Ok(Some(LoanConflict::ChangeWhileBorrowed)),
            Touch::Read => LoanConflict::ObserveWhileExclusive,
            Touch::Change | Touch::Replace | Touch::CallUpgrade | Touch::AtomicChange => {
                LoanConflict::ChangeWhileBorrowed
            }
        };
        // A shared parent may be suspended by an explicitly upgraded child.
        // Only the child's live exclusive descriptor can perform that write.
        let exclusive_descendant =
            matches!(touch, Touch::Change | Touch::Replace) && !loan.access.is_exclusive();
        Ok((!self.authorized_reference(
            references,
            loan,
            place,
            at,
            formed,
            post_loans,
            exclusive_descendant,
        )?)
        .then_some(conflict))
    }

    // Returning a value transfers its retained borrow before private cleanup. A
    // descriptor in an owned input can be disposed there while the result keeps
    // the original referent. Writes to that referent still conflict.
    pub(super) fn returned_borrow_leaves_private_carrier(
        &self,
        loan: &Formed,
        terminator: &terminal_psi::Terminator,
        action: (EdgeId, u32),
        effects: &PreparedCleanupEffects,
        cohorts: &CleanupCohorts,
    ) -> bool {
        let terminal_psi::Terminator::ReturnStructural { source, .. } = terminator else {
            return false;
        };
        let (Some(carrier), Some(lent), Some(cleaned)) = (
            loan.from.as_ref().and_then(
                terminal_semantics::descriptor_results::DescriptorContentsQuery::exact_location,
            ),
            loan.lineage
                .is_pure_storage()
                .then(|| loan.lineage.storage())
                .flatten(),
            effects
                .cleaned
                .is_pure_storage()
                .then(|| effects.cleaned.storage())
                .flatten(),
        ) else {
            return false;
        };
        let (Some(lent), Some(cleaned)) = (lent.single_place(), cleaned.single_place()) else {
            return false;
        };
        if effects.accesses.is_some()
            || loan.lender != Lender::Incoming
            || !self.lowered.structural_parameters.iter().any(|parameter| {
                parameter.place == carrier.root && parameter.access == StructuralAccess::Owned
            })
            || carrier.path.contains(&DescriptorPathSegment::Referent)
            || cleaned.root != carrier.root
            || !carrier.path.starts_with(&cleaned.segments)
            || lent.root != carrier.root
            || !lent
                .segments
                .strip_prefix(carrier.path.as_slice())
                .is_some_and(|suffix| suffix.first() == Some(&DescriptorPathSegment::Referent))
        {
            return false;
        }
        cohorts
            .entries_for_action(action)
            .iter()
            .find(|entry| entry.obligation == loan.obligation)
            .is_some_and(|entry| {
                !entry.cohort.surviving.is_empty()
                    && entry
                        .cohort
                        .surviving
                        .iter()
                        .all(|name| name.root == *source)
            })
    }

    pub(super) fn cleanup_cohorts(
        &self,
        formed: &[Formed],
        flow: &[((semantic_vocabulary::EdgeId, u32), DescriptorFlowStep)],
        header_ends: &[BorrowedHeaderEnd],
    ) -> Checked<CleanupCohorts> {
        let mut rosters = Vec::new();
        for (block_idx, block) in self.lowered.blocks.iter().enumerate() {
            let at = (
                block.id,
                crate::position(block.operations.len(), self.machine)?,
            );
            for (edge_pos, (edge, actions)) in block.terminator.cleanup_rosters().enumerate() {
                if actions.is_empty() {
                    continue;
                }
                let mut killed = Vec::with_capacity(actions.len());
                for action in actions {
                    killed.push(
                        self.stored_at(action.place(), action.path(), Construct::Edge(edge))?
                            .descriptor_location()
                            .ok_or_else(|| {
                                self.foreign(
                                    Construct::Edge(edge),
                                    "cleanup consumption has no exact carrier spelling",
                                )
                            })?,
                    );
                }
                rosters.push((block_idx, edge_pos, edge, at, killed));
            }
        }
        let mut raw_by_loan: Vec<(u32, CleanupLoanSite)> = Vec::new();
        let mut raw_by_action: Vec<((EdgeId, u32), CleanupEntry)> = Vec::new();
        for (block_idx, edge_pos, edge, at, killed) in &rosters {
            let ended = header_ends
                .binary_search_by_key(edge, |end| end.edge)
                .ok()
                .map(|position| &header_ends[position]);
            for (loan_index, loan) in formed.iter().enumerate() {
                let Some(life) = &loan.lifetime else {
                    continue;
                };
                let surviving_at = life.surviving.get(at);
                let authorized_at = life.authorized.get(at);
                if !surviving_at.is_some_and(|set| !set.is_empty())
                    && !authorized_at.is_some_and(|set| !set.is_empty())
                {
                    continue;
                }
                let mut surviving = surviving_at.cloned().unwrap_or_default();
                let mut authorized = authorized_at.cloned().unwrap_or_default();
                // Ancestor liveness already includes every surviving descendant.
                if let Some(end) = ended.filter(|end| !holds(life, &end.target)) {
                    let live = |name: &DescriptorLocation| {
                        !name.path.is_empty() || !end.places.contains(&name.root)
                    };
                    surviving.retain(live);
                    authorized.retain(live);
                }
                for (action_idx, consumed) in killed.iter().enumerate() {
                    if surviving.is_empty() && authorized.is_empty() {
                        break;
                    }
                    let ordinal = crate::position(action_idx, self.machine)?;
                    if !surviving.is_empty() {
                        raw_by_loan.push((
                            loan_index as u32,
                            CleanupLoanSite {
                                edge: *edge,
                                block_idx: *block_idx as u32,
                                edge_pos: *edge_pos as u32,
                                ordinal,
                                action_idx: action_idx as u32,
                            },
                        ));
                    }
                    let action_key = (*edge, ordinal);
                    let entry = CleanupEntry {
                        obligation: loan.obligation,
                        cohort: CleanupCohort {
                            surviving: surviving.clone(),
                            authorized: authorized.clone(),
                        },
                    };
                    raw_by_action.push((action_key, entry));
                    if let Ok(flow_index) = flow.binary_search_by_key(&action_key, |(key, _)| *key)
                    {
                        let step = &flow[flow_index].1;
                        // A payload formation is not a carrier transfer. Both
                        // rosters follow authority derivations, with MAY union
                        // and MUST requiring every inverse source spelling.
                        surviving = step.transport_authority(&surviving, true);
                        authorized = step.transport_authority(&authorized, false);
                    }
                    surviving.retain(|name| !consumed.contains(name));
                    authorized.retain(|name| !consumed.contains(name));
                }
            }
        }
        Ok(CleanupCohorts::from_action_entries(
            formed.len(),
            raw_by_loan,
            raw_by_action,
        ))
    }

    pub(super) fn authorized_cleanup_reference(
        &self,
        loan: &Formed,
        raw: &super::super::Lineage,
        edge: semantic_vocabulary::EdgeId,
        ordinal: u32,
        formed: &[Formed],
        by_obligation: &[Option<usize>],
        cohorts: &CleanupCohorts,
    ) -> Checked<bool> {
        let Some(crossing) = raw
            .segments
            .iter()
            .rposition(|segment| *segment == terminal_check_tables::bindings::Segment::Referent)
        else {
            return Ok(false);
        };
        let descriptor = DescriptorLocation::captured(raw.root, &raw.segments[..crossing])
            .ok_or_else(|| {
                self.foreign(
                    Construct::Edge(edge),
                    "cleanup access has no retained descriptor identity",
                )
            })?;
        let entries = cohorts.entries_for_action((edge, ordinal));
        if entries.is_empty() {
            return Ok(false);
        }
        for entry in entries {
            if entry.cohort.surviving.is_empty() || !entry.cohort.authorized.contains(&descriptor) {
                continue;
            }
            if entry.obligation == loan.obligation {
                return Ok(true);
            }
            let candidate = self.loan_parent(
                entry.obligation,
                formed,
                by_obligation,
                Construct::Edge(edge),
            )?;
            if self.descends(candidate, loan, formed, by_obligation)? {
                return Ok(true);
            }
        }
        // When a cleanup subject holds a joined reference (e.g. a match result
        // carrying a mutable reference from one of several arms), no single
        // arm's loan is MUST-authorized on every incoming edge. Mirror
        // `authorized_reference`: if every surviving loan carrying `descriptor`
        // that can govern `loan`'s use is `loan` or descends from it (with at
        // least one), then on every path where `loan` is live this cleanup
        // accesses through it.
        let mut relevant = false;
        let mut all_governed = true;
        for entry in entries {
            if !entry.cohort.surviving.contains(&descriptor) {
                continue;
            }
            let candidate = self.loan_parent(
                entry.obligation,
                formed,
                by_obligation,
                Construct::Edge(edge),
            )?;
            if !candidate.can_govern_same_use(self, loan) {
                continue;
            }
            relevant = true;
            if candidate.obligation != loan.obligation
                && !self.descends(candidate, loan, formed, by_obligation)?
                && !self.descends_from_recurring_sibling(candidate, loan, formed, by_obligation)?
            {
                all_governed = false;
                break;
            }
        }
        Ok(relevant && all_governed)
    }

    pub(super) fn cleanup_reference_accesses(
        &self,
        references: &mut super::super::DescriptorAnalysis<'a>,
        edge: semantic_vocabulary::EdgeId,
        ordinal: u32,
        cleanup: &terminal_psi::OwnedCleanupInvocation,
    ) -> Checked<Vec<(super::super::Lineage, LoanRegion, ReferenceAccess)>> {
        let concerns = Construct::Edge(edge);
        let mut accesses = self
            .cleanup_writes_for_edge_ordinal(edge, ordinal)
            .iter()
            .filter(|write| write.content == terminal_check_tables::bindings::Content::Overwritten)
            .map(|write| {
                (
                    super::super::Lineage {
                        root: write.captured.root,
                        segments: write.captured.path.clone(),
                    },
                    LoanRegion::storage_only(Backing::direct(super::super::Lineage {
                        root: write.backing.root,
                        segments: write.backing.path.clone(),
                    })),
                    ReferenceAccess::Mutable,
                )
            })
            .collect::<Vec<_>>();
        let root = self
            .lowered
            .structural_place_type(cleanup.subject.place)
            .ok_or_else(|| self.foreign(concerns, "cleanup subject has no type"))?;
        let inventory = terminal_semantics::descriptor_results::DescriptorSlotKind::References
            .inventory_indexed(
                self.type_index,
                cleanup.subject.place,
                cleanup.structural_type,
            )
            .ok_or_else(|| {
                if self.type_index.find(cleanup.structural_type).is_none() {
                    self.foreign(concerns, "cleanup subject type is absent")
                } else {
                    self.unsupported(concerns, "cleanup has no finite reference access inventory")
                }
            })?;
        let (block, before) = self.graph.locate(ProgramPoint::BeforeCleanup {
            edge,
            action_ordinal: ordinal,
        })?;
        let position = (block, crate::position(before, self.machine)?);
        for leaf in inventory.slots {
            let path = self
                .type_index
                .descriptor_path(cleanup.structural_type, &leaf.path)
                .ok_or_else(|| self.foreign(concerns, "cleanup reference access is untyped"))?;
            let mut actual = cleanup.subject.path.clone();
            actual.extend(path);
            actual.push(terminal_psi::StructuralPathSegment::Referent);
            if !terminal_semantics::reference_source_projection_accessible(
                self.type_index,
                root,
                terminal_psi::StructuralMultiplicity::Affine,
                StructuralAccess::Owned,
                &actual,
                StructuralAccess::SharedBorrow,
            ) {
                continue;
            }
            let raw = self.stored_at(cleanup.subject.place, &actual, concerns)?;
            let mut descriptor = raw
                .descriptor_location()
                .ok_or_else(|| self.foreign(concerns, "cleanup read has no exact captured path"))?;
            if descriptor.path.pop() != Some(DescriptorPathSegment::Referent) {
                return Err(self.foreign(concerns, "cleanup reference has no final referent"));
            }
            let owner = terminal_psi::InvocationOwner::Cleanup {
                edge,
                action_ordinal: ordinal,
            };
            let access = references
                .provider_access_at_invocation(
                    self.module,
                    self.lowered,
                    position,
                    owner,
                    &descriptor,
                )
                .map_err(|reason| self.loan_source_refusal(concerns, reason))?;
            let backing = match access {
                Some(access) => LoanRegion::provider_only(access),
                None => {
                    let Some(backing) =
                        self.optional_cleanup_backing(references, &raw, edge, ordinal, concerns)?
                    else {
                        continue;
                    };
                    LoanRegion::storage_only(backing)
                }
            };
            accesses.push((raw, backing, ReferenceAccess::Shared));
        }
        Ok(accesses)
    }

    pub(super) fn authorized_reference(
        &self,
        references: &mut super::super::DescriptorAnalysis<'a>,
        loan: &Formed,
        place: &super::super::Lineage,
        at: terminal_semantics::descriptor_lifetimes::DescriptorPosition,
        formed: &[Formed],
        post_loans: &PostRetentionLoanIndex<'_>,
        exclusive_descendant: bool,
    ) -> Checked<bool> {
        let crossing = place
            .segments
            .iter()
            .rposition(|step| *step == terminal_check_tables::bindings::Segment::Referent);
        let mut candidates_places = Vec::with_capacity(3);
        let is_view_descriptor = match self.shape(place, Construct::Machine)? {
            super::super::Shape::View => true,
            super::super::Shape::Typed(owner) => self.type_index.is_descriptor(owner),
            super::super::Shape::ArrayWindow { .. }
            | super::super::Shape::Scalar(_)
            | super::super::Shape::Atomic(_)
            | super::super::Shape::Payload(_) => false,
        };
        let view_crossing = self
            .type_index
            .view_element_descriptor_prefix(
                self.root_type(place.root, Construct::Machine)?,
                &place.segments,
            )
            .map_err(|reason| self.foreign(Construct::Machine, reason))?;
        if let Some(crossing) = crossing {
            candidates_places.push(super::super::Lineage {
                root: place.root,
                segments: place.segments[..crossing].to_vec(),
            });
            if let Some(view_crossing) = view_crossing
                && view_crossing > crossing
            {
                candidates_places.push(super::super::Lineage {
                    root: place.root,
                    segments: place.segments[..view_crossing].to_vec(),
                });
            } else if is_view_descriptor {
                candidates_places.push(place.clone());
            }
        } else if let Some(crossing) = view_crossing {
            candidates_places.push(super::super::Lineage {
                root: place.root,
                segments: place.segments[..crossing].to_vec(),
            });
            // A view stored in a field of a captured element, such as
            // `records` of the captured `partitions[selected]`, is reached
            // through that element. The loan the captured element carries
            // lends the storage holding the descriptor, so it authorizes
            // indexing through it.
            if crossing != 0
                && self.incoming(place.root).is_some()
                && matches!(
                    self.root_kind(place.root, Construct::Machine)?,
                    StructuralPlaceKind::BlockParameter { .. }
                )
            {
                candidates_places.push(super::super::Lineage {
                    root: place.root,
                    segments: Vec::new(),
                });
            }
        } else {
            if is_view_descriptor {
                candidates_places.push(place.clone());
            }
            if self.incoming(place.root).is_some()
                && matches!(
                    self.root_kind(place.root, Construct::Machine)?,
                    StructuralPlaceKind::BlockParameter { .. }
                )
            {
                let root_place = super::super::Lineage {
                    root: place.root,
                    segments: Vec::new(),
                };
                if !candidates_places.contains(&root_place) {
                    candidates_places.push(root_place);
                }
            }
        }
        if candidates_places.is_empty() {
            return Ok(false);
        }
        let holding = post_loans.holding_at(at);
        let concerns = Construct::Obligation(loan.obligation);
        for candidate_place in candidates_places {
            let Some(descriptor) = candidate_place.descriptor_location() else {
                let query = self.lineage_contents_query(&candidate_place, concerns)?;
                let candidates = holding.iter().filter_map(|&loan_index| {
                    let loan = &formed[loan_index];
                    loan.lifetime.as_ref().map(|life| (loan.obligation, life))
                });
                match terminal_semantics::borrowed_contents_loan_sources(
                    self.module,
                    self.lowered,
                    references,
                    at,
                    &query,
                    candidates,
                ) {
                    Ok(terminal_semantics::BorrowedLoanSources::Single(
                        terminal_semantics::BorrowedLoanSource::Loan(identity),
                    )) => {
                        let candidate =
                            self.loan_parent(identity, formed, post_loans.by_obligation, concerns)?;
                        if (!exclusive_descendant || candidate.access.is_exclusive())
                            && (candidate.obligation == loan.obligation
                                || self.descends(
                                    candidate,
                                    loan,
                                    formed,
                                    post_loans.by_obligation,
                                )?
                                || self.descends_from_recurring_sibling(
                                    candidate,
                                    loan,
                                    formed,
                                    post_loans.by_obligation,
                                )?)
                        {
                            return Ok(true);
                        }
                    }
                    Ok(terminal_semantics::BorrowedLoanSources::Selected(choice))
                        if self.selected_choice_authorizes(
                            &choice,
                            loan,
                            formed,
                            post_loans.by_obligation,
                            exclusive_descendant,
                            concerns,
                        )? =>
                    {
                        return Ok(true);
                    }
                    Ok(
                        terminal_semantics::BorrowedLoanSources::Single(..)
                        | terminal_semantics::BorrowedLoanSources::Incoming(..)
                        | terminal_semantics::BorrowedLoanSources::Selected(..),
                    )
                    | Err(_) => {}
                }
                continue;
            };
            let resolved = descriptor
                .path
                .contains(&DescriptorPathSegment::Referent)
                .then(|| references.location(self.machine, at, &descriptor))
                .flatten()
                .filter(|resolved| resolved != &descriptor);
            let matches_descriptor =
                |names: &terminal_semantics::descriptor_results::FlatIdSet<DescriptorLocation>| {
                    names.contains(&descriptor)
                        || resolved
                            .as_ref()
                            .is_some_and(|resolved_location| names.contains(resolved_location))
                };
            for &candidate_idx in holding {
                let candidate = &formed[candidate_idx];
                if exclusive_descendant && !candidate.access.is_exclusive() {
                    continue;
                }
                if candidate.lifetime.as_ref().is_some_and(|life| {
                    life.surviving
                        .get(&at)
                        .is_some_and(|names| !names.is_empty())
                        && life.authorized.get(&at).is_some_and(&matches_descriptor)
                }) && (candidate.obligation == loan.obligation
                    || self.descends(candidate, loan, formed, post_loans.by_obligation)?
                    || self.descends_from_recurring_sibling(
                        candidate,
                        loan,
                        formed,
                        post_loans.by_obligation,
                    )?)
                {
                    return Ok(true);
                }
            }
            let candidates = holding.iter().filter_map(|&loan_index| {
                let loan = &formed[loan_index];
                loan.lifetime.as_ref().map(|life| (loan.obligation, life))
            });
            // Most accesses have one loan authorized on every incoming edge.
            // Ask which borrow the value carries only when those edges differ.
            if !candidates
                .clone()
                .any(|(_, life)| life.surviving.get(&at).is_some_and(&matches_descriptor))
            {
                continue;
            }
            let query_descriptor = resolved.as_ref().unwrap_or(&descriptor);
            let Ok(terminal_semantics::BorrowedLoanSources::Selected(choice)) =
                terminal_semantics::borrowed_loan_sources(
                    self.module,
                    self.lowered,
                    references,
                    at,
                    query_descriptor,
                    candidates,
                )
            else {
                continue;
            };
            if self.selected_choice_authorizes(
                &choice,
                loan,
                formed,
                post_loans.by_obligation,
                exclusive_descendant,
                concerns,
            )? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn selected_choice_authorizes(
        &self,
        choice: &terminal_semantics::descriptor_lifetimes::DescriptorLoanChoice,
        loan: &Formed,
        formed: &[Formed],
        by_obligation: &[Option<usize>],
        exclusive_descendant: bool,
        concerns: Construct,
    ) -> Checked<bool> {
        let mut relevant = false;
        let mut all_governed = true;
        for identity in choice.loans() {
            let candidate = self.loan_parent(identity, formed, by_obligation, concerns)?;
            if choice.includes_incoming() && candidate.lender != Lender::Incoming {
                all_governed = false;
                break;
            }
            if !candidate.can_govern_same_use(self, loan) {
                continue;
            }
            if exclusive_descendant && !candidate.access.is_exclusive() {
                all_governed = false;
                break;
            }
            relevant = true;
            if candidate.obligation != loan.obligation
                && !self.descends(candidate, loan, formed, by_obligation)?
                && !self.descends_from_recurring_sibling(candidate, loan, formed, by_obligation)?
            {
                all_governed = false;
                break;
            }
        }
        Ok(relevant && all_governed)
    }

    /// Translate a `Lineage` containing runtime array/view indices into a
    /// `DescriptorContentsQuery` so descriptor authorization works uniformly
    /// for references and views stored inside runtime-indexed collections.
    pub(super) fn lineage_contents_query(
        &self,
        place: &super::super::Lineage,
        concerns: Construct,
    ) -> Checked<terminal_semantics::descriptor_results::DescriptorContentsQuery> {
        self.lineage_contents_query_with(place, false, concerns)
    }

    pub(super) fn lineage_contents_query_with(
        &self,
        place: &super::super::Lineage,
        allow_any_element: bool,
        concerns: Construct,
    ) -> Checked<terminal_semantics::descriptor_results::DescriptorContentsQuery> {
        use terminal_psi::StructuralTypeShape;
        use terminal_semantics::descriptor_results::{
            DescriptorContentsQuery, DescriptorContentsStep,
        };

        let root_type = self.root_type(place.root, concerns)?;
        let mut tip = root_type;
        let mut steps = Vec::with_capacity(place.segments.len());
        let mut static_segments = Vec::new();
        for segment in &place.segments {
            match segment {
                DescriptorPathSegment::RuntimeIndex { .. } | DescriptorPathSegment::AnyElement => {
                    if matches!(segment, DescriptorPathSegment::AnyElement) && !allow_any_element {
                        return Err(self.foreign(
                            concerns,
                            "reference authorization has no exact descriptor path",
                        ));
                    }
                    if !static_segments.is_empty() {
                        tip = self
                            .type_index
                            .descriptor_location_type(tip, &static_segments)
                            .ok_or_else(|| {
                                self.foreign(
                                    concerns,
                                    "reference authorization has no exact descriptor path",
                                )
                            })?;
                        steps.extend(
                            static_segments
                                .drain(..)
                                .map(DescriptorContentsStep::Address),
                        );
                    }
                    let element = match self.declaration(tip, concerns)?.shape {
                        StructuralTypeShape::FixedArray { element, .. }
                        | StructuralTypeShape::ElementView { element, .. } => element,
                        StructuralTypeShape::Opaque
                        | StructuralTypeShape::BorrowingOpaque { .. }
                        | StructuralTypeShape::Reference { .. }
                        | StructuralTypeShape::PrimitiveScalar(_)
                        | StructuralTypeShape::ByteSequence(_)
                        | StructuralTypeShape::Record { .. }
                        | StructuralTypeShape::Sum { .. }
                        | StructuralTypeShape::Mixed { .. }
                        | StructuralTypeShape::TargetSum { .. }
                        | StructuralTypeShape::AtomicCell(_)
                        | StructuralTypeShape::TypeParameter => {
                            return Err(self.foreign(
                                concerns,
                                "reference authorization has no exact descriptor path",
                            ));
                        }
                    };
                    steps.push(DescriptorContentsStep::Element {
                        element,
                        selector: None,
                    });
                    tip = element;
                }
                DescriptorPathSegment::Extent | DescriptorPathSegment::UnknownContents => {
                    return Err(self.foreign(
                        concerns,
                        "reference authorization has no exact descriptor path",
                    ));
                }
                DescriptorPathSegment::Field(_)
                | DescriptorPathSegment::Case(_)
                | DescriptorPathSegment::FixedIndex(_)
                | DescriptorPathSegment::FixedRange { .. }
                | DescriptorPathSegment::RepresentationView { .. }
                | DescriptorPathSegment::Referent => static_segments.push(*segment),
            }
        }
        steps.extend(
            static_segments
                .into_iter()
                .map(DescriptorContentsStep::Address),
        );
        let query = DescriptorContentsQuery {
            root: place.root,
            steps,
        };
        query.validate(self.types, root_type).ok_or_else(|| {
            self.foreign(
                concerns,
                "reference authorization has no exact descriptor path",
            )
        })?;
        Ok(query)
    }

    pub(super) fn successor_conflict(&self, at: Construct, conflict: LoanConflict) -> Refusal {
        let detail = match conflict {
            LoanConflict::TwiceExclusive => {
                "the successor would borrow one place as mutable more than once"
            }
            LoanConflict::ExclusiveAndShared => {
                "the successor would borrow one place as both mutable and read-only"
            }
            LoanConflict::ExclusiveOfShared
            | LoanConflict::ObserveWhileExclusive
            | LoanConflict::ChangeWhileBorrowed
            | LoanConflict::ReleaseBeforeChildren
            | LoanConflict::AccessExceedsParent => {
                "the successor borrow exceeds its source permission"
            }
        };
        crate::refusal(
            RefusalReason::ConflictingLoan(conflict),
            self.machine,
            at,
            detail,
        )
    }

    pub(super) fn borrowed_input(
        &self,
        backing: &LoanRegion,
        raw: &super::super::Lineage,
        resource: BorrowedResource,
        at: ProgramPoint,
    ) -> Checked<Option<(semantic_vocabulary::BlockId, PlaceId)>> {
        if matches!(resource, BorrowedResource::Storage)
            && backing.is_pure_storage()
            && let Some(owner) = backing
                .storage()
                .and_then(|storage| storage.inline_borrowed_input(raw))
            && self.graph.dominates(ProgramPoint::BlockEntry(owner), at)?
        {
            return Ok(Some((owner, raw.root)));
        }
        Ok(None)
    }

    /// An edge transports the original borrow, not a fresh incoming resource.
    /// Capture all actuals before binding names or cleaning the old frontier.
    pub(super) fn successor_borrows(
        &self,
        references: &mut super::super::DescriptorAnalysis<'a>,
        formed: &[Formed],
        active_loans: &ActiveLoanIndex,
        prove_index: &mut impl FnMut(
            ProgramPoint,
            IndexRelation,
            IndexSelector,
            IndexSelector,
        ) -> Checked<bool>,
    ) -> Checked<()> {
        for block in &self.lowered.blocks {
            let successors = block.terminator.successor_edges();
            let arguments = block.terminator.successor_block_arguments();
            let mut cleanup_rosters = None;
            for ((edge, target), arguments) in successors.into_iter().zip(arguments) {
                let concerns = Construct::Edge(edge);
                let target = self.block(target)?;
                if arguments.len() != target.structural_parameters.len() {
                    return Err(self.foreign(concerns, "successor borrow telescope is incomplete"));
                }
                let at = self.loan_position(ProgramPoint::Edge(edge), concerns)?;
                let mut captured = Vec::new();
                for (argument, parameter) in arguments.iter().zip(&target.structural_parameters) {
                    let Some(access) = reference_access(parameter.access) else {
                        continue;
                    };
                    let raw = self.argument(argument, concerns)?;
                    let resource = self.borrowed_resource(parameter);
                    let (_, parent, from, permitted) =
                        self.source_lender(&raw, &argument.path, access, resource, concerns)?;
                    if !permitted
                        || access.is_exclusive() && parent == Some(ReferenceAccess::Shared)
                    {
                        return Err(crate::refusal(
                            RefusalReason::Conflict,
                            self.machine,
                            concerns,
                            "successor borrow exceeds its original parent access",
                        ));
                    }
                    let backing = self.borrow_backing(
                        references,
                        &raw,
                        &argument.path,
                        resource,
                        at,
                        concerns,
                    )?;
                    if let Some(descriptor) = from {
                        // Forwarding checks every input permission; it does not
                        // select one immediate parent for a new loan.
                        terminal_semantics::borrowed_contents_loan_sources(
                            self.module,
                            self.lowered,
                            references,
                            at,
                            &descriptor,
                            active_loans.at(at).filter_map(|loan_index| {
                                let loan = &formed[loan_index];
                                loan.lifetime.as_ref().map(|life| (loan.obligation, life))
                            }),
                        )
                        .map_err(|reason| self.loan_source_refusal(concerns, reason))?;
                    }
                    let input =
                        self.borrowed_input(&backing, &raw, resource, ProgramPoint::Edge(edge))?;
                    for (other_access, other, other_input) in &captured {
                        if !separate_inputs(input, *other_input)
                            && let Some(conflict) =
                                competing_borrows(self, access, &backing, *other_access, other)
                            && !self.proved_distinct_elements(&backing, other, at, prove_index)?
                        {
                            return Err(self.successor_conflict(concerns, conflict));
                        }
                    }
                    let mut pre_loans: Option<PostRetentionLoanIndex<'_>> = None;
                    for loan in formed {
                        if loan
                            .lifetime
                            .as_ref()
                            .is_some_and(|life| life.live.contains(&at))
                            && let Some(conflict) = competing_borrows(
                                self,
                                loan.access,
                                &loan.lineage,
                                access,
                                &backing,
                            )
                            && !self.proved_distinct_elements(
                                &loan.lineage,
                                &backing,
                                at,
                                prove_index,
                            )?
                        {
                            let index = pre_loans.get_or_insert_with(|| {
                                PostRetentionLoanIndex::build(formed, active_loans.by_obligation())
                            });
                            if !self.authorized_reference(
                                references, loan, &raw, at, formed, index, false,
                            )? {
                                return Err(self.successor_conflict(concerns, conflict));
                            }
                        }
                    }
                    captured.push((access, backing, input));
                }
                if captured.is_empty() {
                    continue;
                }
                let rosters = cleanup_rosters.get_or_insert_with(|| {
                    let mut rosters = block.terminator.cleanup_rosters().collect::<Vec<_>>();
                    if rosters.len() > 1 && !rosters.is_sorted_by_key(|(edge, _)| *edge) {
                        rosters.sort_unstable_by_key(|(edge, _)| *edge);
                    }
                    rosters
                });
                let position = rosters
                    .binary_search_by_key(&edge, |(edge, _)| *edge)
                    .map_err(|_| {
                        self.foreign(concerns, "successor borrow lost its cleanup edge")
                    })?;
                let actions = rosters[position].1;
                for (ordinal, action) in actions.iter().enumerate() {
                    let ordinal = crate::position(ordinal, self.machine)?;
                    let cleaned = self.stored_at(action.place(), action.path(), concerns)?;
                    let backing = LoanRegion::storage_only(
                        self.cleanup_backing(references, &cleaned, edge, ordinal, concerns)?,
                    );
                    if captured.iter().any(|(access, capture, _)| {
                        competing_borrows(
                            self,
                            *access,
                            capture,
                            ReferenceAccess::Mutable,
                            &backing,
                        )
                        .is_some()
                    }) {
                        return Err(crate::refusal(
                            RefusalReason::Conflict,
                            self.machine,
                            concerns,
                            "successor cleanup changes the backing of a captured borrow",
                        ));
                    }
                    if let terminal_psi::TerminalAffineCleanupAction::InvokeOwned(cleanup) = action
                    {
                        for (_, backing, effect) in
                            self.cleanup_reference_accesses(references, edge, ordinal, cleanup)?
                        {
                            if captured.iter().any(|(access, capture, _)| {
                                competing_borrows(self, *access, capture, effect, &backing)
                                    .is_some()
                            }) {
                                return Err(crate::refusal(
                                    RefusalReason::Conflict,
                                    self.machine,
                                    concerns,
                                    "successor cleanup conflicts with a captured borrow",
                                ));
                            }
                        }
                    }
                }
            }
        }
        Ok(())
    }

    /// An assignment captures its destination before it evaluates the value
    /// ("capturing identifies storage without reading or moving the old
    /// value", expressions.md). The capture is an edge loan into the
    /// successor's parameter. Until the successor first names that parameter,
    /// nothing has been observed or written through it, so a read of the lent
    /// storage in between sees exactly what the store will later replace and
    /// cannot invalidate the captured backing. A change in between still
    /// conflicts.
    fn reserved_before_use(
        &self,
        loan: &Formed,
        at: terminal_semantics::descriptor_lifetimes::DescriptorPosition,
    ) -> Checked<bool> {
        let Some(holder) = loan.holder else {
            return Ok(false);
        };
        if at.0 != loan.formed_in || self.graph.incoming_edges(loan.formed_in)?.len() != 1 {
            return Ok(false);
        }
        let Some(block) = self.lowered.block(&loan.formed_in) else {
            return Ok(false);
        };
        let Some(before) = block.operations.get(..at.1 as usize) else {
            return Ok(false);
        };
        for operation in before {
            let used = self.operation_uses(operation)?;
            let changed = self.operation_changes(operation)?;
            let names_holder = used.iter().any(|place| place.root == holder)
                || changed.iter().any(|effect| match effect {
                    super::super::StorageEffect::CallWrite { place, .. }
                    | super::super::StorageEffect::NativeWrite(place, _)
                    | super::super::StorageEffect::Storage(place)
                    | super::super::StorageEffect::Payload(place) => place.root == holder,
                });
            if names_holder {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

#[cfg(test)]
mod cohort_csr_tests {
    use super::{CleanupCohort, CleanupCohorts, CleanupEntry};
    use semantic_vocabulary::{EdgeId, ObligationId};

    fn entry(raw_obligation: u64) -> CleanupEntry {
        CleanupEntry {
            obligation: ObligationId::new(raw_obligation).expect("non-zero obligation id"),
            cohort: CleanupCohort::default(),
        }
    }

    #[test]
    fn cleanup_cohorts_csr_preserves_loan_order_per_action_and_handles_empty() {
        let empty = CleanupCohorts::from_action_entries(0, Vec::new(), Vec::new());
        let edge_2 = EdgeId::new(2).unwrap();
        let edge_5 = EdgeId::new(5).unwrap();
        let edge_9 = EdgeId::new(9).unwrap();
        assert!(empty.entries_for_action((edge_2, 0)).is_empty());

        let cohorts = CleanupCohorts::from_action_entries(
            0,
            Vec::new(),
            vec![
                ((edge_5, 1), entry(100)),
                ((edge_2, 0), entry(200)),
                ((edge_5, 1), entry(101)),
                ((edge_2, 0), entry(201)),
            ],
        );
        let e2_obs: Vec<u64> = cohorts
            .entries_for_action((edge_2, 0))
            .iter()
            .map(|row| row.obligation.get())
            .collect();
        let e5_obs: Vec<u64> = cohorts
            .entries_for_action((edge_5, 1))
            .iter()
            .map(|row| row.obligation.get())
            .collect();
        assert_eq!(e2_obs, vec![200, 201]);
        assert_eq!(e5_obs, vec![100, 101]);
        assert!(cohorts.entries_for_action((edge_9, 0)).is_empty());
    }
}
