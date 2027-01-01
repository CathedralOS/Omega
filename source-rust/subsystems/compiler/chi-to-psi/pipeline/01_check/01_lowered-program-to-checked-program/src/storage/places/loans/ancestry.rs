// Recomputes formed loans from the lowered machine, authenticates immediate
// parent ancestry and ancestor lifetime retention, and validates reference
// returns and caller-storage retention.

use super::site_effects::*;
use super::*;
use semantic_vocabulary::InvocationSite;

impl<'a> super::super::Storage<'a> {
    pub(super) fn parents(
        &self,
        references: &mut super::super::DescriptorAnalysis<'a>,
        module: &terminal_psi::TerminalModule,
        formed: &mut [Formed],
        active_loans: &ActiveLoanIndex,
    ) -> Checked<()> {
        use terminal_semantics::BorrowedLoanSources;
        let mut selections = Vec::new();
        for (position, loan) in formed.iter().enumerate() {
            let Some(descriptor) = &loan.from else {
                if loan.lender == Lender::Selected {
                    return Err(self.foreign(
                        Construct::Obligation(loan.obligation),
                        "selected loan has no reference descriptor",
                    ));
                }
                continue;
            };
            let concerns = Construct::Obligation(loan.obligation);
            let sources = terminal_semantics::borrowed_contents_loan_sources(
                module,
                self.lowered,
                references,
                loan.at,
                descriptor,
                active_loans
                    .at(loan.at)
                    .filter(|&loan_index| {
                        let other = &formed[loan_index];
                        other.obligation != loan.obligation && !loan.is_recurring_sibling_of(other)
                    })
                    .filter_map(|loan_index| {
                        let other = &formed[loan_index];
                        other.lifetime.as_ref().map(|life| (other.obligation, life))
                    }),
            )
            .map_err(|reason| self.loan_source_refusal(concerns, reason))?;
            let claimed = match sources {
                BorrowedLoanSources::Selected(choice) => {
                    let mut parents = choice.loans().collect::<Vec<_>>();
                    parents.sort_unstable();
                    parents.dedup();
                    let mut incoming = choice.incoming_descriptors().cloned().collect::<Vec<_>>();
                    incoming.sort();
                    incoming.dedup();
                    self.check_selected_parents(
                        references,
                        loan,
                        &parents,
                        &incoming,
                        formed,
                        active_loans.by_obligation(),
                    )?;
                    selections.push((position, parents));
                    Lender::Selected
                }
                other @ BorrowedLoanSources::Single(_)
                | other @ BorrowedLoanSources::Incoming(_) => loan_lender(
                    other
                        .single()
                        .map_err(|reason| self.loan_source_refusal(concerns, reason))?,
                ),
            };
            if loan.lender != claimed {
                return Err(self.foreign(
                    concerns,
                    &format!(
                        "reborrow names a different immediate parent occurrence: claimed {:?}, actual {:?}, descriptor {:?}, formed {:?}",
                        loan.lender, claimed, descriptor, loan.at,
                    ),
                ));
            }
            if let Lender::Loan(parent) = claimed {
                let owner =
                    self.loan_parent(parent, formed, active_loans.by_obligation(), concerns)?;
                let preserves_backing = self.is_resident_access_reborrow(owner, &loan.lineage)
                    || self.loan_region_covered_by(
                        &loan.lineage,
                        &[&owner.lineage],
                        owner.lender == Lender::Selected,
                        concerns,
                    )?;
                if !preserves_backing {
                    return Err(self.foreign(
                        concerns,
                        &format!(
                            "reborrow changes its parent's original captured referent: parent {:?}, child {:?} at {:?}, descriptor {:?}",
                            owner.lineage, loan.lineage, loan.at, loan.from,
                        ),
                    ));
                }
            }
        }
        for (position, parents) in selections {
            formed[position].selected_parents = std::sync::Arc::from(parents);
        }
        Ok(())
    }

    fn is_resident_access_reborrow(&self, owner: &Formed, child: &LoanRegion) -> bool {
        let (Some(child_backing), true) = (child.storage(), owner.lineage.is_pure_storage()) else {
            return false;
        };
        let Ok(block) = self.block(owner.at.0) else {
            return false;
        };
        let Some(operation) = block.operations.get(owner.at.1 as usize) else {
            return false;
        };
        matches!(
            operation.kind,
            terminal_psi::OperationKind::EstablishAccessReference {
                resident: Some(_),
                ..
            }
        ) && child_backing.is_access_formation_of(self.machine, operation.id)
    }

    /// Unified compositional reborrow coverage check used for both single-parent
    /// (`Lender::Loan`) and branch-joined (`Lender::Selected`) reborrows.
    fn loan_region_covered_by(
        &self,
        child: &LoanRegion,
        owners: &[&LoanRegion],
        require_bijective_owners: bool,
        concerns: Construct,
    ) -> Checked<bool> {
        child.covered_by(
            owners,
            require_bijective_owners,
            |place| {
                let Some(ty) = self.projection_type(place, concerns) else {
                    return Ok(None);
                };
                match self.declaration(ty, concerns)?.shape {
                    terminal_psi::StructuralTypeShape::FixedArray {
                        length: terminal_psi::ArrayExtent::Literal(length),
                        ..
                    } if length > 0 => Ok(Some(length)),
                    terminal_psi::StructuralTypeShape::Opaque
                    | terminal_psi::StructuralTypeShape::BorrowingOpaque { .. }
                    | terminal_psi::StructuralTypeShape::Reference { .. }
                    | terminal_psi::StructuralTypeShape::PrimitiveScalar(_)
                    | terminal_psi::StructuralTypeShape::ByteSequence(_)
                    | terminal_psi::StructuralTypeShape::ElementView { .. }
                    | terminal_psi::StructuralTypeShape::Record { .. }
                    | terminal_psi::StructuralTypeShape::FixedArray { .. }
                    | terminal_psi::StructuralTypeShape::Sum { .. }
                    | terminal_psi::StructuralTypeShape::Mixed { .. }
                    | terminal_psi::StructuralTypeShape::TargetSum { .. }
                    | terminal_psi::StructuralTypeShape::AtomicCell(_)
                    | terminal_psi::StructuralTypeShape::TypeParameter => Ok(None),
                }
            },
            |source, parent_projection, child_projection| {
                let root = self.root_type(source, concerns)?;
                Ok(super::super::views::projection_extends_window(
                    parent_projection,
                    child_projection,
                    |(block, index)| {
                        self.block(block)
                            .is_ok_and(|body| (index as usize) < body.operations.len())
                    },
                    self.type_index,
                    root,
                ))
            },
        )
    }

    pub(super) fn loan_parent<'loans>(
        &self,
        identity: ObligationId,
        formed: &'loans [Formed],
        by_obligation: &[Option<usize>],
        concerns: Construct,
    ) -> Checked<&'loans Formed> {
        by_obligation
            .get(index(identity.get()))
            .copied()
            .flatten()
            .and_then(|slot| formed.get(slot))
            .ok_or_else(|| {
                self.foreign(concerns, "loan ancestry names no actual parent occurrence")
            })
    }

    pub(super) fn check_selected_parents(
        &self,
        references: &mut super::super::DescriptorAnalysis<'a>,
        child: &Formed,
        parents: &[ObligationId],
        incoming: &[DescriptorLocation],
        formed: &[Formed],
        by_obligation: &[Option<usize>],
    ) -> Checked<()> {
        let concerns = Construct::Obligation(child.obligation);
        let access_permits = |parent_access: ReferenceAccess| match parent_access {
            ReferenceAccess::Shared => {
                child.access == ReferenceAccess::Shared || child.upgrades_shared
            }
            ReferenceAccess::Mutable => true,
            ReferenceAccess::WriteOnly => child.access == ReferenceAccess::WriteOnly,
        };
        let mut parent_loans = Vec::with_capacity(parents.len());
        for &identity in parents {
            let parent = self.loan_parent(identity, formed, by_obligation, concerns)?;
            if !access_permits(parent.access) {
                return Err(crate::refusal(
                    RefusalReason::Conflict,
                    self.machine,
                    concerns,
                    "reborrow exceeds the access of an incoming loan",
                ));
            }
            parent_loans.push(parent);
        }
        let mut incoming_regions = Vec::with_capacity(incoming.len());
        for descriptor in incoming {
            let (parent_access, region) =
                self.incoming_selected_parent(references, descriptor, concerns)?;
            if !access_permits(parent_access) {
                return Err(crate::refusal(
                    RefusalReason::Conflict,
                    self.machine,
                    concerns,
                    "reborrow exceeds the access of an incoming loan",
                ));
            }
            incoming_regions.push(region);
        }
        let parent_regions: Vec<&LoanRegion> = parent_loans
            .iter()
            .map(|parent| &parent.lineage)
            .chain(incoming_regions.iter())
            .collect();
        let preserves = !parent_regions.is_empty()
            && self.loan_region_covered_by(&child.lineage, &parent_regions, true, concerns)?;
        if preserves {
            return Ok(());
        }
        Err(self.foreign(
            concerns,
            "a reborrow does not preserve the storage of each incoming loan",
        ))
    }

    fn incoming_selected_parent(
        &self,
        references: &mut super::super::DescriptorAnalysis<'a>,
        descriptor: &DescriptorLocation,
        concerns: Construct,
    ) -> Checked<(ReferenceAccess, LoanRegion)> {
        use terminal_psi::{ByteSequenceCarrier, StructuralTypeShape};
        use terminal_semantics::descriptor_results::DescriptorContentsQuery;

        let raw = super::super::Lineage {
            root: descriptor.root,
            segments: descriptor.path.clone(),
        };
        let entry = (self.lowered.entry, 0);
        // Canonical direct views carry their borrow access on the formal
        // parameter rather than inside the view shape itself.
        let direct_incoming = descriptor
            .path
            .is_empty()
            .then(|| self.incoming(descriptor.root))
            .flatten();
        let view_access = |access: Option<StructuralAccess>| {
            reference_access(
                access
                    .or(direct_incoming)
                    .unwrap_or(StructuralAccess::SharedBorrow),
            )
        };
        let byte_carrier_access = |carrier: ByteSequenceCarrier| match carrier {
            ByteSequenceCarrier::BorrowedView { access }
            | ByteSequenceCarrier::BoundedView { access, .. } => view_access(access),
            ByteSequenceCarrier::BoundedOwned { .. } => None,
        };
        let (access, is_reference) = match self.shape(&raw, concerns)? {
            super::super::Shape::Typed(ty) => match self.declaration(ty, concerns)?.shape {
                StructuralTypeShape::Reference { access, .. } => (reference_access(access), true),
                StructuralTypeShape::ElementView { access, .. } => (view_access(access), false),
                StructuralTypeShape::ByteSequence(carrier) => (byte_carrier_access(carrier), false),
                StructuralTypeShape::BorrowingOpaque { .. } => (
                    self.incoming(descriptor.root).and_then(reference_access),
                    false,
                ),
                StructuralTypeShape::Opaque
                | StructuralTypeShape::PrimitiveScalar(_)
                | StructuralTypeShape::Record { .. }
                | StructuralTypeShape::FixedArray { .. }
                | StructuralTypeShape::Sum { .. }
                | StructuralTypeShape::Mixed { .. }
                | StructuralTypeShape::TargetSum { .. }
                | StructuralTypeShape::AtomicCell(_)
                | StructuralTypeShape::TypeParameter => (None, false),
            },
            super::super::Shape::View => (view_access(None), false),
            super::super::Shape::ArrayWindow { .. }
            | super::super::Shape::Scalar(_)
            | super::super::Shape::Atomic(_)
            | super::super::Shape::Payload(_) => (None, false),
        };
        let access = access.ok_or_else(|| {
            self.foreign(
                concerns,
                "selected incoming parent is not a borrowed descriptor",
            )
        })?;
        let region = if is_reference {
            let mut segments = descriptor.path.clone();
            segments.push(terminal_check_tables::bindings::Segment::Referent);
            let referent = super::super::Lineage {
                root: descriptor.root,
                segments,
            };
            self.storage_loan_region(references, &referent, entry, concerns)?
        } else {
            let query = DescriptorContentsQuery::from_location(descriptor);
            self.capture_payload_query(references, &raw, None, &query, entry, concerns)?
                .region
        };
        Ok((access, region))
    }

    /// Every possible parent that overlaps the competing loan must descend
    /// from it. A parent of another possible address grants no permission.
    pub(super) fn descends(
        &self,
        child: &Formed,
        parent: &Formed,
        formed: &[Formed],
        by_obligation: &[Option<usize>],
    ) -> Checked<bool> {
        let mut visited = AncestryVisited::new();
        self.ancestry(
            child,
            parent,
            formed,
            by_obligation,
            formed.len(),
            false,
            &mut visited,
        )
    }

    /// Whether `child` is a verified mutually exclusive recurring view-reborrow
    /// sibling of `target`, or descends from such a sibling (e.g. a temporary
    /// child borrow formed inside a sibling arm after that sibling closed
    /// `target`).
    pub(super) fn descends_from_recurring_sibling(
        &self,
        child: &Formed,
        target: &Formed,
        formed: &[Formed],
        by_obligation: &[Option<usize>],
    ) -> Checked<bool> {
        let Some(target_life) = &target.lifetime else {
            return Ok(false);
        };
        if !target_life.has_recurring_siblings() {
            return Ok(false);
        }
        if child.is_recurring_sibling_of(target) {
            return Ok(true);
        }
        for candidate in formed {
            if candidate.is_recurring_sibling_of(target)
                && self.descends(child, candidate, formed, by_obligation)?
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    pub(super) fn may_descend(
        &self,
        child: &Formed,
        parent: &Formed,
        formed: &[Formed],
        by_obligation: &[Option<usize>],
    ) -> Checked<bool> {
        let mut visited = AncestryVisited::new();
        self.ancestry(
            child,
            parent,
            formed,
            by_obligation,
            formed.len(),
            true,
            &mut visited,
        )
    }

    pub(super) fn ancestry<'loans>(
        &self,
        mut child: &'loans Formed,
        target: &Formed,
        formed: &'loans [Formed],
        by_obligation: &[Option<usize>],
        mut remaining: usize,
        any: bool,
        visited: &mut AncestryVisited,
    ) -> Checked<bool> {
        let concerns = Construct::Obligation(child.obligation);
        while remaining > 0 {
            remaining -= 1;
            if let Lender::Loan(identity) = child.lender {
                if identity == target.obligation {
                    return Ok(true);
                }
                child = self.loan_parent(identity, formed, by_obligation, concerns)?;
                continue;
            }
            if child.selected_parents.is_empty() {
                return Ok(false);
            }
            let position = by_obligation
                .get(index(child.obligation.get()))
                .copied()
                .flatten()
                .ok_or_else(|| {
                    self.foreign(concerns, "loan ancestry names no actual parent occurrence")
                })?;
            match visited.get(position) {
                Some(Ancestry::Checked(verdict)) => return Ok(verdict),
                Some(Ancestry::Visiting) => {
                    return Err(
                        self.foreign(concerns, "loan ancestry does not reach an original lender")
                    );
                }
                None => {}
            }
            visited.mark_visiting(position);
            let mut decisive = None;
            let mut relevant = false;
            for &identity in child.immediate_parents() {
                let choice = self.loan_parent(identity, formed, by_obligation, concerns)?;
                if !any && !choice.can_govern_same_use(self, target) {
                    continue;
                }
                relevant = true;
                let related = identity == target.obligation
                    || self.ancestry(
                        choice,
                        target,
                        formed,
                        by_obligation,
                        remaining,
                        any,
                        visited,
                    )?;
                if related == any {
                    decisive = Some(any);
                    break;
                }
            }
            let verdict = decisive.unwrap_or(relevant && !any);
            visited.mark_checked(position, verdict);
            return Ok(verdict);
        }
        Err(self.foreign(concerns, "loan ancestry does not reach an original lender"))
    }

    /// Keep every possible parent alive until the selected child ends.
    /// Retaining a parent never gives its authority to another descriptor.
    pub(super) fn retain_ancestors(
        &self,
        formed: &mut [Formed],
        by_obligation: &[Option<usize>],
    ) -> Checked<()> {
        if !formed
            .iter()
            .any(|loan| loan.immediate_parents().next().is_some())
        {
            return Ok(());
        }
        let mut parent_indices = Vec::new();
        let mut parents = Vec::with_capacity(formed.len());
        let mut children = vec![0usize; formed.len()];
        for loan in formed.iter() {
            let start = parent_indices.len();
            for &identity in loan.immediate_parents() {
                let parent = by_obligation
                    .get(index(identity.get()))
                    .copied()
                    .flatten()
                    .filter(|&slot| {
                        formed
                            .get(slot)
                            .is_some_and(|row| row.obligation == identity)
                    })
                    .ok_or_else(|| {
                        self.foreign(
                            Construct::Obligation(loan.obligation),
                            "loan ancestry names no actual parent occurrence",
                        )
                    })?;
                children[parent] += 1;
                parent_indices.push(parent);
            }
            parents.push(start..parent_indices.len());
        }
        let mut pending = children
            .iter()
            .enumerate()
            .filter_map(|(position, count)| (*count == 0).then_some(position))
            .collect::<Vec<_>>();
        let mut closed = 0;
        while let Some(child) = pending.pop() {
            closed += 1;
            for &parent in &parent_indices[parents[child].clone()] {
                let (owner, descendant) = if parent < child {
                    let (before, after) = formed.split_at_mut(child);
                    (&mut before[parent], &after[0])
                } else {
                    let (before, after) = formed.split_at_mut(parent);
                    (&mut after[0], &before[child])
                };
                if let Some(lifetime) = &descendant.lifetime {
                    let retained = owner.lifetime.as_mut().ok_or_else(|| {
                        self.foreign(
                            Construct::Obligation(owner.obligation),
                            "a retained child has no retained parent occurrence",
                        )
                    })?;
                    retained.live.extend(lifetime.live.iter().copied());
                    retained.live.extend(
                        lifetime
                            .surviving
                            .iter()
                            .filter_map(|(at, names)| (!names.is_empty()).then_some(*at)),
                    );
                }
                children[parent] -= 1;
                if children[parent] == 0 {
                    pending.push(parent);
                }
            }
        }
        if closed != formed.len() {
            return Err(self.foreign(
                Construct::Machine,
                "loan ancestry does not reach an original lender",
            ));
        }
        Ok(())
    }

    /// The loans a call with no normal return carries into its transfer are
    /// exactly the obligations its edge consumes, each once, and the edge
    /// disposes of nothing else. ownership.md: "every incoming owned
    /// obligation occurs exactly once in the edge's transfer map, explicit
    /// terminal consumption, eligible automatic cleanup, or validated
    /// no-code affine discard."
    pub(super) fn carried(
        &self,
        tables: &MachineTables,
        edge: semantic_vocabulary::EdgeId,
        loans: &[Formed],
    ) -> Checked<()> {
        let concerns = Construct::Edge(edge);
        let row = terminal_check_tables::row(&tables.edges, edge, self.machine, concerns)?;
        let consumed = |loan: &Formed| {
            row.dispositions.iter().any(|disposition| {
                disposition.obligation == loan.obligation && disposition.fate == Fate::Consumed
            })
        };
        if row.dispositions.len() != loans.len() || !loans.iter().all(consumed) {
            return Err(self.foreign(
                concerns,
                "a no-normal call's edge does not consume exactly the loans it carries",
            ));
        }
        Ok(())
    }

    /// An affine edge certifies final use and restoration of a borrowed block
    /// header. Retire only its local address. Owned field descriptors, copies
    /// and successor arguments continue through their own coordinates.
    pub(super) fn borrow_header_ends(
        &self,
        flow: &mut LoanFlow,
        analyses: &terminal_semantics::ModuleAnalyses<'_>,
        verified: Option<&[(EdgeId, PlaceId)]>,
    ) -> Vec<BorrowedHeaderEnd> {
        let mut selected = Vec::new();
        if verified.is_some_and(|ends| ends.is_empty()) {
            return selected;
        }
        let mut address_headers: Vec<_> = self
            .lowered
            .block_structural_parameters()
            .filter(|parameter| parameter.access != StructuralAccess::Owned)
            .filter(|parameter| {
                terminal_semantics::descriptor_results::DescriptorSlotKind::BorrowedStorage
                    .borrows_inline_storage_indexed(
                        self.type_index,
                        parameter.place,
                        parameter.structural_type,
                    )
                    || self
                        .type_index
                        .find(parameter.structural_type)
                        .is_some_and(|declaration| declaration.shape.is_borrowed_descriptor())
            })
            .map(|parameter| parameter.place)
            .collect();
        if address_headers.is_empty() {
            return selected;
        }
        address_headers.sort_unstable();
        let independently_verified;
        let verified = match verified {
            Some(ends) => ends,
            None => {
                // Direct discharge callers have no examined closure yet.
                // A missing schedule can confer no implicit retirement.
                let Ok(plan) = analyses
                    .affine(self.machine)
                    .and_then(|walks| walks.verify())
                else {
                    return selected;
                };
                if !plan.unavailable.is_empty() {
                    return selected;
                }
                independently_verified = plan.borrowed_header_ends;
                &independently_verified
            }
        };
        let mut edits = Vec::new();
        for (position, step) in flow.iter() {
            if step.may_escape {
                continue;
            }
            for (slot, edge) in step.successors.iter().enumerate() {
                let Some(identity) = edge.edge else { continue };
                if !edge.effects.is_empty() {
                    continue;
                }
                let start = verified.partition_point(|(at, _)| *at < identity);
                let mut places = Vec::new();
                for (_, place) in verified[start..]
                    .iter()
                    .take_while(|(at, _)| *at == identity)
                    .filter(|(_, place)| address_headers.binary_search(place).is_ok())
                {
                    places.push(*place);
                }
                if !places.is_empty() {
                    edits.push((*position, slot));
                    selected.push(BorrowedHeaderEnd {
                        edge: identity,
                        target: edge.target,
                        places,
                    });
                }
            }
        }
        if !edits.is_empty() {
            let private = std::sync::Arc::make_mut(flow);
            for ((position, slot), end) in edits.into_iter().zip(&selected) {
                let step = private.get_mut(&position).expect("scanned flow position");
                step.successors[slot].borrowed_header_ends =
                    std::sync::Arc::from(end.places.as_slice());
            }
        }
        selected.sort_unstable_by_key(|end| end.edge);
        selected
    }

    /// When a store into a literal-extent fixed array uses a runtime index
    /// proved equal to an exact constant slot at the store's prestate, refine
    /// that conservative flow step to overwrite only that slot and transport
    /// the stored descriptor into it. Unproved indices stay conservative.
    fn refine_proved_fixed_array_stores(
        &self,
        references: &mut super::super::DescriptorAnalysis<'a>,
        flow: &mut LoanFlow,
        prove_index: &mut (impl IndexOracle + ?Sized),
    ) -> Checked<()> {
        use terminal_psi::OperationKind;

        for block in &self.lowered.blocks {
            let mut before = ProgramPoint::BlockEntry(block.id);
            for (position, operation) in block.operations.iter().enumerate() {
                let point = before;
                before = ProgramPoint::AfterOperation(operation.id);
                let pos_u32 = crate::position(position, self.machine)?;
                let at = (block.id, pos_u32);
                if !flow.get(&at).is_some_and(|step| step.may_escape) {
                    continue;
                }
                let concerns = Construct::Operation(operation.id);
                match &operation.kind {
                    OperationKind::StructuralByteViewFieldStore {
                        destination,
                        path,
                        field,
                        source,
                        ..
                    } => {
                        if !path.iter().any(|segment| segment.runtime_index().is_some()) {
                            continue;
                        }
                        if self.is_borrowed_arrival(*source, concerns)? {
                            continue;
                        }
                        let Some(resolved_path) = self.resolve_proved_fixed_array_path(
                            *destination,
                            path,
                            point,
                            flow,
                            prove_index,
                            concerns,
                        )?
                        else {
                            continue;
                        };
                        let root_type = self.root_type(*destination, concerns)?;
                        let Some(raw_dest) = self.type_index.descriptor_location(
                            *destination,
                            root_type,
                            &resolved_path,
                            *field,
                        ) else {
                            continue;
                        };
                        let Some(canonical_dest) = self.canonical_single_store_location(
                            references, &raw_dest, block.id, position, concerns,
                        ) else {
                            continue;
                        };
                        let canonical_src = DescriptorLocation::whole(*source);
                        if let Some(step) = std::sync::Arc::make_mut(flow).get_mut(&at) {
                            step.may_escape = false;
                            step.definitions.clear();
                            step.definitions.push(canonical_dest.clone());
                            step.derivations.clear();
                            step.derivations
                                .push((canonical_src.clone(), canonical_dest.clone()));
                            step.authority_derivations.clear();
                            step.authority_derivations
                                .push((canonical_src, canonical_dest));
                        }
                    }
                    OperationKind::StoreStructuralField {
                        destination,
                        path,
                        field,
                        value,
                        ..
                    } => {
                        let dest_has_runtime =
                            path.iter().any(|segment| segment.runtime_index().is_some());
                        let source_has_runtime = value
                            .path
                            .iter()
                            .any(|segment| segment.runtime_index().is_some());
                        if !dest_has_runtime && !source_has_runtime {
                            continue;
                        }
                        let resolved_dest_path = if dest_has_runtime {
                            let Some(resolved) = self.resolve_proved_fixed_array_path(
                                *destination,
                                path,
                                point,
                                flow,
                                prove_index,
                                concerns,
                            )?
                            else {
                                continue;
                            };
                            resolved
                        } else {
                            path.clone()
                        };
                        let resolved_src_path = if source_has_runtime {
                            let Some(resolved) = self.resolve_proved_fixed_array_path(
                                value.place,
                                &value.path,
                                point,
                                flow,
                                prove_index,
                                concerns,
                            )?
                            else {
                                continue;
                            };
                            resolved
                        } else {
                            value.path.to_vec()
                        };
                        let dest_root_type = self.root_type(*destination, concerns)?;
                        let source_root_type = self.root_type(value.place, concerns)?;
                        let Some(raw_dest) = self.type_index.descriptor_location(
                            *destination,
                            dest_root_type,
                            &resolved_dest_path,
                            *field,
                        ) else {
                            continue;
                        };
                        let Some(raw_src) = self.type_index.descriptor_location(
                            value.place,
                            source_root_type,
                            &resolved_src_path,
                            None,
                        ) else {
                            continue;
                        };
                        let Some(canonical_dest) = self.canonical_single_store_location(
                            references, &raw_dest, block.id, position, concerns,
                        ) else {
                            continue;
                        };
                        let Some(canonical_src) = self.canonical_single_store_location(
                            references, &raw_src, block.id, position, concerns,
                        ) else {
                            continue;
                        };
                        let mut inputs = vec![canonical_src.clone(), canonical_dest.clone()];
                        for raw in [&raw_dest, &raw_src] {
                            for (segment_index, seg) in raw.path.iter().enumerate() {
                                if *seg == DescriptorPathSegment::Referent {
                                    inputs.push(DescriptorLocation {
                                        root: raw.root,
                                        path: raw.path[..segment_index].to_vec(),
                                    });
                                }
                            }
                        }
                        if self.is_borrowed_arrival(*destination, concerns)? {
                            inputs.push(DescriptorLocation::whole(*destination));
                        }
                        if self.is_borrowed_arrival(value.place, concerns)? {
                            inputs.push(DescriptorLocation::whole(value.place));
                        }
                        inputs.sort();
                        inputs.dedup();
                        if let Some(step) = std::sync::Arc::make_mut(flow).get_mut(&at) {
                            step.may_escape = false;
                            step.definitions
                                .retain(|location| step.consumed.contains(location));
                            step.definitions.push(canonical_dest.clone());
                            step.definitions.sort();
                            step.definitions.dedup();
                            step.derivations.clear();
                            step.derivations
                                .push((canonical_src.clone(), canonical_dest.clone()));
                            step.authority_derivations.clear();
                            step.authority_derivations
                                .push((canonical_src.clone(), canonical_dest.clone()));
                            step.value_transfers.clear();
                            step.value_transfers.push((canonical_src, canonical_dest));
                            step.replace_value_inputs(inputs);
                        }
                    }
                    OperationKind::CpuSupports { .. }
                    | OperationKind::ActivateTaskRegister { .. }
                    | OperationKind::PackedIntegerUnary { .. }
                    | OperationKind::PackedIntegerBinary { .. }
                    | OperationKind::PackedIntegerTernary { .. }
                    | OperationKind::PackedFloatUnary { .. }
                    | OperationKind::PackedFloatBinary { .. }
                    | OperationKind::PackedFloatTernary { .. }
                    | OperationKind::ReadTaskRegister { .. }
                    | OperationKind::ReloadSegmentDescriptors { .. }
                    | OperationKind::ReadSegmentSelector { .. }
                    | OperationKind::ReadScalarApplication { .. }
                    | OperationKind::EstablishNativeCodeLayout { .. }
                    | OperationKind::MachineAddress { .. }
                    | OperationKind::BorrowAt { .. }
                    | OperationKind::UpgradeMutability { .. }
                    | OperationKind::StorageAddress { .. }
                    | OperationKind::StorageAlignment { .. }
                    | OperationKind::FixedArrayLength { .. }
                    | OperationKind::GlobalDescriptorTable { .. }
                    | OperationKind::FxState { .. }
                    | OperationKind::EstablishAccessReference { .. }
                    | OperationKind::EstablishReference { .. }
                    | OperationKind::ReleaseReference { .. }
                    | OperationKind::EstablishScalarArray { .. }
                    | OperationKind::EstablishActivationClaim { .. }
                    | OperationKind::ReleaseActivationClaim { .. }
                    | OperationKind::SplitActivationClaim { .. }
                    | OperationKind::MergeActivationClaim { .. }
                    | OperationKind::EstablishStructuralArray { .. }
                    | OperationKind::EstablishZeroedStructural { .. }
                    | OperationKind::EstablishStructuralLocal { .. }
                    | OperationKind::EstablishPrimitiveLocal { .. }
                    | OperationKind::PrimitiveScalarRead { .. }
                    | OperationKind::StructuralByteSequenceFieldLength { .. }
                    | OperationKind::StructuralByteSequenceFieldByteStore { .. }
                    | OperationKind::WriteOnlyPrimitiveStore { .. }
                    | OperationKind::ByteSequenceStore { .. }
                    | OperationKind::StructuralByteSequenceFieldStore { .. }
                    | OperationKind::StructuralByteSequenceFieldRead { .. }
                    | OperationKind::StructuralScalarFieldStore { .. }
                    | OperationKind::MoveStructuralField { .. }
                    | OperationKind::EstablishScalarCase { .. }
                    | OperationKind::EstablishStructuralCase { .. }
                    | OperationKind::StructuralCaseMembership { .. }
                    | OperationKind::MoveStructuralValue { .. }
                    | OperationKind::DecomposeStructuralValue { .. }
                    | OperationKind::TransformContent { .. }
                    | OperationKind::StructuralLeafCopy { .. }
                    | OperationKind::StructuralCaseLeafCopy { .. }
                    | OperationKind::EstablishByteSequenceConcatenation { .. }
                    | OperationKind::EstablishByteSequenceLiteral { .. }
                    | OperationKind::ByteSequenceLength { .. }
                    | OperationKind::ByteSequenceRead { .. }
                    | OperationKind::ByteSequenceWrite { .. }
                    | OperationKind::ByteSequenceSubslice { .. }
                    | OperationKind::ByteSequencePredicate { .. }
                    | OperationKind::ByteSequenceEqual { .. }
                    | OperationKind::EstablishElementView { .. }
                    | OperationKind::EstablishMutableElementView { .. }
                    | OperationKind::ElementViewLength { .. }
                    | OperationKind::ElementViewRead { .. }
                    | OperationKind::ElementViewSubslice { .. }
                    | OperationKind::ElementViewFixedArray { .. }
                    | OperationKind::ElementViewWrite { .. }
                    | OperationKind::EstablishTrivialAffineLocal { .. }
                    | OperationKind::EstablishRecord { .. }
                    | OperationKind::SelectMachine { .. }
                    | OperationKind::CallMachine { .. }
                    | OperationKind::Call { .. }
                    | OperationKind::CallUnit { .. }
                    | OperationKind::CallStructuralScalar { .. }
                    | OperationKind::CallStructural { .. }
                    | OperationKind::CallStructuralWithScalarArguments { .. }
                    | OperationKind::BoundaryCall { .. }
                    | OperationKind::PortWrite { .. }
                    | OperationKind::RegisterAccess { .. }
                    | OperationKind::IntegerConstant { .. }
                    | OperationKind::BooleanConstant { .. }
                    | OperationKind::IeeeFloatConstant { .. }
                    | OperationKind::FloatResultPolicy { .. }
                    | OperationKind::IeeeFloatCompare { .. }
                    | OperationKind::ScalarRepresentationView { .. }
                    | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
                    | OperationKind::ScalarStructuralField { .. }
                    | OperationKind::BooleanNot { .. }
                    | OperationKind::BooleanEqual { .. }
                    | OperationKind::IntegerEqual { .. }
                    | OperationKind::IntegerLessThan { .. }
                    | OperationKind::IntegerLessOrEqual { .. }
                    | OperationKind::IntegerBitwiseNot { .. }
                    | OperationKind::IntegerBitOp { .. }
                    | OperationKind::IntegerWiden { .. }
                    | OperationKind::IntegerExactCast { .. }
                    | OperationKind::IntegerBitwiseAnd { .. }
                    | OperationKind::IntegerBitwiseOr { .. }
                    | OperationKind::IntegerBitwiseXor { .. }
                    | OperationKind::WrappingIntegerShiftLeft { .. }
                    | OperationKind::WrappingIntegerShiftRight { .. }
                    | OperationKind::ExactIntegerShiftLeft { .. }
                    | OperationKind::ExactIntegerShiftRight { .. }
                    | OperationKind::ExactIntegerAdd { .. }
                    | OperationKind::ExactIntegerSubtract { .. }
                    | OperationKind::ExactIntegerMultiply { .. }
                    | OperationKind::ExactIntegerDivide { .. }
                    | OperationKind::ExactIntegerRemainder { .. }
                    | OperationKind::WrappingIntegerDivide { .. }
                    | OperationKind::WrappingIntegerRemainder { .. }
                    | OperationKind::SaturatingIntegerDivide { .. }
                    | OperationKind::SaturatingIntegerRemainder { .. }
                    | OperationKind::WrappingIntegerAdd { .. }
                    | OperationKind::SaturatingIntegerAdd { .. }
                    | OperationKind::WrappingIntegerSubtract { .. }
                    | OperationKind::SaturatingIntegerSubtract { .. }
                    | OperationKind::WrappingIntegerMultiply { .. }
                    | OperationKind::SaturatingIntegerMultiply { .. }
                    | OperationKind::TrappingInteger { .. }
                    | OperationKind::AtomicAccess { .. }
                    | OperationKind::ScalarSelect { .. }
                    | OperationKind::ScalarClassify { .. }
                    | OperationKind::ScalarDeclassify { .. }
                    | OperationKind::ReclassifyStorage { .. }
                    | OperationKind::AtomicFence { .. } => {}
                }
            }
        }
        Ok(())
    }

    fn resolve_proved_fixed_array_path(
        &self,
        root: PlaceId,
        path: &[terminal_psi::StructuralPathSegment],
        point: ProgramPoint,
        _flow: &terminal_semantics::descriptor_lifetimes::PreparedFlow,
        prove_index: &mut (impl IndexOracle + ?Sized),
        concerns: Construct,
    ) -> Checked<Option<Vec<terminal_psi::StructuralPathSegment>>> {
        use terminal_psi::{ArrayExtent, StructuralPathSegment, StructuralTypeShape};

        let root_type = self.root_type(root, concerns)?;
        let mut resolved = Vec::with_capacity(path.len());
        for segment in path {
            let StructuralPathSegment::RuntimeIndex { index, .. } = segment else {
                resolved.push(segment.clone());
                continue;
            };
            let Some(container) = terminal_semantics::runtime_structural_path_tip(
                self.type_index,
                root_type,
                &resolved,
            ) else {
                return Ok(None);
            };
            let StructuralTypeShape::FixedArray {
                length: ArrayExtent::Literal(extent),
                ..
            } = container.shape
            else {
                return Ok(None);
            };
            if extent == 0 {
                return Ok(None);
            }
            let Some(fixed) = prove_index.prove_fixed_index(point, *index, extent)? else {
                return Ok(None);
            };
            resolved.push(StructuralPathSegment::FixedIndex(fixed));
        }
        Ok(Some(resolved))
    }

    fn canonical_single_store_location(
        &self,
        references: &mut super::super::DescriptorAnalysis<'a>,
        raw: &DescriptorLocation,
        block: semantic_vocabulary::BlockId,
        position: usize,
        concerns: Construct,
    ) -> Option<DescriptorLocation> {
        let lineage = super::super::Lineage {
            root: raw.root,
            segments: raw.path.clone(),
        };
        let backing = self
            .backing(references, &lineage, block, position, concerns)
            .ok()?;
        backing
            .single_place()
            .and_then(super::super::Lineage::descriptor_location)
    }

    /// Recomputes every loan from the lowered form and refuses `tables`
    /// unless its `Loan` rows are exactly those, each once. Returns them in
    /// block and operation order, each call's loans in argument order.
    pub(super) fn formed(
        &self,
        references: &mut super::super::DescriptorAnalysis<'a>,
        analyses: &terminal_semantics::ModuleAnalyses<'_>,
        tables: &MachineTables,
        borrow_ends: Option<&[(EdgeId, PlaceId)]>,
        prove_index: &mut (impl IndexOracle + ?Sized),
    ) -> Checked<FormedLoans> {
        let module = analyses.module();
        let sites = crate::call_contracts::MachineCalls::new(self.lowered, tables)?;
        let mut claimed = LoanOccurrences::new(tables);
        let mut formed = Vec::new();
        let returns_reference = self
            .lowered
            .result
            .structural()
            .is_some_and(|result| self.type_index.contains_reference(result.structural_type));
        let mut flow = if returns_reference
            || self.lowered.structural_parameters.iter().any(|parameter| {
                self.type_index
                    .has_borrowed_storage(parameter.structural_type)
            })
            || self.lowered.blocks.iter().any(|block| {
                block
                    .structural_parameters
                    .iter()
                    .any(|parameter| parameter.access != StructuralAccess::Owned)
            })
            || self
                .lowered
                .blocks
                .iter()
                .flat_map(|block| &block.operations)
                .any(|operation| {
                    matches!(
                        operation.kind,
                        terminal_psi::OperationKind::EstablishReference { .. }
                            | terminal_psi::OperationKind::EstablishAccessReference { .. }
                            | terminal_psi::OperationKind::BorrowAt { .. }
                            | terminal_psi::OperationKind::UpgradeMutability { .. }
                            | terminal_psi::OperationKind::EstablishElementView { .. }
                            | terminal_psi::OperationKind::EstablishMutableElementView { .. }
                    )
                }) {
            Some(
                references
                    .flow_arc(self.machine)
                    .map_err(|error| graph_refusal(module, error))?,
            )
        } else {
            None
        };
        if let Some(flow) = flow.as_mut() {
            self.refine_proved_fixed_array_stores(references, flow, prove_index)?;
        }
        let header_ends = flow
            .as_mut()
            .map(|flow| self.borrow_header_ends(flow, analyses, borrow_ends))
            .unwrap_or_default();
        let flow_predecessors = flow
            .as_deref()
            .map(terminal_semantics::descriptor_lifetimes::FlowPredecessors::new);
        let tail_cutoff =
            flow.as_deref()
                .zip(flow_predecessors.as_ref())
                .map(|(flow, predecessors)| {
                    terminal_semantics::reference_ends::dead_tail_cutoff(
                        module,
                        self.lowered,
                        flow,
                        predecessors,
                    )
                });
        for block in &self.lowered.blocks {
            let mut before = ProgramPoint::BlockEntry(block.id);
            for (position, operation) in block.operations.iter().enumerate() {
                let concerns = Construct::Operation(operation.id);
                let pos_u32 = crate::position(position, self.machine)?;
                self.reference_loan(
                    references,
                    tables,
                    operation,
                    before,
                    flow.as_deref(),
                    flow_predecessors.as_ref(),
                    tail_cutoff.as_ref(),
                    &mut claimed,
                    &mut formed,
                )?;
                let arguments = operation.kind.structural_arguments();
                let site = InvocationSite::Operation(operation.id);
                let call = sites.get(site);
                let retained = if let Some(predecessors) = flow_predecessors.as_ref() {
                    terminal_semantics::reference_call_lifetimes_indexed(
                        module,
                        self.lowered,
                        operation,
                        references,
                        terminal_semantics::CallLifetimeIndex {
                            predecessors,
                            cutoff: tail_cutoff.as_ref(),
                            at: (block.id, pos_u32),
                            include_surviving: true,
                        },
                    )
                } else {
                    terminal_semantics::reference_call_lifetimes(
                        module,
                        self.lowered,
                        operation,
                        references,
                    )
                }
                .map_err(|error| graph_refusal(module, error))?;
                self.lent(
                    references,
                    module,
                    tables,
                    (concerns, before),
                    arguments,
                    call,
                    retained,
                    &mut claimed,
                    &mut formed,
                )?;
                before = ProgramPoint::AfterOperation(operation.id);
            }
            // A terminator that is a call lends as an operation does; the
            // loans of one that never returns are disposed of on its edge.
            if let Some(site) = crate::call_contracts::terminator_site(&block.terminator) {
                let (id, inputs) = sites.get(site).ok_or_else(|| {
                    self.foreign(
                        Construct::Block(block.id),
                        "terminal call lost its canonical inputs",
                    )
                })?;
                let first = formed.len();
                self.lent(
                    references,
                    module,
                    tables,
                    (Construct::Block(block.id), before),
                    inputs.structural_arguments,
                    Some((id, inputs)),
                    Vec::new(),
                    &mut claimed,
                    &mut formed,
                )?;
                self.carried(tables, block.terminator.edge(), &formed[first..])?;
            }
            let successors = block.terminator.successor_edges();
            for ((edge, target), arguments) in successors
                .into_iter()
                .zip(block.terminator.successor_block_arguments())
            {
                let concerns = Construct::Edge(edge);
                let before = ProgramPoint::Edge(edge);
                let at = self.loan_position(before, concerns)?;
                for (position, (argument, parameter)) in arguments
                    .iter()
                    .zip(&self.block(target)?.structural_parameters)
                    .enumerate()
                {
                    let Some(access) = reference_access(parameter.access) else {
                        continue;
                    };
                    let authority = terminal_semantics::structural_projection_authority(
                        self.lowered,
                        self.types,
                        argument,
                    )
                    .ok_or_else(|| {
                        self.foreign(concerns, "successor borrow has no actual parent permission")
                    })?;
                    let root = self
                        .lowered
                        .structural_place_type(argument.place)
                        .ok_or_else(|| {
                            self.foreign(
                                concerns,
                                "successor borrow has no original storage declaration",
                            )
                        })?;
                    if authority == parameter.access
                        && terminal_semantics::projection_stays_in_inline_storage(
                            self.type_index,
                            root,
                            &argument.path,
                        )
                    {
                        continue;
                    }
                    let raw = self.argument(argument, concerns)?;
                    let captured = self.interned(tables, &raw, concerns)?.ok_or_else(|| {
                        self.foreign(concerns, "successor borrow has no captured place row")
                    })?;
                    let resource = self.borrowed_resource(parameter);
                    let (expected_lender, parent, from, permitted) =
                        self.source_lender(&raw, &argument.path, access, resource, concerns)?;
                    let (obligation, lender) =
                        claimed.take(before, captured, access).ok_or_else(|| {
                            self.foreign(
                                concerns,
                                "new successor borrow has no exact Loan occurrence row",
                            )
                        })?;
                    if expected_lender.is_some_and(|expected| expected != lender) {
                        return Err(self.foreign(
                            concerns,
                            "successor lender differs from its original resource",
                        ));
                    }
                    let (flow_steps, predecessors) = flow
                        .as_deref()
                        .zip(flow_predecessors.as_ref())
                        .ok_or_else(|| {
                            self.foreign(concerns, "successor loan has no complete descriptor flow")
                        })?;
                    let lifetime =
                        terminal_semantics::descriptor_lifetimes::descriptor_successor_lifetime_indexed(
                            flow_steps,
                            predecessors,
                            tail_cutoff.as_ref(),
                            at,
                            (target, 0),
                            &terminal_semantics::descriptor_lifetimes::DescriptorLocation::whole(
                                parameter.place,
                            ),
                        )
                        .ok_or_else(|| {
                            self.foreign(concerns, "successor loan has no exact selected arrival")
                        })?;
                    let lineage = self.borrow_backing(
                        references,
                        &raw,
                        &argument.path,
                        resource,
                        at,
                        concerns,
                    )?;
                    if lifetime.live.contains(&at) {
                        if access.is_exclusive()
                            && lineage.is_pure_storage()
                            && lineage.storage().is_some_and(|backing| {
                                backing.single_place().is_some()
                                    && !backing.has_runtime_index()
                                    && backing.single_window().is_none()
                                    && backing.native_operand.is_none()
                            })
                        {
                            return Err(
                                self.successor_conflict(concerns, LoanConflict::TwiceExclusive)
                            );
                        }
                        return Err(self.unsupported(
                            concerns,
                            "successor loan crosses its own formation without a fresh occurrence",
                        ));
                    }

                    formed.push(Formed {
                        call_input: None,
                        upgrades_shared: false,
                        obligation,
                        invocation: None,
                        position,
                        access,
                        lineage,
                        parent,
                        lender,
                        selected_parents: std::sync::Arc::default(),
                        from,
                        permitted,
                        at,
                        formed_in: target,
                        lifetime: Some(lifetime),
                        returned_by: None,
                        holder: Some(parameter.place),
                    });
                }
            }
        }
        if let Some(obligation) = claimed.first_unclaimed() {
            return Err(self.foreign(
                Construct::Obligation(obligation),
                "a loan row that no call or reference formation owns",
            ));
        }
        let mut duration_loan_by_obligation = vec![None; tables.obligations.len()];
        for (loan_index, loan) in formed.iter().enumerate() {
            if loan.invocation.is_some()
                && loan.lifetime.is_none()
                && let Some(slot) =
                    duration_loan_by_obligation.get_mut(index(loan.obligation.get()))
            {
                slot.get_or_insert(loan_index);
            }
        }
        let mut disposed = super::super::InlineBitset::new();
        for (edge, row) in tables.edges.iter() {
            for disposition in &row.dispositions {
                let Some(loan_index) = duration_loan_by_obligation
                    .get(index(disposition.obligation.get()))
                    .copied()
                    .flatten()
                else {
                    continue;
                };
                let loan = &formed[loan_index];
                let invocation = tables
                    .invocations
                    .get(loan.invocation.unwrap())
                    .ok_or_else(|| {
                        self.foreign(Construct::Edge(edge), "disposed loan has no invocation")
                    })?;
                let expected = match invocation.site {
                    InvocationSite::InvokeNoNormal(site)
                    | InvocationSite::ExternalCompletion(site) => site,
                    // Cleanup owns an exact edge/action invocation but returns
                    // normally. It cannot consume a duration loan as a terminal
                    // transfer; its contained references follow cleanup cohorts.
                    InvocationSite::Operation(_) | InvocationSite::Cleanup { .. } => {
                        return Err(self.foreign(
                            Construct::Edge(edge),
                            "normal call loan has an edge disposition",
                        ));
                    }
                };
                if expected != edge
                    || disposition.fate != Fate::Consumed
                    || !disposed.insert(index(loan.obligation.get()))
                {
                    return Err(self.foreign(
                        Construct::Edge(edge),
                        "loan disposition repeats or differs from its terminal transfer",
                    ));
                }
            }
        }
        Ok(FormedLoans {
            loans: formed,
            header_ends,
            flow,
        })
    }

    /// The advertised return paths must be the paths the body actually
    /// returns. A header cannot turn a local borrow into caller-owned storage.
    pub(super) fn reference_results(
        &self,
        references: &mut super::super::DescriptorAnalysis<'a>,
        module: &terminal_psi::TerminalModule,
    ) -> Checked<()> {
        let Some(result) = self.lowered.result.structural().filter(|result| {
            self.type_index
                .contains_concrete_reference(result.structural_type)
        }) else {
            return Ok(());
        };
        let concerns = Construct::Machine;
        let contents = references
            .result_contents(module, self.machine)
            .ok_or_else(|| {
                self.unsupported(
                    concerns,
                    "reference result has no complete actual return-source correspondence",
                )
            })?;
        let actual = terminal_semantics::reference_result_contents(
            self.types,
            &self.lowered.structural_parameters,
            result,
            &contents,
        )
        .map_err(|reason| self.reference_result_refusal(concerns, reason))?;
        if actual != result.reference_sources {
            return Err(self.foreign(
                concerns,
                "reference result origins do not match its actual returned backing",
            ));
        }
        Ok(())
    }

    fn reference_result_refusal(&self, concerns: Construct, reason: &str) -> Refusal {
        match reason {
            "reference result exceeds its input storage access"
            | "unknown contents were transferred without owned access"
            | "indexed generic contents require a copyable element with a known backing"
            | "reference result retains an unresolved spatial origin"
            | "reference result backing needs its actual admitted producer"
            | "reference result needs a static retained input projection"
            | "reference result needs a static captured input path"
            | "returned invocation reference exceeds its admitted typed region"
            | "native reference result changes its admitted pointee or access" => {
                crate::refusal(RefusalReason::Violation, self.machine, concerns, reason)
            }
            _ => self.foreign(concerns, reason),
        }
    }

    /// The arrival's address loan stays in its activation-local carrier.
    /// A different loan stored through that address is reference contents in
    /// the original storage and still needs caller output correspondence.
    pub(super) fn retained_in_caller_storage(
        &self,
        references: &mut super::super::DescriptorAnalysis<'a>,
        loan: &Formed,
        name: &DescriptorLocation,
        at: (semantic_vocabulary::BlockId, u32),
        concerns: Construct,
    ) -> Checked<bool> {
        let borrowed_arrival = self.is_borrowed_arrival(name.root, concerns)?;
        if !borrowed_arrival {
            let Some(parameter) = terminal_semantics::arrival_parameter(self.lowered, name.root)
                .filter(|parameter| parameter.access != StructuralAccess::Owned)
            else {
                return Ok(false);
            };
            // A direct view lends payload storage. Its descriptor belongs
            // to this activation even when the payload belongs to a caller.
            return Ok(!name.path.is_empty()
                || !terminal_semantics::borrowed_view_payload_parameter(
                    parameter,
                    self.type_index,
                ));
        }
        let selected = super::super::Lineage {
            root: name.root,
            segments: name.path.clone(),
        };
        if name.path.is_empty() && loan.holder == Some(name.root) {
            return Ok(false);
        }
        let backing = self.backing(references, &selected, at.0, at.1 as usize, concerns)?;
        if name.path.is_empty()
            && loan.lineage.is_pure_storage()
            && loan
                .lineage
                .storage()
                .is_some_and(|region| region.same_single_region(&backing))
        {
            return Ok(false);
        }
        if backing
            .single_place()
            .is_some_and(|place| *place == selected)
        {
            return Err(self.foreign(
                concerns,
                "internal compiler error: saved reference is missing its original backing storage",
            ));
        }
        if name.path.is_empty() && backing.single_place().is_none() {
            // A list of possible addresses cannot distinguish an address
            // loan from a different loan stored through that same carrier.
            return Err(self.unsupported(
                concerns,
                "retained reference needs exact arrival-loan correspondence across its backings",
            ));
        }
        // Caller-storage retention is a MAY property: one caller-backed
        // alternative is enough to require its checked output correspondence.
        Ok(!backing.all_roots(|root| self.incoming(root).is_none()))
    }

    /// Authenticate a loan retained in caller-lent storage at a normal return:
    /// no local stack backing or `Owner` lender may escape, the machine must
    /// publish a complete `stored_effects` summary, and every caller-backed
    /// destination alternative must match a non-empty published stored effect.
    fn verify_caller_storage_retention(
        &self,
        references: &mut super::super::DescriptorAnalysis<'a>,
        loan: &Formed,
        name: &DescriptorLocation,
        at: (semantic_vocabulary::BlockId, u32),
        formed: &[Formed],
        by_obligation: &[Option<usize>],
        stored_effects: &mut Option<
            Option<Vec<terminal_semantics::descriptor_results::DescriptorStoredEffect>>,
        >,
        concerns: Construct,
    ) -> Checked<()> {
        use semantic_vocabulary::StructuralPlaceKind;
        use terminal_semantics::descriptor_results::DescriptorContentsStep;

        if let Some(backing) = loan.lineage.storage() {
            for region in backing.possible_regions() {
                if !matches!(
                    self.root_kind(region.root, concerns)?,
                    StructuralPlaceKind::Parameter { .. }
                ) {
                    return Err(crate::refusal(
                        RefusalReason::Violation,
                        self.machine,
                        concerns,
                        "a reference retained in caller storage cannot borrow local storage; local storage cannot establish that promise",
                    ));
                }
            }
        }
        // Walk every ancestor chain of this loan: no root lender may be
        // activation-owned storage (other than immutable program-image bytes).
        let mut visited = super::super::InlineBitset::new();
        let mut pending = vec![loan];
        while let Some(current) = pending.pop() {
            if let Some(slot) = by_obligation
                .get(index(current.obligation.get()))
                .copied()
                .flatten()
                && !visited.insert(slot)
            {
                continue;
            }
            let mut has_parent = false;
            for &parent_id in current.immediate_parents() {
                has_parent = true;
                let parent = self.loan_parent(parent_id, formed, by_obligation, concerns)?;
                pending.push(parent);
            }
            if !has_parent
                && current.lender == Lender::Owner
                && !current.lineage.is_pure_immutable_images()
            {
                return Err(crate::refusal(
                    RefusalReason::Violation,
                    self.machine,
                    concerns,
                    "a reference retained in caller storage cannot descend from local owned storage",
                ));
            }
        }
        let effects = stored_effects
            .get_or_insert_with(|| references.stored_effects(self.machine))
            .as_deref()
            .ok_or_else(|| {
                self.unsupported(
                    concerns,
                    "a reference retained in caller storage needs its checked output-loan correspondence",
                )
            })?;
        let selected = super::super::Lineage {
            root: name.root,
            segments: name.path.clone(),
        };
        let dest_backing = self.backing(references, &selected, at.0, at.1 as usize, concerns)?;
        let covers_path = |steps: &[DescriptorContentsStep], segments: &[DescriptorPathSegment]| {
            steps.len() == segments.len()
                && steps
                    .iter()
                    .zip(segments)
                    .all(|(step, segment)| match step {
                        DescriptorContentsStep::Address(expected) => expected == segment,
                        DescriptorContentsStep::Element { .. } => matches!(
                            segment,
                            DescriptorPathSegment::FixedIndex(_)
                                | DescriptorPathSegment::RuntimeIndex { .. }
                                | DescriptorPathSegment::AnyElement
                        ),
                    })
        };
        let mut matched_caller = false;
        for region in dest_backing.possible_regions() {
            if self.incoming(region.root).is_none() {
                continue;
            }
            matched_caller = true;
            let Some(parameter) = terminal_psi::structural_parameter_position(
                &self.lowered.structural_parameters,
                region.root,
            ) else {
                return Err(self.foreign(
                    concerns,
                    "a reference retained in caller storage lost its parameter identity",
                ));
            };
            if !effects.iter().any(|effect| {
                effect.parameter == parameter
                    && !effect.origins.is_empty()
                    && covers_path(&effect.steps, &region.segments)
            }) {
                return Err(self.unsupported(
                    concerns,
                    "a reference retained in caller storage needs its checked output-loan correspondence",
                ));
            }
        }
        if !matched_caller {
            return Err(self.foreign(
                concerns,
                "a reference retained in caller storage lost its incoming backing",
            ));
        }
        Ok(())
    }

    /// Returning a child keeps its incoming backing, but cannot leave an
    /// intermediate local parent or another child undisposed. Check each
    /// actual return against the existing occurrence/cohort judgment; names
    /// without a proved disposition remain unavailable.
    pub(super) fn reference_completions(
        &self,
        references: &mut super::super::DescriptorAnalysis<'a>,
        module: &terminal_psi::TerminalModule,
        formed: &[Formed],
        by_obligation: &[Option<usize>],
        flow: Option<&terminal_semantics::descriptor_lifetimes::PreparedFlow>,
    ) -> Checked<()> {
        use terminal_semantics::ReferenceCompletionOccurrence;
        let result = self
            .lowered
            .result
            .structural()
            .filter(|result| self.type_index.contains_reference(result.structural_type));
        if result.is_none() && formed.iter().all(|loan| loan.lifetime.is_none()) {
            return Ok(());
        }
        let mut stored_effects = None;
        for block in &self.lowered.blocks {
            let (source, cleanup_actions) = match &block.terminator {
                terminal_psi::Terminator::ReturnStructural {
                    source,
                    cleanup_actions,
                    ..
                } => (Some(*source), cleanup_actions),
                terminal_psi::Terminator::Return {
                    cleanup_actions, ..
                }
                | terminal_psi::Terminator::ReturnUnit {
                    cleanup_actions, ..
                } => (None, cleanup_actions),
                terminal_psi::Terminator::EliminateEmpty { .. }
                | terminal_psi::Terminator::InvokeNoNormal { .. }
                | terminal_psi::Terminator::ExternalCompletion { .. }
                | terminal_psi::Terminator::Jump { .. }
                | terminal_psi::Terminator::Conditional { .. }
                | terminal_psi::Terminator::StructuralCase { .. }
                | terminal_psi::Terminator::Crash { .. }
                | terminal_psi::Terminator::PrivilegeExit { .. } => continue,
            };
            let concerns = Construct::Block(block.id);
            let at = (
                block.id,
                u32::try_from(block.operations.len()).map_err(|_| {
                    self.foreign(concerns, "reference completion position overflows")
                })?,
            );
            let mut retained_in_caller = Vec::new();
            for loan in formed {
                if let Some(names) = loan.lifetime.as_ref().and_then(|lifetime| {
                    lifetime
                        .surviving
                        .get(&at)
                        .or_else(|| lifetime.authorized.get(&at))
                }) {
                    for name in names {
                        if self.retained_in_caller_storage(references, loan, name, at, concerns)? {
                            self.verify_caller_storage_retention(
                                references,
                                loan,
                                name,
                                at,
                                formed,
                                by_obligation,
                                &mut stored_effects,
                                concerns,
                            )?;
                            if !retained_in_caller.contains(&loan.obligation) {
                                retained_in_caller.push(loan.obligation);
                            }
                        }
                    }
                }
            }
            let mut returned = Vec::new();
            if let Some((source, result)) = source.zip(result) {
                for mapping in &result.reference_sources {
                    let descriptor = self
                        .type_index
                        .descriptor_location(source, result.structural_type, &mapping.path, None)
                        .ok_or_else(|| {
                            self.foreign(
                                concerns,
                                "returned reference has no actual result descriptor",
                            )
                        })?;
                    // The published mapping covers the whole result. At this
                    // return only an inhabited alternative can carry a loan.
                    let inactive = descriptor.path.iter().enumerate().any(|(index, segment)| {
                        let DescriptorPathSegment::Case(case) = segment else {
                            return false;
                        };
                        let subject = DescriptorLocation {
                            root: descriptor.root,
                            path: descriptor.path[..index].to_vec(),
                        };
                        references.case_feasibility(
                            self.lowered.id, at,
                            &terminal_semantics::descriptor_results::DescriptorCasePredicate {
                                subject: subject.into(),
                                case: *case,
                            },
                        ) == terminal_semantics::descriptor_results::FlowFeasibility::ProvedImpossible
                    });
                    if inactive {
                        continue;
                    }
                    let sources = terminal_semantics::borrowed_loan_sources(
                        module,
                        self.lowered,
                        references,
                        at,
                        &descriptor,
                        formed.iter().filter_map(|loan| {
                            loan.lifetime.as_ref().map(|life| (loan.obligation, life))
                        }),
                    )
                    .and_then(terminal_semantics::BorrowedLoanSources::returned_loans)
                    .map_err(|reason| self.loan_source_refusal(concerns, reason))?;
                    returned.extend(sources);
                }
            }
            if returned.is_empty() && retained_in_caller.is_empty() {
                // Incoming occurrences were authenticated above. With no
                // local result loan or caller-storage output, ordinary loan
                // and affine cleanup own the local remainder.
                continue;
            }
            // Only a formation on a path to this return can have a descriptor
            // to dispose here. Keep ancestors that did execute even when all
            // their local names were lost before the return.
            let mut arriving = arena::IdSet::new();
            let mut pending = vec![block.id];
            while let Some(source) = pending.pop() {
                if arriving.insert(source) {
                    pending.extend_from_slice(self.graph.predecessors(source)?);
                }
            }
            let occurrences = formed
                .iter()
                .filter(|loan| arriving.contains(loan.formed_in))
                .map(|loan| {
                    let is_returned = returned.contains(&loan.obligation);
                    let is_in_caller_storage = retained_in_caller.contains(&loan.obligation);
                    let disposed = if is_returned || is_in_caller_storage {
                        false
                    } else if let Some(lifetime) = &loan.lifetime {
                        terminal_semantics::disposed_reference_on_return(
                            self.lowered,
                            self.types,
                            lifetime,
                            loan.formed_in,
                            at,
                            cleanup_actions,
                            flow,
                        )
                    } else {
                        // Its normal call completion closes a duration-only loan.
                        loan.invocation.is_some()
                    };
                    ReferenceCompletionOccurrence {
                        identity: &loan.obligation,
                        parents: loan.immediate_parents().collect(),
                        returned: is_returned,
                        in_caller_storage: is_in_caller_storage,
                        disposed,
                    }
                })
                .collect::<Vec<_>>();
            terminal_semantics::validate_reference_result_completion(&occurrences).map_err(
                |reason| match reason {
                    terminal_semantics::ReferenceCompletionError::DuplicateOccurrence
                    | terminal_semantics::ReferenceCompletionError::MissingParent
                    | terminal_semantics::ReferenceCompletionError::CyclicAncestry => {
                        self.foreign(concerns, reason.description())
                    }
                    terminal_semantics::ReferenceCompletionError::UndisposedParent => {
                        crate::refusal(
                            RefusalReason::Violation,
                            self.machine,
                            concerns,
                            reason.description(),
                        )
                    }
                    terminal_semantics::ReferenceCompletionError::SurvivingChild => crate::refusal(
                        RefusalReason::ConflictingLoan(LoanConflict::ReleaseBeforeChildren),
                        self.machine,
                        concerns,
                        reason.description(),
                    ),
                },
            )?;
        }
        Ok(())
    }
}
