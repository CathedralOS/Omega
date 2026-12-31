// Resolves reference backings, canonical and observed inline regions, nominal
// ancestor partitions, and argument reads or vacations during the ownership walk.

use super::*;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Observation {
    Exact,
    ThroughDescriptor,
    RepresentationView,
    ArrayRegion,
}

impl<'a> Analysis<'a> {
    pub(super) fn root(&self, root: PlaceId) -> Result<Option<&Root>, Error> {
        self.roots
            .get(index(root.get())?)
            .map(Option::as_ref)
            .ok_or(Error::malformed("place is outside the machine"))
    }

    /// Resolves a reference path's backing storage at its use site so reassignment
    /// cannot retarget a vacancy.
    pub(super) fn backings(
        &mut self,
        state: &WorkState,
        root: PlaceId,
        path: &[StructuralPathSegment],
        site: Site,
        restoring_reference: Option<&[StructuralPathSegment]>,
    ) -> Result<WindowBacking, Error> {
        if !path.contains(&StructuralPathSegment::Referent) {
            return Ok(WindowBacking::Exact((root, path.to_vec())));
        }
        let body = self
            .body
            .ok_or(Error::malformed("a window has no machine"))?;
        let declared = body.structural_place_type(root).ok_or(Error::malformed(
            "a borrowed window has no typed reference carrier",
        ))?;
        let (carrier, _) = self.observed(root, path)?;
        self.read(state, root, &carrier, site)?;
        let (lookup_path, trailing_path) = match path
            .iter()
            .position(|segment| matches!(segment, StructuralPathSegment::RuntimeIndex { .. }))
        {
            Some(position) if path[..position].contains(&StructuralPathSegment::Referent) => {
                (&path[..position], &path[position..])
            }
            _ => (path, &[][..]),
        };
        let location = self
            .type_index
            .descriptor_location(root, declared, lookup_path, None)
            .ok_or(Error::unsupported(
                "a borrowed window has no exact captured path",
            ))?;
        let machine = body.id;
        let position = self
            .position
            .ok_or(Error::malformed("a window has no use position"))?;
        let references = self.references.as_mut().ok_or(Error::unsupported(
            "a borrowed reference window requires its module's exact backing",
        ))?;
        if let Some(captured) = references.location(machine, position, &location) {
            let declaration = body
                .structural_place_type(captured.root)
                .ok_or(Error::malformed(
                    "a borrowed window has no typed lender storage",
                ))?;
            let mut path = self
                .type_index
                .descriptor_path(declaration, &captured.path)
                .ok_or(Error::malformed(
                    "a borrowed window has no typed lender path",
                ))?;
            path.extend_from_slice(trailing_path);
            return Ok(WindowBacking::Exact((captured.root, path)));
        }
        let unresolved =
            || Error::unsupported("a borrowed window has no exact live backing correspondence");
        let family =
            match references.captured_storage_family_if_active(machine, position, &location) {
                Ok(Some(family)) => family,
                Ok(None) => return Ok(WindowBacking::Alternatives(Vec::new())),
                Err(_) => {
                    if !trailing_path.is_empty() {
                        return Err(unresolved());
                    }
                    // Only handback checks may inspect closed initializer lenders, not moves.
                    let path = restoring_reference.ok_or_else(unresolved)?;
                    let homes = crate::packages::local_mutable_field_homes(
                        self.module.ok_or_else(unresolved)?,
                        body,
                        position,
                        references,
                        root,
                        path,
                        None,
                    )
                    .ok_or_else(unresolved)?;
                    return Ok(WindowBacking::Alternatives(homes));
                }
            };
        if self.placed_transfers
            && family.iter().any(|origin| {
                matches!(
                    origin,
                    crate::descriptor_results::DescriptorCallOrigin::AccessFormation { .. }
                )
            })
        {
            if family.iter().all(|origin| matches!(origin,
                crate::descriptor_results::DescriptorCallOrigin::AccessFormation { projection, .. }
                    if projection.is_resident_extent_view()
            )) {
                let mut common: Option<resident::Location> = None;
                for origin in family {
                    let Some(target) = self.resident_location(origin, trailing_path)? else {
                        return Ok(WindowBacking::Resident(None));
                    };
                    if common.as_ref().is_some_and(|other| !other.agrees(&target)) {
                        return Ok(WindowBacking::Resident(None));
                    }
                    common = Some(target);
                }
                return Ok(WindowBacking::Resident(common));
            }
            let mut targets = Vec::new();
            let unique = family.len() == 1;
            for origin in family {
                let crate::descriptor_results::DescriptorCallOrigin::AccessFormation {
                    machine: origin_machine,
                    operation,
                    projection,
                    ..
                } = origin
                else {
                    return Err(unresolved());
                };
                let mut found: Option<(BlockId, usize, std::borrow::Cow<'_, StructuralArgument>)> =
                    None;
                if origin_machine == machine {
                    'find_access: for block_slot in 0..self.body_view.block_count() {
                        let block_id = self.body_view.block_id_at(block_slot);
                        for at in 0..self.body_view.block_op_count(block_slot) {
                            match self.body_view {
                                BodyView::Blocks(blocks) => {
                                    let candidate = &blocks[block_slot].operations[at];
                                    if let terminal_psi::OperationKind::EstablishAccessReference {
                                        source,
                                        resident: None,
                                    } = &candidate.kind
                                        && candidate.id == operation
                                    {
                                        found = Some((
                                            block_id,
                                            at,
                                            std::borrow::Cow::Borrowed(source),
                                        ));
                                        break 'find_access;
                                    }
                                }
                                BodyView::Slab { slab, span } => {
                                    let row = &slab.block_ops(&slab.blocks(span)[block_slot])[at];
                                    if row.op_tag()
                                        != Some(
                                            terminal_psi::machines::body_slab::OpTag::EstablishAccessReference,
                                        )
                                        || row.header(slab).id != operation
                                    {
                                        continue;
                                    }
                                    if let terminal_psi::OperationKind::EstablishAccessReference {
                                        source,
                                        resident: None,
                                    } = row.decode_kind(slab)
                                    {
                                        found =
                                            Some((block_id, at, std::borrow::Cow::Owned(source)));
                                        break 'find_access;
                                    }
                                }
                            }
                        }
                    }
                }
                let Some((block, at, source)) = found else {
                    // Resident extents name remote storage, never local fields or vacancies.
                    if restoring_reference.is_some() {
                        continue;
                    }
                    return Err(unresolved());
                };
                if self.resolving_formations.contains(&operation) {
                    return Err(unresolved());
                }
                let mut suffix = projection.captured_storage_path().ok_or_else(unresolved)?;
                suffix.extend_from_slice(trailing_path);
                let at = u32::try_from(at)
                    .map_err(|_| Error::malformed("access formation position overflows"))?;
                let used_at = self.position.replace((block, at));
                self.resolving_formations.push(operation);
                let backing = self.backings(state, source.place, &source.path, site, None);
                self.resolving_formations.pop();
                self.position = used_at;
                let backing = backing?;
                let exact = matches!(backing, WindowBacking::Exact(_));
                for (owner, path) in backing.targets() {
                    let mut path = path.clone();
                    path.extend_from_slice(&suffix);
                    targets.push((*owner, path));
                }
                if unique && exact {
                    return Ok(WindowBacking::Exact(targets.pop().ok_or_else(unresolved)?));
                }
            }
            return Ok(WindowBacking::Alternatives(targets));
        }
        let unique = family.len() == 1;
        let mut exact_candidate = unique;
        let targets = family
            .into_iter()
            .filter_map(|origin| {
                // Opaque native addresses point to external storage with no local vacancy.
                if matches!(
                    origin,
                    crate::descriptor_results::DescriptorCallOrigin::NativeAddress { .. }
                        | crate::descriptor_results::DescriptorCallOrigin::AccessFormation { .. }
                ) {
                    exact_candidate = false;
                    return None;
                }
                let crate::descriptor_results::DescriptorCallOrigin::Argument {
                    source,
                    projection,
                } = origin
                else {
                    return Some(Err(unresolved()));
                };
                // Sub-view references (e.g. `@mutable row[a..b] as @mutable [T; N]`) and
                // `WithinRegion` results have no static lender path and cannot hold vacancies.
                if projection.window.is_some() || projection.is_within_region_enclosing_storage() {
                    exact_candidate = false;
                    return None;
                }
                if projection.is_native_enclosing_storage() || projection.is_resident_extent_view()
                {
                    exact_candidate = false;
                }
                Some(
                    projection
                        .captured_storage_path()
                        .ok_or_else(unresolved)
                        .map(|mut path| {
                            if path.contains(&StructuralPathSegment::AllElements) {
                                exact_candidate = false;
                            }
                            path.extend_from_slice(trailing_path);
                            (source, path)
                        }),
                )
            })
            .collect::<Result<Vec<_>, _>>()?;
        if exact_candidate && targets.len() == 1 {
            return Ok(WindowBacking::Exact(
                targets.into_iter().next().ok_or_else(unresolved)?,
            ));
        }
        Ok(WindowBacking::Alternatives(targets))
    }

    /// Resolves one exact backing place for a move or store; fails if multiple targets exist.
    pub(super) fn backing(
        &mut self,
        state: &WorkState,
        root: PlaceId,
        path: &[StructuralPathSegment],
        site: Site,
    ) -> Result<(PlaceId, Vec<StructuralPathSegment>), Error> {
        match self.backings(state, root, path, site, None)? {
            WindowBacking::Exact(target) => Ok(target),
            WindowBacking::Resident(_) | WindowBacking::Alternatives(_) => Err(Error::unsupported(
                "a borrowed window has no exact live backing correspondence",
            )),
        }
    }

    pub(super) fn relation_fn<'b>(
        index_relations: &'b mut Option<IndexRelations>,
        body: Option<&'b TerminalMachine>,
        body_view: BodyView<'b>,
        module: Option<&'b terminal_psi::TerminalModule>,
        block: Option<BlockId>,
    ) -> impl FnMut(IndexSelector, IndexSelector) -> IndexRelation + 'b {
        move |left, right| {
            if left == right {
                return IndexRelation::Equal;
            }
            if let (IndexSelector::Fixed(left_index), IndexSelector::Fixed(right_index)) =
                (left, right)
            {
                return if left_index == right_index {
                    IndexRelation::Equal
                } else {
                    IndexRelation::NotEqual
                };
            }
            let (Some(body), Some(block)) = (body, block) else {
                return IndexRelation::Unknown;
            };
            let relations = index_relations
                .get_or_insert_with(|| IndexRelations::with_module_body(body, body_view, module));
            relations.relation(block, left, right)
        }
    }

    pub(super) fn canonical(
        &self,
        root: PlaceId,
        path: &[StructuralPathSegment],
    ) -> Result<Vec<Segment>, Error> {
        let declaration = self
            .root(root)?
            .ok_or(Error::malformed("untracked affine root"))?;
        crate::canonical_inline_region(self.type_index, declaration.structural_type, path).ok_or(
            Error::unsupported("affine projection outside the static structural vocabulary"),
        )
    }

    pub(super) fn affine_path(
        &self,
        root: PlaceId,
        path: &[StructuralPathSegment],
    ) -> Result<Vec<AffineSegment>, Error> {
        let declaration = self
            .root(root)?
            .ok_or(Error::malformed("untracked affine root"))?;
        // Only an incoming exclusive view lends its elements as windows of
        // this root. An owned descriptor or a view stored inside a record
        // never owns the backing collection.
        if declaration.exclusive
            && !declaration.owned
            && let [
                StructuralPathSegment::RuntimeIndex { index, .. },
                suffix @ ..,
            ] = path
            && let Some(StructuralTypeShape::ElementView {
                element,
                access: None | Some(StructuralAccess::MutableBorrow),
            }) = self
                .type_index
                .find(declaration.structural_type)
                .map(|record| &record.shape)
            && let Some(selected) =
                canonical_affine_inline_region(self.type_index, *element, suffix)
        {
            let mut prefixed = Vec::with_capacity(selected.len() + 1);
            prefixed.push(AffineSegment::RuntimeIndex(*index));
            prefixed.extend(selected);
            return Ok(prefixed);
        }
        canonical_affine_inline_region(self.type_index, declaration.structural_type, path).ok_or(
            Error::unsupported("affine projection outside the static structural vocabulary"),
        )
    }

    /// Returns true if every nominal-cleanup ancestor along `path` has been decomposed.
    pub(super) fn nominal_ancestors_partitioned(
        &mut self,
        state: &WorkState,
        place: PlaceId,
        path: &[AffineSegment],
    ) -> Result<bool, Error> {
        let root = self
            .root(place)?
            .ok_or(Error::malformed("nominal projection has no affine root"))?;
        let region = *state
            .regions
            .get(index(place.get())?)
            .ok_or(Error::malformed("nominal projection has no storage row"))?;
        self.check_nominal_ancestors(root.structural_type, region, path)
    }

    pub(super) fn check_nominal_ancestors(
        &mut self,
        root_type: StructuralTypeId,
        mut region: RegionHandle,
        mut path: &[AffineSegment],
    ) -> Result<bool, Error> {
        let mut declaration = self
            .type_index
            .find(root_type)
            .ok_or(Error::malformed("nominal projection has no root type"))?;
        let block = self.position.map(|(block, _)| block);
        let mut rel = Self::relation_fn(
            &mut self.index_relations,
            self.body,
            self.body_view,
            self.module,
            block,
        );
        while !path.is_empty() {
            if declaration.nominal_cleanup.is_some()
                && !(region.is_some() && self.regions.mode(region) == Mode::Components)
            {
                return Ok(false);
            }
            // A sum case selects a payload; pair it with its field as one typed step.
            let count = match path {
                [
                    AffineSegment::Static(Segment::Case(_)),
                    AffineSegment::Static(Segment::Field(_)),
                    ..,
                ] => 2,
                [AffineSegment::Static(Segment::Case(_)), ..] => {
                    return Err(Error::malformed("nominal projection ends at a case roster"));
                }
                _ => 1,
            };
            let (step, remaining) = path.split_at(count);
            // Only strict ancestors need a structural type; terminal scalar fields need not.
            if remaining.is_empty() {
                return Ok(true);
            }
            declaration = affine_path_tip(self.type_index, declaration.id, step)
                .ok_or(Error::malformed("nominal projection has an untyped child"))?;
            for segment in step {
                if region.is_some() {
                    let children = self.regions.children_of(region);
                    region = if let Some(query) = segment.index_selector() {
                        children
                            .iter()
                            .find_map(|child| {
                                child
                                    .segment
                                    .index_selector()
                                    .is_some_and(|existing| {
                                        rel(query, existing) == IndexRelation::Equal
                                    })
                                    .then_some(child.handle)
                            })
                            .unwrap_or(RegionHandle::NONE)
                    } else {
                        children
                            .binary_search_by_key(segment, |child| child.segment)
                            .ok()
                            .map_or(RegionHandle::NONE, |position| children[position].handle)
                    };
                }
            }
            path = remaining;
        }
        Ok(true)
    }

    /// Returns the region that reading `path` under `root` depends on, and whether it is exact.
    ///
    /// Inline projections (including runtime-indexed fixed arrays) use their own region.
    /// Reads through a reference/view depend only on the live descriptor (loan checking checks
    /// the backing). Non-inline runtime-indexed paths fall back to the enclosing fixed array.
    pub(super) fn observed(
        &self,
        root: PlaceId,
        path: &[StructuralPathSegment],
    ) -> Result<(Vec<AffineSegment>, bool), Error> {
        let (region, observation) = self.observed_region(root, path)?;
        Ok((region, observation == Observation::Exact))
    }

    pub(super) fn observed_region(
        &self,
        root: PlaceId,
        path: &[StructuralPathSegment],
    ) -> Result<(Vec<AffineSegment>, Observation), Error> {
        match self.affine_path(root, path) {
            Ok(exact) => return Ok((exact, Observation::Exact)),
            Err(Error::Unsupported { .. }) => {}
            Err(malformed) => return Err(malformed),
        }
        let outside =
            Error::unsupported("affine projection outside the static structural vocabulary");
        let declaration = self
            .root(root)?
            .ok_or(Error::malformed("untracked affine root"))?;
        if let Some((StructuralPathSegment::FixedRange { start, end }, backing)) = path.split_last()
        {
            crate::runtime_structural_path_tip(
                self.type_index,
                declaration.structural_type,
                backing,
            )
            .and_then(|array| array.shape.fixed_range_element(*start, *end))
            .ok_or(outside)?;
            let (mut region, observation) = self.observed_region(root, backing)?;
            if observation == Observation::Exact {
                region.push(AffineSegment::Window {
                    start: *start,
                    end: *end,
                });
                return Ok((region, Observation::ArrayRegion));
            }
            return Ok((region, observation));
        }
        // Reads through borrowed descriptors need a live descriptor; loan checking checks backing.
        let descriptor = path.iter().enumerate().find_map(|(position, segment)| {
            if !matches!(
                segment,
                StructuralPathSegment::Referent
                    | StructuralPathSegment::FixedIndex(_)
                    | StructuralPathSegment::RuntimeIndex { .. }
            ) {
                return None;
            }
            let (prefix, carrier) = crate::canonical_static_projection(
                self.type_index,
                declaration.structural_type,
                &path[..position],
            )?;
            carrier.shape.is_borrowed_descriptor().then_some(prefix)
        });
        if let Some(descriptor) = descriptor {
            crate::runtime_read_projection_tip(self.type_index, declaration.structural_type, path)
                .ok_or(outside)?;
            return Ok((static_path(&descriptor), Observation::ThroughDescriptor));
        }
        // Representation views require the inline prefix to stay available and disallow moves.
        if let Some(position) = path
            .iter()
            .position(|segment| matches!(segment, StructuralPathSegment::RepresentationView { .. }))
        {
            crate::runtime_read_projection_tip(self.type_index, declaration.structural_type, path)
                .ok_or(outside)?;
            let (prefix, _) = self.observed(root, &path[..position])?;
            return Ok((prefix, Observation::RepresentationView));
        }
        let array = runtime_array_region(self.type_index, declaration.structural_type, path)
            .ok_or(outside)?;
        Ok((static_path(&array), Observation::ArrayRegion))
    }

    pub(super) fn observed_field(
        &self,
        place: PlaceId,
        path: &[StructuralPathSegment],
        field: Option<semantic_vocabulary::StructuralFieldId>,
    ) -> Result<(Vec<AffineSegment>, Observation), Error> {
        if field.is_none() {
            return self.observed_region(place, path);
        }
        let root = self
            .root(place)?
            .ok_or(Error::malformed("field has no tracked home"))?;
        let selected = field_path(self.type_index, root.structural_type, path, field)?;
        self.observed_region(place, &selected)
    }

    pub(super) fn unavailable_at(
        &mut self,
        state: &WorkState,
        place: PlaceId,
        path: &[AffineSegment],
    ) -> Result<Option<UnavailableReason>, Error> {
        if self.root(place)?.is_none() {
            return Ok(None);
        }
        let region = state
            .regions
            .get(index(place.get())?)
            .copied()
            .unwrap_or(RegionHandle::NONE);
        if region.is_none() {
            return Ok(Some(UnavailableReason::Use));
        }
        let mut relation = Self::relation_fn(
            &mut self.index_relations,
            self.body,
            self.body_view,
            self.module,
            self.position.map(|(block, _)| block),
        );
        Ok(
            if self.regions.initializing_with(region, path, &mut relation) {
                Some(UnavailableReason::Uninitialized)
            } else if !self.regions.available_with(region, path, &mut relation) {
                Some(UnavailableReason::Use)
            } else {
                None
            },
        )
    }

    pub(super) fn read(
        &mut self,
        state: &WorkState,
        place: PlaceId,
        path: &[AffineSegment],
        site: Site,
    ) -> Result<(), Error> {
        let reason = self.unavailable_at(state, place, path)?;
        self.record_read_result(place, site, reason)
    }

    pub(super) fn record_read_result(
        &mut self,
        place: PlaceId,
        site: Site,
        reason: Option<UnavailableReason>,
    ) -> Result<(), Error> {
        if let Some(reason) = reason {
            let root = self
                .roots
                .get_mut(index(place.get())?)
                .and_then(Option::as_mut)
                .ok_or_else(|| Error::malformed("unavailable read names no tracked root"))?;
            if root.last_unavailable != Some(site) {
                self.plan.unavailable.push(Unavailable {
                    site,
                    place,
                    reason,
                });
                root.last_unavailable = Some(site);
            }
        }
        Ok(())
    }

    /// Reads a stored argument; consumes it only if its multiplicity is not unrestricted.
    pub(super) fn stored_argument(
        &mut self,
        state: &mut WorkState,
        argument: &StructuralArgument,
        site: Site,
    ) -> Result<(), Error> {
        let transfer = self.root(argument.place)?.is_some_and(|root| {
            root.multiplicity != terminal_psi::StructuralMultiplicity::Unrestricted
        });
        self.argument(state, argument, site, transfer)
    }

    pub(super) fn argument(
        &mut self,
        state: &mut WorkState,
        argument: &StructuralArgument,
        site: Site,
        consume: bool,
    ) -> Result<(), Error> {
        let Some(root) = self.root(argument.place)? else {
            return Ok(());
        };
        let owned = root.owned;
        let affine = root.affine;
        let lends_window = root.exclusive;
        let path = if consume && affine && argument.access == StructuralAccess::Owned {
            self.affine_path(argument.place, &argument.path)
        } else {
            self.observed(argument.place, &argument.path)
                .map(|(path, _)| path)
        }
        .map_err(|error| error.at(site))?;
        self.read(state, argument.place, &path, site)?;
        if consume && affine && argument.access == StructuralAccess::Owned {
            state
                .residents
                .handoff(argument.place, &argument.path, site)?;
            let block = self.position.map(|(block, _)| block);
            let region = state.regions[index(argument.place.get())?];
            let partitioned = if region.is_some() {
                let mut rel = Self::relation_fn(
                    &mut self.index_relations,
                    self.body,
                    self.body_view,
                    self.module,
                    block,
                );
                self.regions
                    .contains_partition_with(region, &path, &mut rel)
            } else {
                false
            };
            if partitioned {
                return Err(Error::Violation {
                    detail: "a decomposed nominal wrapper is unavailable whole",
                    site: None,
                });
            }
            if !self.nominal_ancestors_partitioned(state, argument.place, &path)? {
                return Err(Error::Violation {
                    detail: "projected owned transfer crosses an intact nominal wrapper",
                    site: None,
                });
            }
            // Owned moves out of `@mutable` borrows leave the subfield vacant until restored
            // before exit (`ownership.md`, "Borrowed-storage invariant windows"). Shared
            // borrows and whole referents cannot be moved out.
            if !owned && (!lends_window || path.is_empty()) {
                return Err(Error::Violation {
                    detail: "owned extraction from borrowed storage",
                    site: None,
                });
            }
            self.vacate(state, argument.place, &path)?;
        }
        Ok(())
    }

    /// Vacates `path` under `place`, ending the root home for whole owned transfers.
    pub(super) fn vacate(
        &mut self,
        state: &mut WorkState,
        place: PlaceId,
        path: &[AffineSegment],
    ) -> Result<(), Error> {
        let root = self
            .root(place)?
            .ok_or(Error::malformed("a moved region has no affine home"))?;
        let owned = root.owned;
        if owned && path.is_empty() {
            let raw = index(place.get())?;
            state.set_region(raw, RegionHandle::NONE);
            Ok(())
        } else {
            self.vacate_contents(state, place, path)
        }
    }

    pub(super) fn resolve_affine_indices<'p>(
        &mut self,
        path: &'p [AffineSegment],
    ) -> std::borrow::Cow<'p, [AffineSegment]> {
        let (Some(body), Some((block, _))) = (self.body, self.position) else {
            return std::borrow::Cow::Borrowed(path);
        };
        if !path
            .iter()
            .any(|segment| matches!(segment, AffineSegment::RuntimeIndex(_)))
        {
            return std::borrow::Cow::Borrowed(path);
        }
        let relations = self.index_relations.get_or_insert_with(|| {
            IndexRelations::with_module_body(body, self.body_view, self.module)
        });
        std::borrow::Cow::Owned(
            path.iter()
                .map(|segment| match segment {
                    AffineSegment::RuntimeIndex(selector) => relations
                        .fixed_value(block, *selector)
                        .map(|index| AffineSegment::Static(Segment::FixedIndex(index)))
                        .unwrap_or(*segment),
                    other => *other,
                })
                .collect(),
        )
    }

    pub(super) fn vacate_contents(
        &mut self,
        state: &mut WorkState,
        place: PlaceId,
        path: &[AffineSegment],
    ) -> Result<(), Error> {
        let resolved = self.resolve_affine_indices(path);
        let block = self.position.map(|(block, _)| block);
        let mut rel = Self::relation_fn(
            &mut self.index_relations,
            self.body,
            self.body_view,
            self.module,
            block,
        );
        let raw = index(place.get())?;
        let region = *state
            .regions
            .get(raw)
            .ok_or(Error::malformed("vacated contents are outside the machine"))?;
        if region.is_some() {
            if self
                .regions
                .contains_partition_with(region, &resolved, &mut rel)
            {
                return Err(Error::Violation {
                    detail: "a storage extraction cannot vacate an ended nominal wrapper",
                    site: None,
                });
            }
            let updated = self.regions.set_with(region, &resolved, false, &mut rel);
            state.set_region(raw, updated);
        }
        Ok(())
    }
}
