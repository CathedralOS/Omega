use super::*;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Observation {
    Exact,
    ThroughDescriptor,
    RepresentationView,
    EnclosingArray,
}

impl<'a> Analysis<'a> {
    pub(super) fn root(&self, root: PlaceId) -> Result<Option<&Root>, Error> {
        self.roots
            .get(index(root.get())?)
            .map(Option::as_ref)
            .ok_or(Error::malformed("place is outside the machine"))
    }

    /// A reference carrier stays live while its exact captured lender holds
    /// the window. Resolve at the use, so reassignment cannot retarget a hole.
    pub(super) fn backings(
        &mut self,
        state: &State,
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
        let declared = body.structural_place_type(root).ok_or(Error::unsupported(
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
        let location = crate::descriptor_lifetimes::descriptor_location(
            self.types,
            root,
            declared,
            lookup_path,
            None,
        )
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
            let declaration =
                body.structural_place_type(captured.root)
                    .ok_or(Error::unsupported(
                        "a borrowed window has no typed lender storage",
                    ))?;
            let mut path = crate::descriptor_lifetimes::descriptor_path(
                self.types,
                declaration,
                &captured.path,
            )
            .ok_or(Error::unsupported(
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
                    // Only a handback may inspect the closed initializer's actual
                    // lenders. This cannot authorize a move or receiving store.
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
                let Some((block, at, source)) = body.blocks.iter().find_map(|block| {
                    block
                        .operations
                        .iter()
                        .enumerate()
                        .find_map(|(at, op)| match &op.kind {
                            terminal_psi::OperationKind::EstablishAccessReference {
                                source,
                                resident: None,
                            } if origin_machine == machine && op.id == operation => {
                                Some((block.id, at, source))
                            }
                            _ => None,
                        })
                }) else {
                    // A resident extent names remote storage, never the fields of
                    // the extent descriptor. It cannot supply a local vacancy.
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
        family
            .into_iter()
            .filter_map(|origin| {
                // An opaque native address names live external storage. It has
                // no local affine vacancy to update. Known address_of origins
                // still resolve to their actual storage through the normal path.
                if matches!(
                    origin,
                    crate::descriptor_results::DescriptorCallOrigin::NativeAddress { .. }
                        | crate::descriptor_results::DescriptorCallOrigin::AccessFormation { .. }
                ) {
                    return None;
                }
                let crate::descriptor_results::DescriptorCallOrigin::Argument {
                    source,
                    projection,
                } = origin
                else {
                    return Some(Err(unresolved()));
                };
                // A reference into a view's window, such as
                // `@mutable row[a..b] as @mutable [T; N]`, or a `WithinRegion`
                // callable result, names no static path of the lender. Only a
                // move leaves a vacancy, and a move needs one exact backing, so
                // it has none here.
                if projection.window.is_some() || projection.is_within_region_enclosing_storage() {
                    return None;
                }
                Some(
                    projection
                        .captured_storage_path()
                        .ok_or_else(unresolved)
                        .map(|mut path| {
                            path.extend_from_slice(trailing_path);
                            (source, path)
                        }),
                )
            })
            .collect::<Result<Vec<_>, _>>()
            .map(WindowBacking::Alternatives)
    }

    /// A move or a receiving store changes one tracked vacancy. A family
    /// can prove that every target was restored, but cannot identify which
    /// target to remove from or add to the affine state.
    pub(super) fn backing(
        &mut self,
        state: &State,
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
        block: Option<BlockId>,
    ) -> impl FnMut(IndexSelector, IndexSelector) -> IndexRelation + 'b {
        move |left, right| {
            if left == right {
                return IndexRelation::Equal;
            }
            if let (IndexSelector::Fixed(a), IndexSelector::Fixed(b)) = (left, right) {
                return if a == b {
                    IndexRelation::Equal
                } else {
                    IndexRelation::NotEqual
                };
            }
            let (Some(body), Some(block)) = (body, block) else {
                return IndexRelation::Unknown;
            };
            let relations = index_relations.get_or_insert_with(|| IndexRelations::new(body));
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
        crate::canonical_inline_region(self.types.iter(), declaration.structural_type, path).ok_or(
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
        canonical_affine_inline_region(self.types, declaration.structural_type, path).ok_or(
            Error::unsupported("affine projection outside the static structural vocabulary"),
        )
    }

    /// Projected consumption can enter a nominal wrapper only after an
    /// authorized decomposition has ended its disposition. Follow the type
    /// and exact region together so nested wrappers use the same rule.
    pub(super) fn nominal_ancestors_partitioned(
        &mut self,
        state: &State,
        place: PlaceId,
        path: &[AffineSegment],
    ) -> Result<bool, Error> {
        let root = self
            .root(place)?
            .ok_or(Error::malformed("nominal projection has no affine root"))?;
        let region = state
            .regions
            .get(index(place.get())?)
            .ok_or(Error::malformed("nominal projection has no storage row"))?
            .as_ref();
        self.check_nominal_ancestors(root.structural_type, region, path)
    }

    pub(super) fn check_nominal_ancestors(
        &mut self,
        root_type: StructuralTypeId,
        mut region: Option<&Region>,
        mut path: &[AffineSegment],
    ) -> Result<bool, Error> {
        let mut declaration = lookup_structural_type(self.types, root_type)
            .ok_or(Error::malformed("nominal projection has no root type"))?;
        let block = self.position.map(|(block, _)| block);
        let mut rel = Self::relation_fn(&mut self.index_relations, self.body, block);
        while !path.is_empty() {
            if declaration.nominal_cleanup.is_some()
                && !region.is_some_and(|region| region.mode == Mode::Components)
            {
                return Ok(false);
            }
            // A case names a payload roster, not a value type of its own.
            // Its field completes one typed step while both region segments
            // retain their exact identity.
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
            // Callers have already authenticated the complete canonical path.
            // Only strict ancestors need a declaration here; a terminal scalar
            // field need not have a separately materialized structural type.
            if remaining.is_empty() {
                return Ok(true);
            }
            declaration = affine_path_tip(self.types, declaration.id, step)
                .ok_or(Error::malformed("nominal projection has an untyped child"))?;
            for segment in step {
                region = region.and_then(|region| {
                    if let Some(query) = segment.index_selector() {
                        region.children.iter().find_map(|(child, sub)| {
                            child
                                .index_selector()
                                .is_some_and(|existing| {
                                    rel(query, existing) == IndexRelation::Equal
                                })
                                .then_some(sub)
                        })
                    } else {
                        region
                            .children
                            .binary_search_by_key(segment, |(child, _)| *child)
                            .ok()
                            .map(|index| &region.children[index].1)
                    }
                });
            }
            path = remaining;
        }
        Ok(true)
    }

    /// The region an observation of `path` under `root` depends on, and
    /// whether that region is exactly the projected place.
    ///
    /// An inline projection (including runtime-indexed steps through inline
    /// fixed arrays) has its own region. A reference or view's backing is
    /// separate storage: an observation depends on the live descriptor, while
    /// loan checking judges access to the backing. A runtime-indexed path that
    /// exits inline storage falls back to the enclosing fixed array's region,
    /// which requires the whole array to be intact and grants no move or vacant
    /// initialization.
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
        // Reading any borrowed payload needs a live descriptor. Only its
        // carrier has an inline region here; the payload address, access and
        // index bounds are checked at the use. This cannot license a move.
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
                self.types.iter(),
                declaration.structural_type,
                &path[..position],
            )?;
            carrier.shape.is_borrowed_descriptor().then_some(prefix)
        });
        if let Some(descriptor) = descriptor {
            crate::runtime_read_projection_tip(
                self.types.iter(),
                declaration.structural_type,
                path,
            )
            .ok_or(outside)?;
            return Ok((static_path(&descriptor), Observation::ThroughDescriptor));
        }
        // A representation view reinterprets an established inline region under
        // another total layout. The prefix before the view must stay available,
        // and the reinterpreted suffix cannot license an owned move or vacancy.
        if let Some(position) = path
            .iter()
            .position(|segment| matches!(segment, StructuralPathSegment::RepresentationView { .. }))
        {
            crate::runtime_read_projection_tip(
                self.types.iter(),
                declaration.structural_type,
                path,
            )
            .ok_or(outside)?;
            let (prefix, _) = self.observed(root, &path[..position])?;
            return Ok((prefix, Observation::RepresentationView));
        }
        let array =
            runtime_array_region(self.types, declaration.structural_type, path).ok_or(outside)?;
        Ok((static_path(&array), Observation::EnclosingArray))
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
        let selected = field_path(self.types, root.structural_type, path, field)?;
        self.observed_region(place, &selected)
    }

    pub(super) fn unavailable_at(
        &mut self,
        state: &State,
        place: PlaceId,
        path: &[AffineSegment],
    ) -> Result<Option<UnavailableReason>, Error> {
        if self.root(place)?.is_none() {
            return Ok(None);
        }
        let Some(region) = state
            .regions
            .get(index(place.get())?)
            .and_then(Option::as_ref)
        else {
            return Ok(Some(UnavailableReason::Use));
        };
        let mut relation = Self::relation_fn(
            &mut self.index_relations,
            self.body,
            self.position.map(|(block, _)| block),
        );
        Ok(if region.initializing_with(path, &mut relation) {
            Some(UnavailableReason::Uninitialized)
        } else if !region.available_with(path, &mut relation) {
            Some(UnavailableReason::Use)
        } else {
            None
        })
    }

    pub(super) fn read(
        &mut self,
        state: &State,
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
            let last = &mut self.unavailable_roots[index(place.get())?];
            if *last != Some(site) {
                self.unavailable.push(Unavailable {
                    site,
                    place,
                    reason,
                });
                *last = Some(site);
            }
        }
        Ok(())
    }

    /// An unrestricted child remains available after construction or field
    /// replacement. Track its home until cleanup retires its own references.
    pub(super) fn stored_argument(
        &mut self,
        state: &mut State,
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
        state: &mut State,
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
            let partitioned = {
                let mut rel = Self::relation_fn(&mut self.index_relations, self.body, block);
                state.regions[index(argument.place.get())?]
                    .as_ref()
                    .is_some_and(|region| region.contains_partition_with(&path, &mut rel))
            };
            if partitioned {
                return Err(Error::unsupported(
                    "a decomposed nominal wrapper is unavailable whole",
                ));
            }
            if !self.nominal_ancestors_partitioned(state, argument.place, &path)? {
                return Err(Error::unsupported(
                    "projected owned transfer crosses an intact nominal wrapper",
                ));
            }
            // ownership.md, "Borrowed-storage invariant windows": "An owned
            // move out of a place reached through `@mutable` may temporarily
            // leave that place unestablished ... The move transfers the
            // removed value's exact custody to its destination and records a
            // restoration obligation on the original place and loan." The
            // region below becomes vacant exactly as an owned root's does, so
            // "the absent subtree cannot be read, borrowed as a value, moved
            // again" and its ancestors are unavailable whole; a store into
            // the exact vacant place makes it available again; and `walk`
            // owes the obligation on every edge that leaves the machine. A
            // shared loan lends no such window, and the whole referent is
            // never the machine's to take.
            if !owned && (!lends_window || path.is_empty()) {
                return Err(Error::unsupported("owned extraction from borrowed storage"));
            }
            self.vacate(state, argument.place, &path)?;
        }
        Ok(())
    }

    /// Ordinary owned transfer ends its source home. A storage extraction
    /// through a live reference instead uses `vacate_contents` and keeps it.
    pub(super) fn vacate(
        &mut self,
        state: &mut State,
        place: PlaceId,
        path: &[AffineSegment],
    ) -> Result<(), Error> {
        let root = self
            .root(place)?
            .ok_or(Error::malformed("a moved region has no affine home"))?;
        let owned = root.owned;
        if owned && path.is_empty() {
            state.regions[index(place.get())?] = None;
            Ok(())
        } else {
            self.vacate_contents(state, place, path)
        }
    }

    pub(super) fn vacate_contents(
        &mut self,
        state: &mut State,
        place: PlaceId,
        path: &[AffineSegment],
    ) -> Result<(), Error> {
        let block = self.position.map(|(block, _)| block);
        let mut rel = Self::relation_fn(&mut self.index_relations, self.body, block);
        let region = state
            .regions
            .get_mut(index(place.get())?)
            .ok_or(Error::malformed("vacated contents are outside the machine"))?;
        if let Some(region) = region {
            if region.contains_partition_with(path, &mut rel) {
                return Err(Error::unsupported(
                    "a storage extraction cannot vacate an ended nominal wrapper",
                ));
            }
            region.set_with(path, false, &mut rel);
        }
        Ok(())
    }
}
