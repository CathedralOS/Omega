use super::super::*;

/// Inference may encounter the same value in several facts. Its binding is
/// fixed for this call point, including observations that have no formal name.
pub(crate) struct CallObservations<'s, 'a> {
    pub(in crate::storage::places) storage: &'s Storage<'a>,
    pub(in crate::storage::places) references: &'s mut DescriptorAnalysis<'a>,
    pub(in crate::storage::places) tables: &'s MachineTables,
    pub(in crate::storage::places) callee_formals:
        &'s [terminal_psi::StructuralParameterDeclaration],
    pub(in crate::storage::places) block: BlockId,
    pub(in crate::storage::places) up_to: usize,
    pub(in crate::storage::places) concerns: Construct,
    pub(in crate::storage::places) readable: Vec<(Lineage, usize)>,
    pub(in crate::storage::places) places: &'s [Lineage],
    pub(in crate::storage::places) extents: Option<Vec<(Lineage, usize, ValueId)>>,
    pub(in crate::storage::places) contents: BTreeMap<(Lineage, ScalarType), Option<ScalarTerm>>,
    // Keep unvisited and unbound distinct. Only named observations keep a term.
    pub(in crate::storage::places) projections: Option<IdTable<ValueId, Option<Option<usize>>>>,
    pub(in crate::storage::places) terms: Vec<ScalarTerm>,
}

impl<'a> CallObservations<'_, 'a> {
    pub(in crate::storage::places) fn readable_actual(
        &self,
        formal: &terminal_psi::StructuralParameterDeclaration,
    ) -> Result<&Lineage, crate::Unbound> {
        if !terminal_psi::structural_access_covers(
            formal.access,
            terminal_psi::StructuralAccess::SharedBorrow,
        ) {
            return Err(crate::Unbound::Unsupported(
                "a clause reads a write-only input",
            ));
        }
        usize::try_from(formal.position)
            .ok()
            .and_then(|position| self.places.get(position))
            .ok_or(crate::Unbound::Unsupported(
                "clause names storage that is no record formal of the callee",
            ))
    }

    pub(in crate::storage::places) fn observed_place(
        &mut self,
        origin: ValueOrigin,
    ) -> Option<Lineage> {
        match origin {
            ValueOrigin::StorageContent { place, .. } => {
                lineage(self.storage.machine, &self.tables.places, place).ok()
            }
            ValueOrigin::Operation(operation) => {
                let operation = self.storage.operation(operation, self.concerns).ok()?;
                let leaf = self.storage.read_leaf(operation).ok()??;
                let (block, after) = self
                    .storage
                    .graph
                    .locate(ProgramPoint::AfterOperation(operation.id))
                    .ok()?;
                self.storage
                    .backing(
                        self.references,
                        &leaf,
                        block,
                        after.checked_sub(1)?,
                        self.concerns,
                    )
                    .ok()
                    .map(|backing| backing.place)
            }
            _ => None,
        }
    }

    pub(in crate::storage::places) fn held_at<'p>(
        &'p mut self,
        place: &'p Lineage,
    ) -> Held<'p, 'a> {
        Held {
            point: None,
            storage: self.storage,
            references: self.references,
            tables: self.tables,
            place,
            block: self.block,
            up_to: self.up_to,
            concerns: self.concerns,
            recast_bounds: None,
        }
    }

    /// Each candidate value for a projected field sees the same contents at
    /// this call point. A different call, edge or storage version has its
    /// own observations.
    pub(in crate::storage::places) fn contents(
        &mut self,
        place: Lineage,
        ty: ScalarType,
    ) -> Option<ScalarTerm> {
        let key = (place, ty);
        if let Some(held) = self.contents.get(&key) {
            return held.clone();
        }
        let held = self.held_at(&key.0).observation(&key.0, ty).ok();
        self.contents.insert(key, held.clone());
        held
    }

    /// The input behind a shared borrow, where descriptor replay authenticates
    /// one fixed address in an immutable machine parameter.
    pub(in crate::storage::places) fn shared_input_origin(
        &mut self,
        actual: &Lineage,
        formal: &terminal_psi::StructuralParameterDeclaration,
    ) -> Option<Lineage> {
        if formal.access != StructuralAccess::SharedBorrow {
            return None;
        }
        let backing = self
            .storage
            .backing(
                self.references,
                actual,
                self.block,
                self.up_to,
                self.concerns,
            )
            .ok()?;
        let origin = backing.single_place()?;
        let input = terminal_psi::StructuralParameterDeclaration::find_by_place(
            &self.storage.lowered.structural_parameters,
            origin.root,
        )?;
        (input.access == StructuralAccess::SharedBorrow
            && origin
                .segments
                .iter()
                .all(|segment| matches!(segment, Segment::Field(_) | Segment::FixedIndex(_)))
            && self.storage.projection_type(origin, self.concerns)? == formal.structural_type)
            .then(|| origin.clone())
    }

    /// An unnamed inline cell of a shared machine input has established
    /// contents but no entry value identity. A runtime-index child names the
    /// dynamic read, so it cannot supply a fixed index's entry identity.
    pub(in crate::storage::places) fn named_shared_indices(
        &self,
        origin: &Lineage,
        array: &[CanonicalStructuralPathSegment],
    ) -> Option<impl Iterator<Item = u64> + '_> {
        let array = extended(origin.clone(), array).ok()?;
        let places = &self.tables.places;
        let children = match self
            .storage
            .interned(self.tables, &array, self.concerns)
            .ok()?
        {
            Some(owner) => places.get(owner)?.children.as_slice(),
            None => &[],
        };
        Some(
            children
                .iter()
                .filter_map(|child| match places.get(*child)?.origin {
                    PlaceOrigin::Projection {
                        segment: Segment::FixedIndex(index),
                        ..
                    } => Some(index),
                    _ => None,
                }),
        )
    }

    /// Fixed-array element indices actually named in this machine's place table
    /// or write log, keyed by the enclosing `FixedArray`'s `StructuralTypeId`.
    ///
    /// `Held::observation` can yield a `ScalarTerm::Value` for a fixed-array
    /// element only when a concrete `Segment::FixedIndex(i)` exists in
    /// `tables.places` (entry or post-call snapshots) or in `storage.log`
    /// (array literals or indexed stores), possibly carried across whole moves.
    /// Walking every `0..length` index on non-shared actuals visits untouched
    /// nested fixed arrays combinatorially and fills `self.contents` with
    /// millions of `None` entries.
    pub(in crate::storage::places) fn observed_fixed_indices(
        &self,
    ) -> Vec<(StructuralTypeId, u64)> {
        let peel = |mut ty: StructuralTypeId| {
            while let Some(StructuralTypeShape::Reference { referent, .. }) =
                terminal_psi::find_structural_type(self.storage.types, ty).map(|d| &d.shape)
            {
                ty = *referent;
            }
            ty
        };
        let mut found: Vec<(StructuralTypeId, u64)> = Vec::new();
        for (_, row) in self.tables.places.iter() {
            let PlaceOrigin::Projection {
                parent,
                segment: Segment::FixedIndex(index),
            } = row.origin
            else {
                continue;
            };
            if let Ok(parent_lineage) = lineage(self.storage.machine, &self.tables.places, parent)
                && let Some(array_type) =
                    self.storage.projection_type(&parent_lineage, self.concerns)
            {
                found.push((peel(array_type), index));
            }
        }
        let mut record_lineage = |place: &Lineage| {
            if !place
                .segments
                .iter()
                .any(|segment| matches!(segment, Segment::FixedIndex(_)))
            {
                return;
            }
            for (pos, segment) in place.segments.iter().enumerate() {
                if let Segment::FixedIndex(index) = *segment {
                    let prefix = Lineage {
                        root: place.root,
                        segments: place.segments[..pos].to_vec(),
                    };
                    if let Some(array_type) = self.storage.projection_type(&prefix, self.concerns) {
                        found.push((peel(array_type), index));
                    }
                }
            }
        };
        for row in &self.storage.log {
            if !matches!(
                row.stored,
                Stored::Value(_)
                    | Stored::ErasedScalar(_)
                    | Stored::Moved(_)
                    | Stored::Established
                    | Stored::IdentityTransfer(_)
            ) {
                continue;
            }
            for address_index in 0..row.backing.address_count() {
                record_lineage(row.backing.address(address_index));
            }
            if let Stored::Moved(source) | Stored::IdentityTransfer(source) = &row.stored {
                record_lineage(source);
            }
        }
        for block in &self.storage.lowered.blocks {
            for operation in &block.operations {
                if let Ok(Some(leaf)) = self.storage.read_leaf(operation) {
                    record_lineage(&leaf);
                }
            }
        }
        found.sort_unstable();
        found.dedup();
        found
    }

    /// Callee names of the scalar fields, descriptor lengths and fixed array elements of each
    /// readable structural input, with the caller value each holds at this
    /// arrival. An input that refers to one scalar, such as `@i64`, crosses
    /// as that single leaf.
    ///
    /// A value is named in the callee by the field it was read from. After
    /// `main.sp = main.k`, the value of `main.k` is also what `main.sp` holds,
    /// so a guard `main.sp < 8` before the call states its bound under the
    /// callee's `main.k` and the callee learns nothing of `main.sp`. Crossing
    /// each held field like a scalar formal lets the description state
    /// `main.sp == main.k` as well. An element of a fixed-length array
    /// crosses the same way, named by the read `items[0]` a call states for
    /// that cell, so a caller's guard `items[0] == 7` reaches a private
    /// helper that receives `@items`. This is inference only: every arrival
    /// still proves the resulting condition. Case payloads and elements of
    /// arrays whose length is not a literal are not walked, and at most a
    /// fixed number of leaves cross per arrival.
    pub(crate) fn field_crossings(&mut self) -> Vec<(ScalarTerm, ScalarTerm)> {
        self.field_crossings_with_seeds().0
    }

    /// Like [`Self::field_crossings`], plus the caller `ValueId`s currently
    /// held by observed fixed-array elements of non-shared readable inputs.
    /// Non-shared fixed-array elements have no `entry_read` crossing name, so
    /// they do not appear in the crossing list, yet `bind_recorded` still
    /// projects facts about them to entry `Field` terms. Seeding their
    /// `ValueId`s ensures `known_at_indexed` retains those caller facts.
    pub(crate) fn field_crossings_with_seeds(
        &mut self,
    ) -> (Vec<(ScalarTerm, ScalarTerm)>, Vec<ValueId>) {
        enum Read {
            Scalar(ScalarType),
            Extent,
        }
        const MAXIMUM_FIELD_CROSSINGS: usize = 256;
        let mut crossings = Vec::new();
        let mut extra_seeds = Vec::new();
        let mut observed_indices: Option<Vec<(StructuralTypeId, u64)>> = None;
        let types = self.storage.types;
        let formals = self.callee_formals;
        let leaf_type =
            |structural_type| match terminal_psi::find_structural_type(types, structural_type)
                .map(|declaration| &declaration.shape)
            {
                Some(StructuralTypeShape::PrimitiveScalar(
                    scalar_type @ (ScalarType::Integer(_) | ScalarType::Boolean),
                )) => Some(*scalar_type),
                _ => None,
            };
        for declaration in formals {
            let Ok(actual) = self.readable_actual(declaration).cloned() else {
                continue;
            };
            if declaration.access != StructuralAccess::Owned
                && crossings.len() + extra_seeds.len() < MAXIMUM_FIELD_CROSSINGS
                && terminal_psi::find_structural_type(types, declaration.structural_type)
                    .is_some_and(|declared| {
                        !declared.shape.is_borrowed_byte_view()
                            && !matches!(declared.shape, StructuralTypeShape::ElementView { .. })
                    })
            {
                let u64_scalar = ScalarType::Integer(
                    semantic_vocabulary::IntegerType::new(
                        semantic_vocabulary::IntegerSign::Unsigned,
                        64,
                    )
                    .expect("u64 is valid"),
                );
                if let Ok(observed @ ScalarTerm::Integer { .. }) = self.storage.alignment_at_call(
                    self.tables,
                    &actual,
                    declaration,
                    &[],
                    u64_scalar,
                ) {
                    crossings.push((
                        ScalarTerm::StructuralRead {
                            root: declaration.place,
                            path: vec![semantic_vocabulary::ScalarReadProjection::Alignment],
                            scalar_type: u64_scalar,
                        },
                        observed,
                    ));
                }
            }
            let shared = self.shared_input_origin(&actual, declaration);
            let mut pending = vec![(declaration.structural_type, Vec::new(), false)];
            while let Some((structural_type, path, seed_only)) = pending.pop() {
                // Each scalar leaf directly below this storage, with its path.
                let mut leaves = Vec::new();
                match terminal_psi::find_structural_type(types, structural_type)
                    .map(|declaration| &declaration.shape)
                {
                    Some(
                        StructuralTypeShape::Record { fields, .. }
                        | StructuralTypeShape::Mixed { fields, .. }
                        | StructuralTypeShape::TargetSum { fields, .. },
                    ) => {
                        for field in fields {
                            let mut field_path: Vec<CanonicalStructuralPathSegment> = path.clone();
                            field_path.push(CanonicalStructuralPathSegment::Field(field.id));
                            match field.field_type {
                                StructuralFieldType::Scalar(
                                    scalar_type @ (ScalarType::Integer(_) | ScalarType::Boolean),
                                ) => leaves.push((field_path, Read::Scalar(scalar_type))),
                                ref field if is_stored_view(field) => {
                                    leaves.push((field_path, Read::Extent))
                                }
                                StructuralFieldType::Structural(nested) => {
                                    pending.push((nested, field_path, seed_only));
                                }
                                _ => {}
                            }
                        }
                    }
                    // An element's crossing name is the read a call or entry
                    // clause states for that cell, which exists only for a
                    // shared input (`Storage::entry_read`). For non-shared
                    // readable inputs, walk only observed indices to seed
                    // `known_at_indexed` without adding unmatchable crossing
                    // names.
                    Some(StructuralTypeShape::FixedArray { element, length }) => {
                        let Some(length) = length.literal() else {
                            continue;
                        };
                        let array_seed_only =
                            seed_only || declaration.access != StructuralAccess::SharedBorrow;
                        let scalar = leaf_type(*element);
                        let remaining = MAXIMUM_FIELD_CROSSINGS
                            .saturating_sub(crossings.len() + extra_seeds.len());
                        let end = if scalar.is_some() {
                            length.min(remaining as u64)
                        } else {
                            length
                        };
                        let positions: Vec<u64> = match (!array_seed_only)
                            .then_some(shared.as_ref())
                            .flatten()
                            .and_then(|origin| self.named_shared_indices(origin, &path))
                        {
                            Some(named) => named.take_while(|index| *index < end).collect(),
                            None => {
                                let observed = observed_indices
                                    .get_or_insert_with(|| self.observed_fixed_indices());
                                let mut actual_array_type = self
                                    .storage
                                    .actual_projection(
                                        &actual,
                                        declaration.structural_type,
                                        &path,
                                        self.concerns,
                                    )
                                    .ok()
                                    .and_then(|place| {
                                        self.storage.projection_type(&place, self.concerns)
                                    })
                                    .unwrap_or(structural_type);
                                while let Some(StructuralTypeShape::Reference {
                                    referent, ..
                                }) =
                                    terminal_psi::find_structural_type(types, actual_array_type)
                                        .map(|d| &d.shape)
                                {
                                    actual_array_type = *referent;
                                }
                                let start =
                                    observed.partition_point(|(ty, _)| *ty < actual_array_type);
                                observed[start..]
                                    .iter()
                                    .take_while(|(ty, index)| {
                                        *ty == actual_array_type && *index < length
                                    })
                                    .map(|(_, index)| *index)
                                    .collect()
                            }
                        };
                        for position in positions {
                            let mut element_path = path.clone();
                            element_path.push(CanonicalStructuralPathSegment::FixedIndex(position));
                            match scalar {
                                Some(scalar_type) => {
                                    leaves.push((element_path, Read::Scalar(scalar_type)))
                                }
                                None => pending.push((*element, element_path, array_seed_only)),
                            }
                        }
                        if array_seed_only {
                            for (leaf_path, read) in leaves {
                                if extra_seeds.len() + crossings.len() >= MAXIMUM_FIELD_CROSSINGS {
                                    return (crossings, extra_seeds);
                                }
                                let Read::Scalar(ty) = read else {
                                    continue;
                                };
                                let Ok(leaf) = self.storage.actual_projection(
                                    &actual,
                                    declaration.structural_type,
                                    &leaf_path,
                                    self.concerns,
                                ) else {
                                    continue;
                                };
                                if let Some(ScalarTerm::Value { id, .. }) = self.contents(leaf, ty)
                                {
                                    extra_seeds.push(id);
                                }
                            }
                            continue;
                        }
                    }
                    Some(shape)
                        if shape.is_borrowed_byte_view()
                            || matches!(shape, StructuralTypeShape::ElementView { .. }) =>
                    {
                        leaves.push((path, Read::Extent))
                    }
                    // A reference to one scalar, such as `@i64`, holds a
                    // single leaf at the storage itself. It crosses under the
                    // name a clause `$place == 17` states for it.
                    Some(StructuralTypeShape::PrimitiveScalar(
                        scalar_type @ (ScalarType::Integer(_) | ScalarType::Boolean),
                    )) => leaves.push((path, Read::Scalar(*scalar_type))),
                    _ => continue,
                }
                for (leaf_path, read) in leaves {
                    if crossings.len() + extra_seeds.len() >= MAXIMUM_FIELD_CROSSINGS {
                        return (crossings, extra_seeds);
                    }
                    let Ok(leaf) = self.storage.actual_projection(
                        &actual,
                        declaration.structural_type,
                        &leaf_path,
                        self.concerns,
                    ) else {
                        continue;
                    };
                    if seed_only {
                        if let Read::Scalar(ty) = read
                            && let Some(ScalarTerm::Value { id, .. }) = self.contents(leaf, ty)
                        {
                            extra_seeds.push(id);
                        }
                        continue;
                    }
                    let (name, held) = match read {
                        Read::Scalar(ty) => (
                            crossing_name(declaration.place, leaf_path, ty),
                            self.contents(leaf, ty)
                                .filter(|value| matches!(value, ScalarTerm::Value { .. })),
                        ),
                        Read::Extent => {
                            // The descriptor can supply its length without an explicit .length read.
                            // Every call must prove the inferred clause with the same observation.
                            let scalar_type = semantic_vocabulary::IntegerType::new(
                                semantic_vocabulary::IntegerSign::Unsigned,
                                64,
                            )
                            .expect("u64 is valid");
                            let held = self.held_at(&leaf).extent_of(&leaf, scalar_type).ok();
                            (
                                Some(ScalarTerm::ViewExtent {
                                    root: declaration.place,
                                    path: leaf_path,
                                    scalar_type,
                                }),
                                held,
                            )
                        }
                    };
                    if let (Some(name), Some(held)) = (name, held) {
                        crossings.push((name, held));
                    }
                }
            }
        }
        (crossings, extra_seeds)
    }

    pub(crate) fn formal_observation(
        &mut self,
        value: ValueId,
        scalar_type: ScalarType,
        same: impl FnMut(ScalarTerm, ScalarTerm) -> bool,
    ) -> Option<ScalarTerm> {
        if self.readable.is_empty() || matches!(scalar_type, ScalarType::Callable(_)) {
            return None;
        }
        let row = self.tables.values.get(value)?;
        if row.scalar_type != scalar_type {
            return None;
        }
        if self.projections.is_none() {
            self.projections = Some(self.tables.values.map(|_, _| None));
        }
        if let Some(projection) = *self.projections.as_ref()?.get(value)? {
            return projection.map(|index| self.terms[index].clone());
        }
        let origin = row.origin;
        let term = self.bind_observation(value, scalar_type, origin, same);
        let projection = term.as_ref().map(|term| {
            let index = self.terms.len();
            self.terms.push(term.clone());
            index
        });
        *self.projections.as_mut()?.get_mut(value)? = Some(projection);
        term
    }

    pub(in crate::storage::places) fn bind_observation(
        &mut self,
        value: ValueId,
        scalar_type: ScalarType,
        origin: ValueOrigin,
        mut same: impl FnMut(ScalarTerm, ScalarTerm) -> bool,
    ) -> Option<ScalarTerm> {
        let observed = self.observed_place(origin);
        if let Some(recorded) = &observed
            && let Some(term) = self.bind_recorded(value, scalar_type, recorded, &mut same)
        {
            return Some(term);
        }
        // Where the value was read or stored need not be what this point
        // passes on. `vr_chk_a` stores `main.plug[main.x]` into `main.t` and
        // guards it, but the guard's `&&` hands `main` to a later block
        // through a block formal of its own: the fact names the earlier
        // read, and the edge passes the later formal. Try each place that
        // held the value, beneath each whole input this point passes.
        // `bind_recorded` admits one only where that field holds the value
        // here; a description is inference, and every arrival proves it.
        let storage = self.storage;
        let writes = storage.log.iter().filter_map(|row| {
            matches!(row.stored, Stored::Value(held) if held == value).then_some(&row.backing.place)
        });
        for (position, place) in observed.iter().chain(writes).enumerate() {
            if position > 0
                && let Some(term) = self.bind_recorded(value, scalar_type, place, &mut same)
            {
                return Some(term);
            }
            let mut rebased = None;
            for index in 0..self.readable.len() {
                let (actual, _) = &self.readable[index];
                if !actual.segments.is_empty() || actual.root == place.root {
                    continue;
                }
                let candidate = rebased.get_or_insert_with(|| place.clone());
                candidate.root = actual.root;
                if let Some(term) = self.bind_recorded(value, scalar_type, candidate, &mut same) {
                    return Some(term);
                }
            }
        }
        None
    }

    /// `value` as the callee's name for `recorded`, when `recorded` lies in
    /// an input the callee can read and holds `value` at this point.
    pub(in crate::storage::places) fn bind_recorded(
        &mut self,
        value: ValueId,
        scalar_type: ScalarType,
        recorded: &Lineage,
        same: &mut impl FnMut(ScalarTerm, ScalarTerm) -> bool,
    ) -> Option<ScalarTerm> {
        let (formal, path, held) =
            if let Some((formal, path)) = formal_observation_path(&self.readable, recorded) {
                let declaration = &self.callee_formals[formal];
                let extent = matches!(recorded.segments.last(), Some(Segment::Extent));
                let actual_prefix = self.readable_actual(declaration).ok()?;
                let path = if path.is_empty() {
                    path
                } else {
                    let prefix_length = recorded.segments.len() - path.len() - usize::from(extent);
                    let origin = Lineage {
                        root: recorded.root,
                        segments: recorded.segments[..prefix_length].to_vec(),
                    };
                    terminal_semantics::call_projection::translate(
                        self.storage.types,
                        self.storage.projection_type(&origin, self.concerns)?,
                        declaration.structural_type,
                        &path,
                    )?
                };
                let mut actual = self
                    .storage
                    .actual_projection(
                        actual_prefix,
                        declaration.structural_type,
                        &path,
                        self.concerns,
                    )
                    .ok()?;
                if extent {
                    actual.segments.push(Segment::Extent);
                }
                let held = self.contents(actual, scalar_type)?;
                (formal, path, held)
            } else if let (Some(Segment::Extent), ScalarType::Integer(integer)) =
                (recorded.segments.last(), scalar_type)
            {
                // Reborrowed descriptors must carry the reaching extent value.
                if self.extents.is_none() {
                    let mut extents = Vec::new();
                    let formals = self.callee_formals;
                    for (formal, declaration) in formals.iter().enumerate() {
                        let Some(actual) = self.readable_actual(declaration).ok().cloned() else {
                            continue;
                        };
                        let Some(ScalarTerm::Value { id, .. }) =
                            self.held_at(&actual).extent_of(&actual, integer).ok()
                        else {
                            continue;
                        };
                        let Some(origin) = self.tables.values.get(id).map(|row| row.origin) else {
                            continue;
                        };
                        let Some(source) = self.observed_place(origin) else {
                            continue;
                        };
                        if matches!(source.segments.last(), Some(Segment::Extent)) {
                            extents.push((source, formal, id));
                        }
                    }
                    extents.sort_unstable();
                    self.extents = Some(extents);
                }
                let extents = self.extents.as_ref()?;
                let position = extents.partition_point(|(place, _, _)| place < recorded);
                let (place, formal, held) = extents.get(position)?;
                if place != recorded {
                    return None;
                }
                (*formal, Vec::new(), ScalarTerm::value(*held, scalar_type))
            } else {
                return None;
            };
        if !same(held, ScalarTerm::value(value, scalar_type)) {
            return None;
        }
        let root = self.callee_formals[formal].place;
        let version = semantic_vocabulary::ContentPlaceVersion::Entry;
        Some(match (recorded.segments.last(), scalar_type) {
            (_, ScalarType::Callable(_)) => return None,
            (Some(Segment::Extent), ScalarType::Integer(scalar_type)) => ScalarTerm::ViewExtent {
                root,
                path,
                scalar_type,
            },
            (Some(Segment::Extent), _) => return None,
            (_, ScalarType::Boolean) => ScalarTerm::BooleanField {
                version,
                root,
                path,
            },
            (_, ScalarType::Integer(scalar_type)) => ScalarTerm::IntegerField {
                version,
                root,
                path,
                scalar_type,
            },
            (_, ScalarType::IeeeFloat(format)) => ScalarTerm::IeeeFloatField {
                version,
                root,
                path,
                format,
            },
        })
    }
}

pub(in crate::storage::places) fn canonical_segment(
    segment: &Segment,
) -> Option<CanonicalStructuralPathSegment> {
    match segment {
        Segment::Field(field) => Some(CanonicalStructuralPathSegment::Field(*field)),
        Segment::Case(case) => Some(CanonicalStructuralPathSegment::Case(*case)),
        Segment::FixedIndex(index) => Some(CanonicalStructuralPathSegment::FixedIndex(*index)),
        Segment::Referent => Some(CanonicalStructuralPathSegment::Referent),
        _ => None,
    }
}

/// Only exact prefixes of this observation can name it. If several actuals
/// match, keep the first formal in declaration order, even across prefixes.
pub(in crate::storage::places) fn formal_observation_path(
    readable: &[(impl std::borrow::Borrow<Lineage>, usize)],
    recorded: &Lineage,
) -> Option<(usize, Vec<CanonicalStructuralPathSegment>)> {
    // A length is observed on the descriptor. Its formal term names that
    // descriptor, so the final extent marker is not a path projection.
    let subject = match recorded.segments.split_last() {
        Some((Segment::Extent, descriptor)) => descriptor,
        _ => &recorded.segments,
    };
    let segment = canonical_segment;
    // Any segment unavailable in a contract must lie inside the actual.
    let shortest = subject
        .iter()
        .rposition(|step| segment(step).is_none())
        .map_or(0, |position| position + 1);
    let (formal, prefix) = (shortest..=subject.len())
        .filter_map(|length| {
            let prefix = (recorded.root, &subject[..length]);
            let first = readable.partition_point(|(actual, _)| {
                let actual = actual.borrow();
                (actual.root, actual.segments.as_slice()) < prefix
            });
            let (actual, formal) = readable.get(first)?;
            let actual = actual.borrow();
            ((actual.root, actual.segments.as_slice()) == prefix).then_some((*formal, length))
        })
        .min()?;
    let path = subject[prefix..]
        .iter()
        .map(segment)
        .collect::<Option<Vec<_>>>()?;
    Some((formal, path))
}

/// The callee's name for one scalar leaf of a structural input. A path of
/// record fields names the field at entry; a path through an array element
/// names the read of that cell, with each position as a `u64` index, which
/// is the form `AtCall::structural_read` and `Storage::entry_read`
/// give the same cell at a call.
pub(in crate::storage::places) fn crossing_name(
    root: PlaceId,
    path: Vec<CanonicalStructuralPathSegment>,
    scalar_type: ScalarType,
) -> Option<ScalarTerm> {
    use semantic_vocabulary::ScalarReadProjection as Projection;
    let version = semantic_vocabulary::ContentPlaceVersion::Entry;
    if path
        .iter()
        .any(|segment| matches!(segment, CanonicalStructuralPathSegment::FixedIndex(_)))
    {
        let index =
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                .ok()?;
        let read = path
            .into_iter()
            .map(|segment| match segment {
                CanonicalStructuralPathSegment::FixedIndex(position) => ScalarTerm::integer(
                    index,
                    semantic_vocabulary::IntegerValue::Unsigned(u128::from(position)),
                )
                .ok()
                .map(|position| Projection::Index(Box::new(position))),
                segment => Some(Projection::from(segment)),
            })
            .collect::<Option<Vec<_>>>()?;
        return ScalarTerm::structural_read(root, read, scalar_type).ok();
    }
    Some(match scalar_type {
        ScalarType::Integer(scalar_type) => ScalarTerm::IntegerField {
            version,
            root,
            path,
            scalar_type,
        },
        _ => ScalarTerm::BooleanField {
            version,
            root,
            path,
        },
    })
}
