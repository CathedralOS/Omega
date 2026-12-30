// Interns exact places and projections, translates lowering steps into Terminal
// Psi storage paths, and lowers domain requalification and value-index checks.

use super::*;

impl<'a> Lowering<'a> {
    pub(in crate::lower) fn observe_membership(
        &mut self,
        subject: &Expression,
        domain: crate::body::DomainInstance,
        source: SourceOrigin,
    ) -> Evaluation<()> {
        use terminal_check_tables::obligations::MembershipSubject;
        let (question, at) = match subject.result {
            Some(ValueType::Scalar(..)) => {
                let value = continuing!(self.scalar(subject));
                let domain = self
                    .qualifications
                    .scalar_domain_id(domain)
                    .ok_or_else(|| self.internal("membership test lost its exact scalar domain"))?;
                (MembershipSubject::Scalar { value, domain }, self.here()?)
            }
            Some(ValueType::Record(_, qualification, _)) => {
                let value = continuing!(self.located(subject));
                let domain = self
                    .qualifications
                    .structural_domain_id(domain, value.record)
                    .ok_or_else(|| {
                        self.internal("membership test lost its exact structural domain")
                    })?;
                // Observe the completed place before this edge can retire its
                // owner. The ordinary shared capture keeps it live until the
                // test, including when an empty predicate needs no fields.
                let continuation = self.block(source);
                let site = ExecutionSite::Block(self.current()?);
                self.measure_indexed_views(value.root, &value.path, source)?;
                let path = self.storage_path(&value.path, site, source)?;
                let at = self.here()?;
                let held = self.memberships(value.record, qualification)?;
                self.forward_borrow(
                    continuation,
                    StructuralArgument {
                        place: value.root,
                        path: path.into(),
                        access: StructuralAccess::SharedBorrow,
                    },
                    value.record,
                    held,
                    source,
                )?;
                (
                    MembershipSubject::Structural {
                        place: value.place,
                        domain,
                    },
                    at,
                )
            }
            _ => return Err(self.internal("membership test needs a runtime value")),
        };
        self.obligation(
            ObligationKind::ExecutableMembership { subject: question },
            at,
            source,
        );
        Ok(Reached::Value(()))
    }

    /// A case-headed `let` pattern (`let Shape::Circle { ... } = subject;`)
    /// requires live facts proving `subject` holds `case`, introducing no
    /// runtime branch or trap. When `decompose` is set, it also ends the
    /// owned noncopy/nominal wrapper at `subject`.
    pub(in crate::lower) fn prove_case(
        &mut self,
        subject: &Expression,
        case: usize,
        decompose: bool,
    ) -> Evaluation<()> {
        let at = continuing!(self.located(subject));
        self.initial_case(at.place, at.record)?;
        self.name_contents(at.place, ValueType::record(at.record))?;
        let case_id = self.case_of(at.record, case)?.id;
        let here = self.here()?;
        self.obligation(
            ObligationKind::IrrefutableCase {
                place: at.place,
                case: case_id,
            },
            here,
            subject.source,
        );
        if decompose {
            return self.decompose(subject);
        }
        Ok(Reached::Value(()))
    }

    /// A complete pattern ends the wrapper at its captured place. It neither
    /// acquires another home nor copies or moves any component's contents.
    pub(in crate::lower) fn decompose(&mut self, subject: &Expression) -> Evaluation<()> {
        let (root, steps, _, _) = continuing!(self.capture_place(subject));
        let operation = self.operation_identity(subject.source);
        let path =
            self.storage_path(&steps, ExecutionSite::Operation(operation), subject.source)?;
        self.emit(
            operation,
            None,
            OperationKind::DecomposeStructuralValue {
                subject: StructuralArgument {
                    place: root,
                    path: path.into(),
                    access: StructuralAccess::Owned,
                },
            },
        )?;
        self.owner_changes.push(OwnerChange::Consumed(root));
        Ok(Reached::Value(()))
    }

    pub(in crate::lower) fn record_type(
        &self,
        record: StructuralTypeId,
    ) -> Checked<&'a RecordType> {
        terminal_check_tables::row(self.records.types, record, self.id, Construct::Machine)
    }

    /// Whether a field of this type is a byte field of its record, holding
    /// a shared view's descriptor (`declare`).
    pub(in crate::lower) fn is_stored_view(&self, record: StructuralTypeId) -> Checked<bool> {
        Ok(matches!(self.record_type(record)?.shape,
            StorageShape::ByteSequence(carrier) if is_stored_view(carrier)))
    }

    /// Mints a root place: its Terminal `PlaceId`, its row and its `roots`
    /// entry, all three by `push` so they stay the same integer.
    pub(in crate::lower) fn root(
        &mut self,
        kind: StructuralPlaceKind,
        record: StructuralTypeId,
    ) -> Checked<(PlaceId, ExactPlaceId)> {
        let place: PlaceId = self.roots.push((kind, record));
        let exact = self.tables.places.push(PlaceRow {
            origin: PlaceOrigin::Root(place),
            children: terminal_check_tables::bindings::Children::Empty,
        });
        if self.tables.roots.push(exact) != place {
            return Err(self.internal("a root place and its table row disagree"));
        }
        Ok((place, exact))
    }

    pub(in crate::lower) fn exact_root(&self, place: PlaceId) -> Checked<ExactPlaceId> {
        terminal_check_tables::row(&self.tables.roots, place, self.id, Construct::Machine).copied()
    }

    pub(super) fn project(
        &mut self,
        parent: ExactPlaceId,
        segment: Segment,
    ) -> Checked<ExactPlaceId> {
        terminal_check_tables::bindings::intern_projection(
            self.id,
            &mut self.tables.places,
            parent,
            segment,
        )
    }

    pub(super) fn write(
        &mut self,
        place: ExactPlaceId,
        at: ProgramPoint,
        content: Content,
    ) -> Checked<()> {
        self.tables
            .places
            .checked(place, self.id, Construct::Place(place))?;
        self.writes.push(WriteRow { place, at, content });
        self.touch_selected(place)
    }

    /// A store, move or exclusive loan reaching `place` may change any
    /// enclosing dispatch subject it overlaps, so that arm's payload block
    /// parameters no longer hold the subject's current payload. Later reads
    /// of the payload are ordinary `Case` reads the checker judges.
    /// structural_access.md: "A read is not equality with the initializer or
    /// a previous read: intervening stores and calls can change storage".
    pub(super) fn touch_selected(&mut self, place: ExactPlaceId) -> Checked<()> {
        for position in 0..self.selected.len() {
            let chosen = &self.selected[position];
            if !chosen.parameters.is_empty() && self.may_touch(chosen.place, place)? {
                self.selected[position].parameters.clear();
            }
        }
        Ok(())
    }

    /// The root and segments that reach `place`, root first.
    pub(super) fn lineage(&self, place: ExactPlaceId) -> Checked<(PlaceId, Vec<Segment>)> {
        let mut segments = Vec::new();
        let root = self.lineage_into(place, &mut segments)?;
        Ok((root, segments))
    }

    /// Writes the root-first segment path of `place` into `segments`, reusing
    /// its allocation, and returns the root `PlaceId`.
    pub(in crate::lower) fn lineage_into(
        &self,
        mut place: ExactPlaceId,
        segments: &mut Vec<Segment>,
    ) -> Checked<PlaceId> {
        segments.clear();
        loop {
            let row = self
                .tables
                .places
                .get(place)
                .ok_or_else(|| self.internal("an exact place has no row"))?;
            match row.origin {
                PlaceOrigin::Root(root) => {
                    segments.reverse();
                    return Ok(root);
                }
                PlaceOrigin::Projection { parent, segment } => {
                    segments.push(segment);
                    place = parent;
                }
            }
        }
    }

    /// The root storage place of `place`, without allocating a path vector.
    pub(super) fn root_of(&self, mut place: ExactPlaceId) -> Checked<PlaceId> {
        loop {
            let row = self
                .tables
                .places
                .get(place)
                .ok_or_else(|| self.internal("an exact place has no row"))?;
            match row.origin {
                PlaceOrigin::Root(root) => return Ok(root),
                PlaceOrigin::Projection { parent, .. } => place = parent,
            }
        }
    }

    /// Whether a write to `place` may change `subject`, by the checker's own
    /// relation: distinct roots are distinct storage, and beneath one root
    /// `place_paths::may_overlap` decides.
    pub(super) fn may_touch(&self, subject: ExactPlaceId, place: ExactPlaceId) -> Checked<bool> {
        let subject_root = self.root_of(subject)?;
        let root = self.root_of(place)?;
        if subject_root != root {
            return Ok(false);
        }
        if subject == place {
            return Ok(true);
        }
        let (_, subject_path) = self.lineage(subject)?;
        let (_, path) = self.lineage(place)?;
        Ok(terminal_semantics::storage::place_paths::may_overlap(
            &Default::default(),
            &subject_path,
            &path,
        ))
    }

    /// Register a demanded scalar leaf. Logical identities are allocated in
    /// exact-place order after lowering, including leaves named only in clauses.
    pub(super) fn initial_content(
        &mut self,
        leaf: ExactPlaceId,
        scalar_type: ScalarType,
    ) -> Checked<()> {
        self.demand_content(leaf, scalar_type, false)
    }

    /// Register a speculative entry-only demanded scalar leaf for a cyclic
    /// loop-head record formal. Sets `entry_only = true` only when `leaf` had
    /// no prior content demand; any real demand upgrades `entry_only` to `false`.
    pub(super) fn initial_content_entry_only(
        &mut self,
        leaf: ExactPlaceId,
        scalar_type: ScalarType,
    ) -> Checked<()> {
        self.demand_content(leaf, scalar_type, true)
    }

    pub(super) fn demand_content(
        &mut self,
        leaf: ExactPlaceId,
        scalar_type: ScalarType,
        requested_entry_only: bool,
    ) -> Checked<()> {
        let index = usize::try_from(leaf.get() - 1)
            .map_err(|_| self.internal("place identity exceeds the address space"))?;
        if self.demanded_places.len() <= index {
            self.demanded_places
                .resize(index + 1, crate::lower::DemandedPlace::default());
        }
        if !self.demanded_places[index].record_content(scalar_type, requested_entry_only) {
            return Err(self.internal("a demanded storage leaf has two scalar types"));
        }
        Ok(())
    }

    /// Register a sum whose case a clause may test at a boundary. As for a
    /// leaf, its names are allocated in exact-place order after lowering.
    pub(super) fn initial_case(
        &mut self,
        sum: ExactPlaceId,
        sum_type: StructuralTypeId,
    ) -> Checked<()> {
        let index = usize::try_from(sum.get() - 1)
            .map_err(|_| self.internal("place identity exceeds the address space"))?;
        if self.demanded_places.len() <= index {
            self.demanded_places
                .resize(index + 1, crate::lower::DemandedPlace::default());
        }
        if self.demanded_places[index]
            .case
            .is_some_and(|previous| previous != sum_type)
        {
            return Err(self.internal("a demanded sum place has two types"));
        }
        self.demanded_places[index].case = Some(sum_type);
        Ok(())
    }

    // Register the storage leaves a use or type contract observes. Calls and
    // invocation entry supply identities only at independently checked boundaries.

    pub(in crate::lower) fn demand_rank_path(
        &mut self,
        root: PlaceId,
        path: &[terminal_psi::StructuralPathSegment],
        scalar_type: ScalarType,
        is_extent: bool,
    ) -> Checked<()> {
        let mut exact = self.exact_root(root)?;
        if !path.is_empty() {
            let root_ty = self
                .roots
                .get(root)
                .map(|(_, ty)| *ty)
                .ok_or_else(|| self.internal("ranking path has no root declaration"))?;
            if let Some(segments) = crate::lower::places::contents::structural_path_to_segments(
                self.structural_types,
                root_ty,
                path,
            ) {
                for segment in segments {
                    exact = self.project(exact, segment)?;
                }
            } else {
                return Ok(());
            }
        }
        if is_extent {
            exact = self.project(exact, Segment::Extent)?;
        }
        self.initial_content(exact, scalar_type)
    }

    /// Whether `record` is a plain non-linear value record with at least one
    /// field and without declaration-level `requires`, cleanup, or view
    /// descriptors, eligible for entry-only cyclic loop-head field naming.
    fn is_plain_entry_only_record(&self, record: StructuralTypeId) -> Checked<bool> {
        if self.records.primitive_value_type(record).is_some() {
            return Ok(false);
        }
        let data = self.record_type(record)?;
        if data.multiplicity == StructuralMultiplicity::Linear
            || !data.requires.is_empty()
            || data.cleanup.is_some()
            || data.shape.descriptor_length_operation().is_some()
        {
            return Ok(false);
        }
        let declaration = match self.structural_type_index {
            Some(type_index) => type_index.find(record),
            None => self
                .structural_types
                .get((record.get() - 1) as usize)
                .filter(|candidate| candidate.id == record)
                .or_else(|| {
                    self.structural_types
                        .binary_search_by_key(&record, |candidate| candidate.id)
                        .ok()
                        .map(|position| &self.structural_types[position])
                }),
        };
        if let Some(declaration) = declaration
            && (declaration.multiplicity == StructuralMultiplicity::Linear
                || !declaration.requires.is_empty()
                || declaration.owns_linear_claim
                || declaration.nominal_cleanup.is_some())
        {
            return Ok(false);
        }
        Ok(matches!(data.shape, StorageShape::Record(ref fields) if !fields.is_empty()))
    }

    /// Name scalar leaves reachable through plain non-linear value record
    /// fields beneath `place` as entry-only demands (`entry_only = true`),
    /// skipping linear types, `requires`-bearing records, cleanup-bearing
    /// resources, and descriptor views, and without expanding sum payloads,
    /// arrays, or references. When `remaining_depth` is `Some(depth)`,
    /// recursion stops once `depth == 0` (for example, `Some(1)` for
    /// `SharedBorrow` names only direct scalar fields).
    pub(in crate::lower) fn name_record_field_contents_entry_only(
        &mut self,
        place: ExactPlaceId,
        value_type: ValueType,
        remaining_depth: Option<usize>,
    ) -> Checked<()> {
        match value_type {
            ValueType::Rigid(_) => Ok(()),
            ValueType::Scalar(scalar_type, _) => {
                self.initial_content_entry_only(place, scalar_type)
            }
            ValueType::Record(record, ..) => {
                if remaining_depth == Some(0) {
                    return Ok(());
                }
                if let Some(ValueType::Scalar(scalar_type, _)) =
                    self.records.primitive_value_type(record)
                {
                    return self.initial_content_entry_only(place, scalar_type);
                }
                let data = self.record_type(record)?;
                if data.multiplicity == StructuralMultiplicity::Linear
                    || !data.requires.is_empty()
                    || data.cleanup.is_some()
                    || data.shape.descriptor_length_operation().is_some()
                {
                    return Ok(());
                }
                if let StorageShape::PrimitiveScalar { scalar_type, .. } = data.shape {
                    return self.initial_content_entry_only(place, scalar_type);
                }
                if !self.is_plain_entry_only_record(record)? {
                    return Ok(());
                }
                let next_depth = remaining_depth.map(|depth| depth - 1);
                let fields: Vec<_> = self
                    .record_type(record)?
                    .fields()
                    .iter()
                    .map(|field| (field.id, field.value_type))
                    .collect();
                for (field_id, field_type) in fields {
                    match field_type {
                        ValueType::Rigid(_) => {}
                        ValueType::Scalar(scalar_type, _) => {
                            let leaf = self.project(place, Segment::Field(field_id))?;
                            self.initial_content_entry_only(leaf, scalar_type)?;
                        }
                        ValueType::Record(nested_record, ..) => {
                            if next_depth == Some(0) {
                                continue;
                            }
                            if !self.is_plain_entry_only_record(nested_record)? {
                                continue;
                            }
                            let leaf = self.project(place, Segment::Field(field_id))?;
                            self.name_record_field_contents_entry_only(
                                leaf, field_type, next_depth,
                            )?;
                        }
                    }
                }
                Ok(())
            }
        }
    }

    pub(in crate::lower) fn name_contents(
        &mut self,
        place: ExactPlaceId,
        value_type: ValueType,
    ) -> Checked<()> {
        match value_type {
            ValueType::Rigid(_) => Err(self.internal("a field of a rigid type")),
            ValueType::Scalar(scalar_type, _) => self.initial_content(place, scalar_type),
            ValueType::Record(record, _, _) => {
                if let Some(ValueType::Scalar(scalar_type, _)) =
                    self.records.primitive_value_type(record)
                {
                    return self.initial_content(place, scalar_type);
                }
                let data = self.record_type(record)?;
                if !data.requires.is_empty() {
                    let subject = terminal_check_tables::program::self_place()
                        .ok_or_else(|| self.internal("data subject identity"))?;
                    if let Some(observations) = self
                        .default_observations
                        .and_then(|table| table.type_observations(record))
                    {
                        if !observations.is_empty() {
                            self.name_observations(observations, &[(subject, place)], None, &[])?;
                        }
                    } else {
                        for clause in data.requires.iter() {
                            self.name_clause_contents(clause, &[(subject, place)], None)?;
                        }
                    }
                }
                if matches!(data.shape, StorageShape::FixedArray { .. }) {
                    return Ok(());
                }
                if let StorageShape::PrimitiveScalar { scalar_type, .. } = data.shape {
                    return self.initial_content(place, scalar_type);
                }
                if data.shape.descriptor_length_operation().is_some() {
                    let extent = self.project(place, Segment::Extent)?;
                    let scalar_type = ScalarType::Integer(
                        semantic_vocabulary::IntegerType::new(
                            semantic_vocabulary::IntegerSign::Unsigned,
                            64,
                        )
                        .expect("u64 is valid"),
                    );
                    return self.initial_content(extent, scalar_type);
                }
                // Demand-driven closure: do not eagerly expand all nested record
                // fields or sum payloads here. Actual scalar reads, case tests,
                // clauses, and `DataDomain` invariants seed demands, and
                // `name_default_contents` propagates them across transfer edges.
                Ok(())
            }
        }
    }

    /// Register every leaf a `requires` clause names, for each data type a
    /// field access passes through on its way from `root` down `steps`. A
    /// clause such as `self.i <= 5 && self.j <= 4` is stated over all of
    /// its fields at once: the goal of a store into `i` names what `j`
    /// holds there, and what a formal held at entry is known under the
    /// clause only when each field it names has an entry value
    /// (`terminal-psi-to-terminal-psi`, `Storage::entry_type_premises`).
    /// The names stop at a runtime index or a case payload: neither has a
    /// fixed place an entry value could belong to.
    pub(super) fn name_passed_clauses(&mut self, root: PlaceId, steps: &[Step]) -> Checked<()> {
        let subject = terminal_check_tables::program::self_place()
            .ok_or_else(|| self.internal("data subject identity"))?;
        let mut place = self.exact_root(root)?;
        for step in steps {
            let owner = match *step {
                Step::Field { owner, .. }
                | Step::Referent { owner }
                | Step::Index {
                    owner,
                    fixed: Some(_),
                    ..
                } => owner,
                Step::Index { fixed: None, .. } | Step::Payload { .. } => break,
            };
            let data = self.record_type(owner)?;
            if !data.requires.is_empty() {
                if let Some(observations) = self
                    .default_observations
                    .and_then(|table| table.type_observations(owner))
                {
                    if !observations.is_empty() {
                        self.name_observations(observations, &[(subject, place)], None, &[])?;
                    }
                } else {
                    for clause in data.requires.iter() {
                        self.name_clause_contents(clause, &[(subject, place)], None)?;
                    }
                }
            }
            place = self.step(place, *step)?;
        }
        Ok(())
    }

    /// The declared field or payload field a step selects.
    pub(super) fn declared(&self, step: Step) -> Checked<&'a RecordField> {
        match step {
            Step::Index { .. } | Step::Referent { .. } => None,
            Step::Field { owner, field } => self.record_type(owner)?.fields().get(field),
            Step::Payload { owner, case, field } => self
                .record_type(owner)?
                .cases()
                .get(case)
                .and_then(|case| case.fields.get(field)),
        }
        .ok_or_else(|| self.internal("a field is past its declaration"))
    }

    pub(super) fn case_of(
        &self,
        owner: StructuralTypeId,
        case: usize,
    ) -> Checked<&'a crate::body::CaseType> {
        self.record_type(owner)?
            .cases()
            .get(case)
            .ok_or_else(|| self.internal("a case is past its sum's declaration"))
    }

    /// A nested projection can be typed as Link<opened S> while its parent
    /// place still stores Link<schema S>. Resolve the checked loan coordinate
    /// in the stored declaration, just as the operation's named path does.
    pub(super) fn stored_field_id(
        &self,
        parent: ExactPlaceId,
        step: Step,
    ) -> Checked<semantic_vocabulary::StructuralFieldId> {
        let selected = self.declared(step)?.id;
        let Step::Field { owner, .. } = step else {
            return Ok(selected);
        };
        if self.records.field_openings.is_empty() {
            return Ok(selected);
        }
        let (root, path) = self.lineage(parent)?;
        let (_, root_type) = self
            .roots
            .get(root)
            .ok_or_else(|| self.internal("field parent has no root type"))?;
        let Some(stored) = terminal_semantics::descriptor_lifetimes::descriptor_location_type(
            self.structural_types,
            *root_type,
            &path,
        ) else {
            return Ok(selected);
        };
        if owner == stored {
            return Ok(selected);
        }

        use semantic_vocabulary::CanonicalStructuralPathSegment::Field;
        let mapped = terminal_semantics::call_projection::translate(
            self.structural_types,
            owner,
            stored,
            &[Field(selected)],
        );
        match mapped.as_deref() {
            Some([Field(field)]) => Ok(*field),
            _ => Err(self.internal("opened member does not match its declared storage field")),
        }
    }

    /// The place one step beneath `parent`, interned.
    pub(super) fn step(&mut self, parent: ExactPlaceId, step: Step) -> Checked<ExactPlaceId> {
        if let Step::Referent { owner } = step {
            if !matches!(
                self.record_type(owner)?.shape,
                StorageShape::Reference { .. }
            ) {
                return Err(self.internal("a referent step has no reference descriptor"));
            }
            return self.project(parent, Segment::Referent);
        }
        if let Step::Index {
            selector, fixed, ..
        } = step
        {
            return self.project(
                parent,
                match fixed {
                    Some(index) => Segment::FixedIndex(index),
                    None => Segment::RuntimeIndex { selector },
                },
            );
        }
        let field = self.stored_field_id(parent, step)?;
        let parent = match step {
            Step::Index { .. } | Step::Referent { .. } => {
                return Err(self.internal("a non-field step was not projected"));
            }
            Step::Field { .. } => parent,
            Step::Payload { owner, case, .. } => {
                let case = self.case_of(owner, case)?.id;
                self.project(parent, Segment::Case(case))?
            }
        };
        self.project(parent, Segment::Field(field))
    }

    /// The Terminal Psi storage path of `steps`: each field by the interned
    /// identity its declaration carries, each case by its identity. It is
    /// written into operations, which is the form Terminal Psi gives them;
    /// nothing here compares it.
    pub(in crate::lower) fn storage_path(
        &mut self,
        steps: &[Step],
        site: ExecutionSite,
        source: SourceOrigin,
    ) -> Checked<Vec<StructuralPathSegment>> {
        let mut path = Vec::with_capacity(steps.len());
        for step in steps {
            let identity = match *step {
                Step::Referent { .. } => {
                    path.push(StructuralPathSegment::Referent);
                    continue;
                }
                Step::Index {
                    owner,
                    selector,
                    fixed,
                    collection_place,
                    contract,
                    ..
                } => {
                    let extent = self.index_extent(owner)?;
                    if let Some(index) = fixed
                        && !matches!(extent, CollectionExtent::Fixed(length) if index < length)
                    {
                        return Err(self
                            .internal("a captured fixed index exceeds its declared array extent"));
                    }
                    let segment = match fixed {
                        Some(index) => StructuralPathSegment::FixedIndex(index),
                        None => {
                            let before = self.here()?;
                            let contract = self
                                .pending_collection_contracts
                                .get(contract)
                                .cloned()
                                .ok_or_else(|| {
                                    self.internal("runtime index lost its collection contract")
                                })?;
                            let collection_length = if matches!(
                                extent,
                                CollectionExtent::StoredLength
                                    | CollectionExtent::LiveLength { .. }
                            ) {
                                let (root, segments) = self.lineage(collection_place)?;
                                let field = match segments.last() {
                                    Some(Segment::Field(field)) => Some(*field),
                                    _ => None,
                                };
                                terminal_semantics::preceding_collection_length(
                                    &self.draft()?.operations,
                                    root,
                                    &path,
                                    field,
                                )
                            } else {
                                None
                            };
                            let obligation = self
                                .collection_requirement(
                                    contract,
                                    site,
                                    before,
                                    collection_place,
                                    collection_length,
                                    vec![selector],
                                    None,
                                    source,
                                )?
                                .ok_or_else(|| {
                                    self.internal(
                                        "runtime index contract owes no bound requirement",
                                    )
                                })?;
                            StructuralPathSegment::RuntimeIndex {
                                index: selector,
                                obligation,
                            }
                        }
                    };
                    path.push(segment);
                    continue;
                }
                Step::Field { owner, field } => self
                    .records
                    .field_identities
                    .row(owner, self.id)?
                    .get(field),
                Step::Payload { owner, case, field } => {
                    path.push(StructuralPathSegment::Case(self.case_of(owner, case)?.id));
                    self.records
                        .payload_identities
                        .case_row(owner, case, self.id)?
                        .and_then(|fields| fields.get(field))
                }
            };
            path.push(StructuralPathSegment::Field(*identity.ok_or_else(
                || self.internal("a field has no declared identity"),
            )?));
        }
        Ok(path)
    }

    pub(super) fn array_element(
        &self,
        array: StructuralTypeId,
    ) -> Checked<(StructuralTypeId, Qualification, CollectionExtent)> {
        match self.record_type(array)?.shape {
            StorageShape::FixedArray {
                element,
                qualification,
                length: terminal_psi::ArrayExtent::Literal(length),
            } => Ok((element, qualification, CollectionExtent::Fixed(length))),
            StorageShape::FixedArray {
                element,
                qualification,
                length: terminal_psi::ArrayExtent::Parameter { owner, value },
            } => Ok((
                element,
                qualification,
                CollectionExtent::Parameter { owner, value },
            )),
            StorageShape::FixedArray {
                element,
                qualification,
                length: terminal_psi::ArrayExtent::Application(application),
            } => Ok((
                element,
                qualification,
                CollectionExtent::Application(application),
            )),
            StorageShape::ElementView {
                element,
                qualification,
                ..
            } => Ok((element, qualification, CollectionExtent::StoredLength)),
            _ => Err(self.internal("a collection has no element/extent declaration")),
        }
    }

    pub(super) fn storage_value_type(
        &self,
        storage: StructuralTypeId,
        record_qualification: Qualification,
    ) -> Checked<ValueType> {
        Ok(match self.record_type(storage)?.shape {
            StorageShape::PrimitiveScalar {
                scalar_type,
                qualification,
            } => ValueType::Scalar(
                scalar_type,
                if qualification.is_none() {
                    record_qualification
                } else {
                    qualification
                },
            ),
            _ => ValueType::Record(storage, record_qualification, crate::body::Regions::NONE),
        })
    }

    pub(super) fn index_extent(&self, owner: StructuralTypeId) -> Checked<CollectionExtent> {
        if let StorageShape::ByteSequence(carrier) = self.record_type(owner)?.shape {
            return Ok(match carrier {
                terminal_psi::ByteSequenceCarrier::BoundedOwned { capacity } => {
                    CollectionExtent::LiveLength { capacity }
                }
                // A bounded byte reference is a pointer to its exact declared
                // extent; an owned byte carrier above has a separate live length.
                terminal_psi::ByteSequenceCarrier::BoundedView { capacity, .. } => {
                    CollectionExtent::Fixed(capacity)
                }
                terminal_psi::ByteSequenceCarrier::BorrowedView { .. } => {
                    CollectionExtent::StoredLength
                }
            });
        }
        self.array_element(owner).map(|(_, _, extent)| extent)
    }

    pub(super) fn index_step(
        &mut self,
        owner: StructuralTypeId,
        element: StructuralTypeId,
        collection_place: ExactPlaceId,
        expression: &Expression,
        contract: &crate::body::CollectionContract,
    ) -> Evaluation<Step> {
        let extent = self.index_extent(owner)?;
        let fixed = if contract.requires.len() <= 1 {
            match (extent, &expression.kind) {
                (
                    CollectionExtent::Fixed(length),
                    ExpressionKind::Integer(IntegerValue::Unsigned(value)),
                ) => u64::try_from(*value).ok().filter(|index| *index < length),
                (
                    CollectionExtent::Fixed(length),
                    ExpressionKind::Integer(IntegerValue::Signed(value)),
                ) => u64::try_from(*value).ok().filter(|index| *index < length),
                _ => None,
            }
        } else {
            None
        };
        let selector = continuing!(self.scalar(expression));
        let slot = self.pending_collection_contracts.len();
        self.pending_collection_contracts.push(contract.clone());
        Ok(Reached::Value(Step::Index {
            owner,
            element,
            selector,
            fixed,
            collection_place,
            contract: slot,
        }))
    }

    /// `value as +D` or `value as -D` on a record: a jump, at the cast, to a
    /// block whose one structural parameter is the result in its new
    /// domains, and the module's row naming that edge as the explicit change
    /// (`terminal_psi::StructuralQualificationChange`). A routed domain's row
    /// names the route this machine issues it by. `as =D` keeps the type, so
    /// it is the operand itself.
    ///
    /// A reference displays its domains on its referent (domains.md,
    /// "Mutable views"), as the memberships beneath its one `Referent` step,
    /// and a cast changes those the same way.
    ///
    /// `clauses` are what `value as +D` proves for a domain with predicates
    /// (`ExpressionKind::Establish`), each over the plain value at
    /// `self_place()`. They become the invariant of the cast's block, stated
    /// over its parameter, so the edge into it owes them of the operand
    /// (control_flow.md: "Every arrival proves the predicate under
    /// simultaneous destination-parameter to actual-argument substitution")
    /// and everything after knows them of the result, as `prove_membership`
    /// does for a scalar.
    pub(super) fn requalify(
        &mut self,
        operand: &Expression,
        expression: &Expression,
        clauses: &[semantic_vocabulary::Proposition],
        stated: Option<&terminal_check_tables::program::EstablishedCondition>,
    ) -> Evaluation<Located> {
        let Some(ValueType::Record(record, after, _)) = expression.result else {
            return Err(self.internal("a record cast has no record result"));
        };
        let (before_record, before) = match operand.result {
            Some(ValueType::Record(before_record, before, _)) => (before_record, before),
            _ => (record, Qualification::NONE),
        };
        let (whole, projected) = self.memberships(record, after)?;
        let (held, before_projected) = self.memberships(before_record, before)?;
        let (shown, displayed) = match self.record_type(record)?.shape {
            StorageShape::Reference { .. } => {
                let referent = |projected: &[terminal_psi::StructuralPathQualification]| {
                    projected
                        .iter()
                        .filter(|row| row.path.as_ref() == [StructuralPathSegment::Referent])
                        .map(|row| row.domain)
                        .collect::<Vec<_>>()
                };
                (referent(&projected), referent(&before_projected))
            }
            StorageShape::ElementView { .. } | StorageShape::ByteSequence(_) => {
                let elements = |projected: &[terminal_psi::StructuralPathQualification]| {
                    projected
                        .iter()
                        .filter(|row| row.path.as_ref() == [StructuralPathSegment::AllElements])
                        .map(|row| row.domain)
                        .collect::<Vec<_>>()
                };
                (elements(&projected), elements(&before_projected))
            }
            _ => (Vec::new(), Vec::new()),
        };
        let changes_memberships = held != whole || shown != displayed;
        if !changes_memberships && before_record == record {
            if clauses.is_empty() {
                return self.located(operand);
            }
            // A structural predicate can constrain the same storage without
            // issuing a domain token. A byte view, for example, can establish
            // UTF-8 on its backing bytes. Keep the predicate on the arrival
            // edge below even when the descriptor is unchanged.
            let shape = &self.record_type(record)?.shape;
            let stated_predicate = stated.is_some()
                && matches!(
                    shape,
                    StorageShape::FixedArray { .. }
                        | StorageShape::Record(_)
                        | StorageShape::Sum(_)
                        | StorageShape::Reference { .. }
                        | StorageShape::ByteSequence(_)
                );
            let view_change = matches!(shape, StorageShape::ByteSequence(_)) && before != after;
            if !stated_predicate && !view_change {
                return Err(self.internal("a cast that proves predicates adds no domain"));
            }
        }
        let added: Vec<_> = whole
            .iter()
            .filter(|domain| !held.contains(domain))
            .chain(shown.iter().filter(|domain| !displayed.contains(domain)))
            .copied()
            .collect();
        if !added.is_empty()
            && (held.iter().any(|domain| !whole.contains(domain))
                || displayed.iter().any(|domain| !shown.contains(domain)))
        {
            return Err(self.internal("a record cast that both adds and removes domains"));
        }
        let establishments = self
            .qualifications
            .structural_establishments(self.id, &added)?;
        let value = if let StorageShape::ElementView {
            element,
            access: None,
            ..
        } = self.record_type(before_record)?.shape
        {
            let lent =
                continuing!(self.lend(operand, language_core::ReferenceAccess::Mutable, false));
            let operation = self.operation_identity(expression.source);
            let before_point = self.here()?;
            self.obligation(
                ObligationKind::Loan {
                    captured: lent.place,
                    access: language_core::ReferenceAccess::Mutable,
                    lender: lent.lender,
                },
                before_point,
                expression.source,
            );
            let source = StructuralArgument {
                place: lent.argument.0,
                path: self
                    .storage_path(
                        &lent.argument.1,
                        ExecutionSite::Operation(operation),
                        expression.source,
                    )?
                    .into(),
                access: lent.argument.2,
            };
            let (root, exact_view) = self.root(
                StructuralPlaceKind::OperationResult {
                    producer: operation,
                    structural_type: before_record,
                },
                before_record,
            )?;
            self.draft()?.operations.push(Operation::unsuspended(
                operation,
                OperationResult::Structural(terminal_psi::SlabItem::new(owned_result(
                    root,
                    before_record,
                    StructuralMultiplicity::Affine,
                    (held.clone(), before_projected.clone()),
                ))),
                OperationKind::EstablishMutableElementView {
                    destination: root,
                    source,
                    element,
                    region: terminal_psi::ElementViewRegion::WholeCollection,
                },
            ));
            self.point = Some(ProgramPoint::AfterOperation(operation));
            self.write(
                exact_view,
                ProgramPoint::AfterOperation(operation),
                Content::Overwritten,
            )?;
            root
        } else {
            continuing!(self.record(operand))
        };
        let cast = self.block(expression.source);
        let (place, exact) = self.root(
            StructuralPlaceKind::BlockParameter {
                block: cast,
                position: 0,
            },
            record,
        )?;
        let parameter = terminal_psi::StructuralParameterDeclaration {
            place,
            position: 0,
            structural_type: record,
            multiplicity: self.held_multiplicity(value, record)?,
            access: StructuralAccess::Owned,
            qualifications: (whole).into(),
            projected_qualifications: (projected).into(),
            additional_input_qualifications: terminal_psi::ThinList::new(),
        };
        let id = self.id;
        self.blocks
            .get_mut(cast)
            .ok_or(Refusal {
                reason: RefusalReason::ForeignIdentity,
                site: terminal_check_tables::RefusalSite::Machine(id, Construct::Block(cast)),
                source_span: None,
                detail: Box::from("a record cast's block is past its function"),
                obligation: None,
            })?
            .structural_parameters
            .push(parameter);
        // Adding a domain still needs an arrival proof, even for an empty
        // predicate theory.
        let subject = crate::body::self_place()
            .ok_or_else(|| self.internal("cast subject place identity"))?;
        let mut predicate = Vec::with_capacity(clauses.len());
        for clause in clauses {
            self.name_clause_contents(clause, &[(subject, exact)], None)?;
            predicate.push(crate::canonical::substitute_parameters(
                clause,
                &[],
                &[Some(crate::canonical::FormalStorage::whole(place))],
                &self.tables.values,
                id,
            )?);
        }
        if let Some(stated) = stated {
            self.sources
                .predicate_establishments
                .push((cast, stated.clone()));
        }
        // Removing a domain leaves the same value. Keep its existing facts
        // in scope, just as for a scalar cast that only removes domains.
        let only_removes_domains =
            changes_memberships && added.is_empty() && clauses.is_empty() && stated.is_none();
        if !only_removes_domains {
            self.outputs
                .invariants
                .push(terminal_psi::ScalarBlockInvariant {
                    machine: id,
                    header: cast,
                    predicate: crate::canonical::conjunction(predicate, id)?,
                    arrivals: Vec::new(),
                });
        }
        let edge_ordinal = self.tables.edges.len() as u64 + 1;
        self.jump_with_structural(
            cast,
            Vec::new(),
            vec![StructuralArgument::whole(value, StructuralAccess::Owned)],
            expression.source,
        )?;
        if changes_memberships {
            let edge = semantic_vocabulary::EdgeId::new(edge_ordinal)
                .ok_or_else(|| self.internal("qualification edge identity overflow"))?;
            self.outputs
                .structural_changes
                .push(terminal_psi::StructuralQualificationChange {
                    machine: id,
                    edge,
                    argument_ordinal: 0,
                    source: value,
                    destination: place,
                    establishments,
                });
        }
        self.enter(cast);
        Ok(Reached::Value(Located {
            root: place,
            place: exact,
            path: Vec::new(),
            record,
            fresh: true,
        }))
    }

    pub(super) fn require_value_indices(
        &mut self,
        operand: &Expression,
        indices: &[(
            semantic_vocabulary::StructuralFieldId,
            crate::body::ValueIndexExpectation,
        )],
        expression: &Expression,
    ) -> Evaluation<Located> {
        let Some(ValueType::Record(record, qualification, _)) = expression.result else {
            return Err(self.internal("a value-index check has no record result"));
        };
        let (whole, projected) = self.memberships(record, qualification)?;
        let value = continuing!(self.record(operand));
        let mut expected_terms = Vec::with_capacity(indices.len());
        for (field, expectation) in indices {
            let term = match expectation {
                crate::body::ValueIndexExpectation::Expression(expected) => {
                    self.witness(expected)?.term(&self.erased_applications)
                }
                crate::body::ValueIndexExpectation::SameAsSlot(slot) => {
                    let Some(Bound::Record(dest_root)) = *self.slot_mut(*slot)? else {
                        return Err(
                            self.internal("reassigned value-indexed slot has no bound record root")
                        );
                    };
                    if let Some(captured) = self.place_value_indices.get(&(dest_root, *field)) {
                        captured.clone()
                    } else {
                        let scalar_type = self
                            .record_type(record)?
                            .erased
                            .iter()
                            .find(|erased| erased.id == *field)
                            .and_then(|erased| erased.value_type.scalar())
                            .ok_or_else(|| {
                                self.internal("reassigned value-index field has no scalar carrier")
                            })?;
                        let path =
                            vec![semantic_vocabulary::CanonicalStructuralPathSegment::Field(
                                *field,
                            )];
                        match scalar_type {
                            ScalarType::Integer(scalar_type) => {
                                semantic_vocabulary::ScalarTerm::IntegerField {
                                    version: semantic_vocabulary::ContentPlaceVersion::Current,
                                    root: dest_root,
                                    path,
                                    scalar_type,
                                }
                            }
                            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE) => {
                                semantic_vocabulary::ScalarTerm::BooleanField {
                                    version: semantic_vocabulary::ContentPlaceVersion::Current,
                                    root: dest_root,
                                    path,
                                }
                            }
                            _ => {
                                return Err(
                                    self.internal("value index has an unsupported scalar carrier")
                                );
                            }
                        }
                    }
                }
            };
            expected_terms.push((*field, term));
        }
        let (place, exact) = self.establish_value_index_invariant(
            value,
            record,
            whole,
            projected,
            expected_terms,
            expression.source,
        )?;
        Ok(Reached::Value(Located {
            root: place,
            place: exact,
            path: Vec::new(),
            record,
            fresh: true,
        }))
    }

    pub(super) fn establish_value_index_invariant(
        &mut self,
        value: PlaceId,
        record: StructuralTypeId,
        whole: Vec<semantic_vocabulary::StructuralDomainId>,
        projected: Vec<terminal_psi::StructuralPathQualification>,
        mut expected_terms: Vec<(
            semantic_vocabulary::StructuralFieldId,
            semantic_vocabulary::ScalarTerm,
        )>,
        source: SourceOrigin,
    ) -> Checked<(PlaceId, ExactPlaceId)> {
        let check = self.block(source);
        let (place, exact) = self.root(
            StructuralPlaceKind::BlockParameter {
                block: check,
                position: 0,
            },
            record,
        )?;
        for (field, term) in &expected_terms {
            self.place_value_indices
                .insert((place, *field), term.clone());
        }
        // Pass every referenced scalar ValueId as a scalar block parameter of
        // `check` so the block invariant names only in-scope parameters.
        let mut scalar_args: Vec<(semantic_vocabulary::ValueId, ScalarType)> = Vec::new();
        for (_, term) in &expected_terms {
            collect_scalar_value_ids(term, &mut scalar_args);
        }
        let mut argument_ids = Vec::with_capacity(scalar_args.len());
        let mut remap = Vec::with_capacity(scalar_args.len());
        for (position, (original, scalar_type)) in scalar_args.into_iter().enumerate() {
            let param = self.value(
                scalar_type,
                ValueOrigin::BlockParameter {
                    block: check,
                    position: position as u32,
                },
            );
            self.parameter(check, param, scalar_type)?;
            argument_ids.push(original);
            remap.push((original, param));
        }
        for (_, term) in &mut expected_terms {
            remap_scalar_value_ids(term, &remap);
        }
        let parameter = terminal_psi::StructuralParameterDeclaration {
            place,
            position: 0,
            structural_type: record,
            multiplicity: self.held_multiplicity(value, record)?,
            access: StructuralAccess::Owned,
            qualifications: (whole).into(),
            projected_qualifications: (projected).into(),
            additional_input_qualifications: terminal_psi::ThinList::new(),
        };
        let id = self.id;
        self.blocks
            .get_mut(check)
            .ok_or(Refusal {
                reason: RefusalReason::ForeignIdentity,
                site: terminal_check_tables::RefusalSite::Machine(id, Construct::Block(check)),
                source_span: None,
                detail: Box::from("a value-index check block is past its function"),
                obligation: None,
            })?
            .structural_parameters
            .push(parameter);
        let subject = crate::body::self_place()
            .ok_or_else(|| self.internal("value-index subject place identity"))?;
        let mut predicate = Vec::with_capacity(expected_terms.len());
        for (field, expected) in expected_terms {
            let scalar_type = expected.scalar_type();
            let path = vec![semantic_vocabulary::CanonicalStructuralPathSegment::Field(
                field,
            )];
            let self_field = match scalar_type {
                ScalarType::Integer(scalar_type) => semantic_vocabulary::ScalarTerm::IntegerField {
                    version: semantic_vocabulary::ContentPlaceVersion::Current,
                    root: subject,
                    path: path.clone(),
                    scalar_type,
                },
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE) => {
                    semantic_vocabulary::ScalarTerm::BooleanField {
                        version: semantic_vocabulary::ContentPlaceVersion::Current,
                        root: subject,
                        path: path.clone(),
                    }
                }
                _ => {
                    return Err(self.internal("value index has an unsupported scalar carrier"));
                }
            };
            self.name_clause_contents(
                &semantic_vocabulary::Proposition::Equal(self_field.clone(), self_field),
                &[(subject, exact)],
                None,
            )?;
            let actual = match scalar_type {
                ScalarType::Integer(scalar_type) => semantic_vocabulary::ScalarTerm::IntegerField {
                    version: semantic_vocabulary::ContentPlaceVersion::Current,
                    root: place,
                    path,
                    scalar_type,
                },
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE) => {
                    semantic_vocabulary::ScalarTerm::BooleanField {
                        version: semantic_vocabulary::ContentPlaceVersion::Current,
                        root: place,
                        path,
                    }
                }
                _ => unreachable!("checked above"),
            };
            predicate.push(crate::canonical::equal(actual, expected, id)?);
        }
        self.outputs
            .invariants
            .push(terminal_psi::ScalarBlockInvariant {
                machine: id,
                header: check,
                predicate: crate::canonical::conjunction(predicate, id)?,
                arrivals: Vec::new(),
            });
        self.jump_with_structural(
            check,
            argument_ids,
            vec![StructuralArgument::whole(value, StructuralAccess::Owned)],
            source,
        )?;
        self.enter(check);
        Ok((place, exact))
    }
}

pub(super) fn collect_scalar_value_ids(
    term: &semantic_vocabulary::ScalarTerm,
    out: &mut Vec<(semantic_vocabulary::ValueId, ScalarType)>,
) {
    if let semantic_vocabulary::ScalarTerm::Value { id, scalar_type } = *term {
        if !out.iter().any(|(existing, _)| *existing == id) {
            out.push((id, scalar_type));
        }
        return;
    }
    let mut pending = vec![term];
    while let Some(current) = pending.pop() {
        if let semantic_vocabulary::ScalarTerm::Value { id, scalar_type } = *current {
            if !out.iter().any(|(existing, _)| *existing == id) {
                out.push((id, scalar_type));
            }
        } else {
            pending.extend(current.operands());
        }
    }
}

pub(super) fn remap_scalar_value_ids(
    term: &mut semantic_vocabulary::ScalarTerm,
    remap: &[(semantic_vocabulary::ValueId, semantic_vocabulary::ValueId)],
) {
    if remap.is_empty() {
        return;
    }
    if let semantic_vocabulary::ScalarTerm::Value { id, .. } = term {
        if let Some((_, replacement)) = remap.iter().find(|(original, _)| original == id) {
            *id = *replacement;
        }
        return;
    }
    let mut pending = vec![term];
    while let Some(current) = pending.pop() {
        if let semantic_vocabulary::ScalarTerm::Value { id, .. } = current {
            if let Some((_, replacement)) = remap.iter().find(|(original, _)| original == id) {
                *id = *replacement;
            }
        } else {
            pending.extend(current.operands_mut());
        }
    }
}
