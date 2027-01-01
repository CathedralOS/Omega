// Binds data-type `requires` clauses against live storage (`Held`), records the places a clause reads (`Named`), and binds scalar read premises (`Observed`).

use super::super::*;

pub(in crate::storage::places) fn position_of(
    cases: &[StructuralCaseDeclaration],
    case: StructuralCaseId,
) -> usize {
    cases
        .iter()
        .position(|declared| declared.id == case)
        .unwrap_or(usize::MAX)
}

/// The names of a data type's `requires` clause, standing for what the
/// place `place` of that type holds at one point: each field the one value
/// the walk finds there, each case test whether the walk finds that case.
pub(in crate::storage::places) struct Held<'s, 'a> {
    pub(in crate::storage::places) point: Option<ProgramPoint>, // Explicit query point for cleanup/consumption epochs; `None` derives from `(block, up_to)`.
    pub(in crate::storage::places) storage: &'s Storage<'a>,
    pub(in crate::storage::places) references: &'s mut DescriptorAnalysis<'a>,
    pub(in crate::storage::places) tables: &'s MachineTables,
    pub(in crate::storage::places) place: &'s Lineage, // Storage place standing for `self_place()` in the data clause.
    pub(in crate::storage::places) block: BlockId,
    pub(in crate::storage::places) up_to: usize, // Operation prefix length inside `block` where we observe `place`.
    pub(in crate::storage::places) concerns: Construct,
    pub(in crate::storage::places) recast_bounds: Option<Vec<Proposition>>, // When `Some`, collects range-guard obligations for cross-carrier integer views.
}

/// Extend a clause's exact path. The storage walk independently checks each
/// field, case, index and referent step against the type reached by the
/// previous segment, so a clause through a stored reference names what the
/// reference actually lends there.
pub(in crate::storage::places) fn extended(
    mut place: Lineage,
    path: &[CanonicalStructuralPathSegment],
) -> Result<Lineage, crate::Unbound> {
    for segment in path {
        place.segments.push(match segment {
            CanonicalStructuralPathSegment::Field(field) => Segment::Field(*field),
            CanonicalStructuralPathSegment::Case(case) => Segment::Case(*case),
            CanonicalStructuralPathSegment::FixedIndex(position) => Segment::FixedIndex(*position),
            CanonicalStructuralPathSegment::Referent => Segment::Referent,
        });
    }
    Ok(place)
}

impl<'a> Held<'_, 'a> {
    pub(in crate::storage::places) fn at_place<'p>(
        &'p mut self,
        place: &'p Lineage,
    ) -> Held<'p, 'a> {
        Held {
            point: self.point,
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

    /// The place a clause's path names beneath the value the clause is
    /// about. The clause's root stands for `self` and for nothing else.
    pub(in crate::storage::places) fn beneath(
        &self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
    ) -> Result<Lineage, crate::Unbound> {
        if Some(root) != terminal_check_tables::program::self_place() {
            return Err(crate::Unbound::Refused(self.storage.foreign(
                self.concerns,
                "a data clause names storage other than its own value",
            )));
        }
        extended(self.place.clone(), path)
    }
}

impl Held<'_, '_> {
    /// A selected case answers directly, and a sum that keeps the case it
    /// held at a storage boundary answers with that boundary's name of the
    /// case. Otherwise, each other declared case must be excluded on every
    /// arrival to the same storage.
    pub(in crate::storage::places) fn case_at(
        &mut self,
        sum: &Lineage,
        case: StructuralCaseId,
    ) -> Checked<Option<CaseAnswer>> {
        let storage = self.storage;
        let concerns = self.concerns;
        let mut read = |excluded, use_case_edges| {
            let mut budget = storage.budget();
            budget.used = self.point;
            budget.use_case_edges = use_case_edges;
            storage.reaching(
                self.references,
                self.tables,
                Asked::Case(sum, excluded),
                (self.block, self.up_to),
                &mut budget,
                concerns,
            )
        };
        let named = |place, after: Option<OperationId>| {
            let names = match after {
                None => storage.boundaries.entry_cases.as_slice(),
                Some(call) => storage.boundaries.call_case_values(index(call.get())),
            };
            case_name(names, place, case).map(CaseAnswer::Named)
        };
        // A boundary name still identifies the value after a negative
        // membership test. It must not hide the excluded alternatives.
        let boundary = match read(None, true)? {
            Reached::Case(selected) => return Ok(Some(CaseAnswer::Holds(selected == case))),
            Reached::NamedCase { place, after } => Some((place, after)),
            Reached::Input(_)
            | Reached::InputProjection(_)
            | Reached::Cycle
            | Reached::Value(_)
            | Reached::ErasedTerm(_)
            | Reached::Zero(_)
            | Reached::Extent(_)
            | Reached::PackedLane { .. }
            | Reached::BytePredicate(_)
            | Reached::ExcludedCase
            | Reached::Established(_)
            | Reached::Unknown
            | Reached::Unestablished
            | Reached::Open
            | Reached::PossiblyOpen
            | Reached::Closed => None,
        };

        let Shape::Typed(sum_type) = storage.shape(sum, concerns)? else {
            return Ok(None);
        };
        let Some(cases) = storage.declaration(sum_type, concerns)?.shape.sum_cases() else {
            return Ok(None);
        };
        if !cases.iter().any(|declared| declared.id == case) {
            return Ok(None);
        }
        if read(Some(case), true)? == Reached::ExcludedCase {
            return Ok(Some(CaseAnswer::Holds(false)));
        }
        for other in cases.iter().filter(|declared| declared.id != case) {
            if read(Some(other.id), true)? != Reached::ExcludedCase {
                if let Some((place, after)) = boundary {
                    return Ok(named(place, after));
                }
                // A case decision refines a boundary observation. When paths
                // disagree on that refinement, their unchanged boundary can
                // still identify the Boolean. Writes stay on the reaching walk.
                return Ok(match read(None, false)? {
                    Reached::NamedCase { place, after } => named(place, after),
                    Reached::Input(_)
                    | Reached::InputProjection(_)
                    | Reached::Cycle
                    | Reached::Value(_)
                    | Reached::ErasedTerm(_)
                    | Reached::Zero(_)
                    | Reached::Extent(_)
                    | Reached::PackedLane { .. }
                    | Reached::BytePredicate(_)
                    | Reached::Case(_)
                    | Reached::ExcludedCase
                    | Reached::Established(_)
                    | Reached::Unknown
                    | Reached::Unestablished
                    | Reached::Open
                    | Reached::PossiblyOpen
                    | Reached::Closed => None,
                });
            }
        }
        Ok(Some(CaseAnswer::Holds(true)))
    }

    /// Scalar fields and descriptor lengths both use the contents reaching
    /// this observation point. A descriptor producer can supply its exact
    /// endpoint term without a new runtime measurement.
    pub(in crate::storage::places) fn observation(
        &mut self,
        leaf: &Lineage,
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        self.observation_with_pool(leaf, scalar_type, None)
    }

    pub(in crate::storage::places) fn observation_with_pool(
        &mut self,
        leaf: &Lineage,
        scalar_type: ScalarType,
        mut pool: Option<&mut ReachingPool>,
    ) -> Result<ScalarTerm, crate::Unbound> {
        let storage = self.storage;
        if !matches!(
            storage
                .shape(leaf, self.concerns)
                .map_err(crate::Unbound::Refused)?,
            Shape::Scalar(declared) if declared == scalar_type
        ) {
            return Err(crate::Unbound::Refused(storage.foreign(
                self.concerns,
                "a clause names storage with another scalar type",
            )));
        }
        let mut budget = match pool.as_deref_mut() {
            Some(pool) => {
                let mut reused = pool.checkout(
                    storage.graph.block_count(),
                    storage.boundaries.reaching_budget,
                );
                reused.observations = Observations::All;
                reused
            }
            None => storage.snapshot_budget(),
        };
        budget.used = self.point;
        budget.preserve_cross_carrier_scalar_view = self.recast_bounds.is_some();
        let reached_result = storage.reaching(
            self.references,
            self.tables,
            Asked::Contents(leaf),
            (self.block, self.up_to),
            &mut budget,
            self.concerns,
        );
        let reached = match reached_result {
            Ok(reached) => reached,
            Err(error) => {
                if let Some(pool) = pool {
                    pool.recycle(budget);
                }
                return Err(crate::Unbound::Refused(error));
            }
        };
        if let Reached::Extent(producer) = reached {
            let block = match storage.block(self.block) {
                Ok(block) => block,
                Err(error) => {
                    if let Some(pool) = pool {
                        pool.recycle(budget);
                    }
                    return Err(crate::Unbound::Refused(error));
                }
            };
            let point = self
                .up_to
                .min(block.operations.len())
                .checked_sub(1)
                .map_or(ProgramPoint::BlockEntry(self.block), |previous| {
                    ProgramPoint::AfterOperation(block.operations[previous].id)
                });
            let extent = storage.extent_contents(
                self.references,
                self.tables,
                producer,
                point,
                scalar_type,
                &budget,
            );
            if let Some(pool) = pool {
                pool.recycle(budget);
            }
            return extent
                .map_err(crate::Unbound::Refused)?
                .ok_or(crate::Unbound::Unproved(
                    "the descriptor's extent has no current endpoint correspondence",
                ));
        }
        if let Reached::PackedLane { producer, lane } = reached {
            let block = match storage.block(self.block) {
                Ok(block) => block,
                Err(error) => {
                    if let Some(pool) = pool {
                        pool.recycle(budget);
                    }
                    return Err(crate::Unbound::Refused(error));
                }
            };
            let point = self
                .up_to
                .min(block.operations.len())
                .checked_sub(1)
                .map_or(ProgramPoint::BlockEntry(self.block), |previous| {
                    ProgramPoint::AfterOperation(block.operations[previous].id)
                });
            let lane_term = storage.packed_lane_contents(
                self.references,
                self.tables,
                producer,
                lane,
                point,
                scalar_type,
                &budget,
            );
            if let Some(pool) = pool {
                pool.recycle(budget);
            }
            return lane_term
                .map_err(crate::Unbound::Refused)?
                .ok_or(crate::Unbound::Unproved(
                    "the packed vector lane has no current scalar correspondence",
                ));
        }
        if let Some(pool) = pool {
            pool.recycle(budget);
        }
        let Some((held, held_type)) = storage
            .reached_scalar_term(self.tables, reached, self.concerns)
            .map_err(crate::Unbound::Refused)?
        else {
            return Err(crate::Unbound::Unproved(
                "the clause's observation has no reaching value identity",
            ));
        };
        if held_type != scalar_type {
            if let (Some(bounds), ScalarType::Integer(from), ScalarType::Integer(to)) =
                (&mut self.recast_bounds, held_type, scalar_type)
                && !from.is_address()
                && !to.is_address()
                && from.bits().is_some()
                && from.bits() == to.bits()
            {
                let cast = ScalarTerm::IntegerExactCast {
                    source_type: from,
                    target_type: to,
                    operand: Box::new(held),
                };
                let goal = terminal_semantics::CanonicalScalarGoal::for_term(&cast)
                    .map_err(|_| {
                        crate::Unbound::Refused(storage.foreign(
                            self.concerns,
                            "cross-carrier storage view has inconsistent scalar semantics",
                        ))
                    })?
                    .ok_or_else(|| {
                        crate::Unbound::Refused(storage.foreign(
                            self.concerns,
                            "cross-carrier storage view has no range guard",
                        ))
                    })?
                    .kernel_proposition()
                    .map_err(|_| {
                        crate::Unbound::Refused(storage.foreign(
                            self.concerns,
                            "cross-carrier storage view has no canonical range guard",
                        ))
                    })?;
                if !bounds.contains(&goal) {
                    bounds.push(goal);
                }
                return Ok(cast);
            }
            if held_type == ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE)
                && matches!(
                    terminal_semantics::ScalarRepresentationViewPair::classify(
                        scalar_type,
                        ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                    ),
                    Some(terminal_semantics::ScalarRepresentationViewPair::ByteBoolean { .. })
                )
            {
                return Err(crate::Unbound::Unproved(
                    "the clause's observation holds a boolean written through a byte view",
                ));
            }
            return Err(crate::Unbound::Unproved(
                "a clause's observation holds a value of another type than its term",
            ));
        }
        Ok(held)
    }

    pub(in crate::storage::places) fn alignment_of(
        &mut self,
        actual: &Lineage,
        location: &[semantic_vocabulary::ScalarReadProjection],
        value_type: ScalarType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        let at = match self.point {
            Some(point) => point,
            None => self
                .storage
                .block_point(self.block, self.up_to)
                .map_err(crate::Unbound::Refused)?,
        };
        if let Ok(target) = indexed_place(
            self.storage,
            self.references,
            self.tables,
            actual.clone(),
            location,
            at,
        ) {
            let backed = self
                .storage
                .backing(
                    self.references,
                    &target,
                    self.block,
                    self.up_to,
                    self.concerns,
                )
                .map_err(crate::Unbound::Refused)?;
            if let Some(backed) = backed.single_place() {
                if let Some(steps) = backed
                    .segments
                    .iter()
                    .map(super::canonical_segment)
                    .collect::<Option<Vec<_>>>()
                    && let Ok(root_type) = self.storage.root_type(backed.root, self.concerns)
                    && let Some(path) = terminal_semantics::canonical_structural_storage_path(
                        self.storage.type_index,
                        root_type,
                        &steps,
                    )
                    && let Some(known) =
                        self.storage
                            .known_alignment_term(backed.root, &path, value_type)
                {
                    return Ok(known);
                }
                if let Ok(term) = self
                    .storage
                    .bind_alignment(self.tables, backed, &[], value_type)
                {
                    return Ok(term);
                }
            }
        }
        self.storage
            .bind_alignment(self.tables, actual, location, value_type)
    }

    pub(in crate::storage::places) fn extent_of(
        &mut self,
        place: &Lineage,
        scalar_type: semantic_vocabulary::IntegerType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        // A fixed array lends its declared extent. This is a type fact,
        // independent of its contents; loan and initialization checks still
        // decide whether the actual may supply the view.
        if let Shape::Typed(array) = self
            .storage
            .shape(place, self.concerns)
            .map_err(crate::Unbound::Refused)?
            && let StructuralTypeShape::FixedArray {
                length: terminal_psi::ArrayExtent::Literal(length),
                ..
            } = self
                .storage
                .declaration(array, self.concerns)
                .map_err(crate::Unbound::Refused)?
                .shape
        {
            if scalar_type
                != semantic_vocabulary::IntegerType::new(
                    semantic_vocabulary::IntegerSign::Unsigned,
                    64,
                )
                .expect("u64 is valid")
            {
                return Err(crate::Unbound::Refused(
                    self.storage
                        .foreign(self.concerns, "an array view extent that is not a u64"),
                ));
            }
            return ScalarTerm::integer(
                scalar_type,
                semantic_vocabulary::IntegerValue::Unsigned(u128::from(length)),
            )
            .map_err(|error| {
                crate::Unbound::Refused(self.storage.foreign(
                    self.concerns,
                    &format!("invalid fixed-array extent: {error:?}"),
                ))
            });
        }
        let mut leaf = place.clone();
        leaf.segments.push(Segment::Extent);
        self.observation(&leaf, ScalarType::Integer(scalar_type))
    }
    pub(in crate::storage::places) fn byte_predicate_of(
        &mut self,
        predicate: semantic_vocabulary::ByteSequencePredicate,
        actual: &Lineage,
    ) -> Result<ScalarTerm, crate::Unbound> {
        // Membership selects a debt, never its proof. Only the existing byte
        // source judgment may supply a fact about these actual contents.
        self.storage.byte_source_at(
            self.references,
            self.tables,
            predicate,
            actual,
            self.concerns,
            (self.block, self.up_to),
        )
    }

    pub(in crate::storage::places) fn byte_contents_of(
        &mut self,
        actual: &Lineage,
    ) -> Result<semantic_vocabulary::ByteContentsClauseValue, crate::Unbound> {
        self.storage.byte_contents_at(
            self.references,
            self.tables,
            actual,
            self.concerns,
            (self.block, self.up_to),
        )
    }

    pub(in crate::storage::places) fn case_of(
        &mut self,
        sum: &Lineage,
        case: StructuralCaseId,
    ) -> Result<crate::CaseAnswer, crate::Unbound> {
        self.case_at(sum, case)
            .map_err(crate::Unbound::Refused)?
            .ok_or(crate::Unbound::Unproved(
                "nothing says which case the storage a contract clause tests holds here",
            ))
    }
}

/// A data clause may name an input of the machine that checks it. A record
/// read under that machine's rigid `const` or value binder (`Index<Limit>`
/// in `machine first<Limit: u32>`) states `value < Limit` over the input
/// standing for `Limit` (generics.md, "Value binders and const
/// requirements"). Stage 05 keys such a record by its checking machine, and
/// an input keeps its value for the whole invocation, so the clause means
/// the same at every point. Any other value refuses.
pub(crate) fn clause_input(
    machine: MachineId,
    concerns: Construct,
    tables: &MachineTables,
    value: ValueId,
    scalar_type: ScalarType,
) -> Result<ScalarTerm, crate::Unbound> {
    match tables.values.get(value) {
        Some(row)
            if matches!(row.origin, ValueOrigin::MachineParameter { .. })
                && row.rigid.is_none()
                && row.scalar_type == scalar_type =>
        {
            Ok(ScalarTerm::value(value, scalar_type))
        }
        _ => Err(crate::Unbound::Refused(refusal(
            RefusalReason::ForeignIdentity,
            machine,
            concerns,
            "a data clause names a value that is no field of its own value",
        ))),
    }
}

impl crate::Bindings for Held<'_, '_> {
    type Error = crate::Unbound;
    fn validate_float_meaning_source(&mut self, source: &ScalarTerm) -> Result<(), Self::Error> {
        self.storage.validate_float_meaning_source(source)
    }

    fn value(
        &mut self,
        value: ValueId,
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        clause_input(
            self.storage.machine,
            self.concerns,
            self.tables,
            value,
            scalar_type,
        )
    }

    fn field(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        if version != semantic_vocabulary::ContentPlaceVersion::Current {
            return Err(crate::Unbound::Refused(self.storage.foreign(
                self.concerns,
                "a data predicate has no invocation-entry contents",
            )));
        }
        self.observation(&self.beneath(root, path)?, scalar_type)
    }

    fn structural_read(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[semantic_vocabulary::ScalarReadProjection],
        value_type: ScalarType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        if version != semantic_vocabulary::ContentPlaceVersion::Current {
            return Err(crate::Unbound::Refused(self.storage.foreign(
                self.concerns,
                "a data predicate has no invocation-entry contents",
            )));
        }
        let actual = self.beneath(root, &[])?;
        if let Some((semantic_vocabulary::ScalarReadProjection::Alignment, location)) =
            path.split_last()
        {
            return self.alignment_of(&actual, location, value_type);
        }
        let at = match self.point {
            Some(point) => point,
            None => self
                .storage
                .block_point(self.block, self.up_to)
                .map_err(crate::Unbound::Refused)?,
        };
        let leaf = indexed_place(self.storage, self.references, self.tables, actual, path, at)?;
        self.observation(&leaf, value_type)
    }

    fn field_alternatives(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: ScalarType,
    ) -> Result<GoalValues, crate::Unbound> {
        if version != semantic_vocabulary::ContentPlaceVersion::Current {
            return Err(crate::Unbound::Refused(self.storage.foreign(
                self.concerns,
                "a data predicate has no invocation-entry contents",
            )));
        }
        self.observation_alternatives(&self.beneath(root, path)?, scalar_type)
    }

    fn structural_read_alternatives(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[semantic_vocabulary::ScalarReadProjection],
        value_type: ScalarType,
    ) -> Result<GoalValues, crate::Unbound> {
        if version != semantic_vocabulary::ContentPlaceVersion::Current {
            return Err(crate::Unbound::Refused(self.storage.foreign(
                self.concerns,
                "a data predicate has no invocation-entry contents",
            )));
        }
        let actual = self.beneath(root, &[])?;
        if let Some((semantic_vocabulary::ScalarReadProjection::Alignment, location)) =
            path.split_last()
        {
            return self
                .alignment_of(&actual, location, value_type)
                .map(GoalValues::single);
        }
        let at = match self.point {
            Some(point) => point,
            None => self
                .storage
                .block_point(self.block, self.up_to)
                .map_err(crate::Unbound::Refused)?,
        };
        let leaf = indexed_place(self.storage, self.references, self.tables, actual, path, at)?;
        self.observation_alternatives(&leaf, value_type)
    }

    fn extent(
        &mut self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: semantic_vocabulary::IntegerType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        self.extent_of(&self.beneath(root, path)?, scalar_type)
    }

    fn byte_predicate(
        &mut self,
        predicate: semantic_vocabulary::ByteSequencePredicate,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
    ) -> Result<ScalarTerm, crate::Unbound> {
        let actual = self.beneath(root, path)?;
        self.byte_predicate_of(predicate, &actual)
    }

    fn byte_contents(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[semantic_vocabulary::ScalarReadProjection],
    ) -> Result<semantic_vocabulary::ByteContentsClauseValue, crate::Unbound> {
        if version != semantic_vocabulary::ContentPlaceVersion::Current {
            return Err(crate::Unbound::Refused(self.storage.foreign(
                self.concerns,
                "a data predicate has no invocation-entry contents",
            )));
        }
        let base = self.beneath(root, &[])?;
        let actual = if path.is_empty() {
            base
        } else {
            let at = match self.point {
                Some(point) => point,
                None => self
                    .storage
                    .block_point(self.block, self.up_to)
                    .map_err(crate::Unbound::Refused)?,
            };
            indexed_place(self.storage, self.references, self.tables, base, path, at)?
        };
        self.byte_contents_of(&actual)
    }

    fn case(
        &mut self,
        _version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        case: StructuralCaseId,
    ) -> Result<crate::CaseAnswer, crate::Unbound> {
        let sum = self.beneath(root, path)?;
        self.case_of(&sum, case)
    }
}

/// Records the places a data type's `requires` clause reads beneath the
/// value it is about, and changes nothing: a field stays the term it was.
/// A case test is recorded as its sum's place and left unstated, so that the
/// substitution follows every part of the connective around it.
pub(in crate::storage::places) struct Named<'s> {
    pub(in crate::storage::places) machine: MachineId,
    pub(in crate::storage::places) concerns: Construct,
    pub(in crate::storage::places) place: &'s Lineage,
    pub(in crate::storage::places) found: Vec<Lineage>,
}

impl Named<'_> {
    fn foreign(&self, detail: &str) -> crate::Unbound {
        crate::Unbound::Refused(refusal(
            RefusalReason::ForeignIdentity,
            self.machine,
            self.concerns,
            detail,
        ))
    }

    pub(in crate::storage::places) fn beneath(
        &mut self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
    ) -> Result<(), crate::Unbound> {
        if Some(root) != terminal_check_tables::program::self_place() {
            return Err(self.foreign("a data clause names storage other than its own value"));
        }
        self.found.push(extended(self.place.clone(), path)?);
        Ok(())
    }
}

impl crate::Bindings for Named<'_> {
    type Error = crate::Unbound;
    fn validate_float_meaning_source(&mut self, _: &ScalarTerm) -> Result<(), Self::Error> {
        Ok(())
    }

    /// An input the clause names is no storage beneath the value; the
    /// reading that binds the clause decides whether it may name it
    /// (`clause_input`).
    fn value(
        &mut self,
        value: ValueId,
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        Ok(ScalarTerm::value(value, scalar_type))
    }

    fn field(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        if version != semantic_vocabulary::ContentPlaceVersion::Current {
            return Err(self.foreign("a data predicate has no invocation-entry contents"));
        }
        self.beneath(root, path)?;
        match scalar_type {
            ScalarType::Integer(scalar_type) => Ok(ScalarTerm::IntegerField {
                version,
                root,
                path: path.to_vec(),
                scalar_type,
            }),
            ScalarType::BooleanBits(width) => Ok(ScalarTerm::BooleanField {
                version,
                root,
                path: path.to_vec(),
                width,
            }),
            ScalarType::IeeeFloat(format) => Ok(ScalarTerm::IeeeFloatField {
                version,
                root,
                path: path.to_vec(),
                format,
            }),
            ScalarType::UnsizedBoolean | ScalarType::Callable(_) => {
                Err(self.foreign("a non-storable scalar is not a mathematical field term"))
            }
        }
    }

    fn structural_read(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[semantic_vocabulary::ScalarReadProjection],
        value_type: ScalarType,
    ) -> Result<ScalarTerm, Self::Error> {
        if version != semantic_vocabulary::ContentPlaceVersion::Current {
            return Err(self.foreign("a data predicate has no invocation-entry contents"));
        }
        let mut prefix = Vec::with_capacity(path.len());
        for step in path {
            match step {
                semantic_vocabulary::ScalarReadProjection::Static(segment) => {
                    prefix.push(*segment);
                }
                semantic_vocabulary::ScalarReadProjection::Referent => {
                    prefix.push(CanonicalStructuralPathSegment::Referent);
                }
                semantic_vocabulary::ScalarReadProjection::Extent
                | semantic_vocabulary::ScalarReadProjection::Alignment
                | semantic_vocabulary::ScalarReadProjection::Index(_) => break,
            }
        }
        self.beneath(root, &prefix)?;
        Ok(ScalarTerm::StructuralRead {
            version,
            root,
            path: path.to_vec(),
            scalar_type: value_type,
        })
    }

    fn extent(
        &mut self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: semantic_vocabulary::IntegerType,
    ) -> Result<ScalarTerm, Self::Error> {
        self.beneath(root, path)?;
        Ok(ScalarTerm::ViewExtent {
            root,
            path: path.to_vec(),
            scalar_type,
        })
    }

    fn byte_predicate(
        &mut self,
        predicate: semantic_vocabulary::ByteSequencePredicate,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
    ) -> Result<ScalarTerm, Self::Error> {
        self.beneath(root, path)?;
        Ok(ScalarTerm::byte_sequence_predicate(
            predicate,
            root,
            path.to_vec(),
        ))
    }

    fn byte_contents(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[semantic_vocabulary::ScalarReadProjection],
    ) -> Result<semantic_vocabulary::ByteContentsClauseValue, Self::Error> {
        if let Some(fixed) = super::fixed_read_segments(path) {
            self.beneath(root, &fixed)?;
        } else {
            self.beneath(root, &[])?;
        }
        Ok(semantic_vocabulary::ByteContentsClauseValue::Observation {
            version,
            root,
            path: path.to_vec(),
        })
    }

    fn case(
        &mut self,
        _version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        _: StructuralCaseId,
    ) -> Result<crate::CaseAnswer, crate::Unbound> {
        self.beneath(root, path)?;
        Err(crate::Unbound::Unproved(
            "a case test is recorded, not decided",
        ))
    }
}

/// The names of a data type's `requires` clause as one read observes them:
/// the leaf it read is its fresh result, and every other field is nothing
/// the read can speak for ("other fields and unselected cases provide no
/// premise"). A case test is what the walk establishes at the read, of the
/// place the read observes the value through (`selected`).
pub(in crate::storage::places) struct Observed<'s, 'a> {
    pub(in crate::storage::places) held: Held<'s, 'a>,
    /// The place of the clause's type on the observed path, when the type
    /// lies at or beneath the observed storage's root.
    pub(in crate::storage::places) selected: Option<&'s Lineage>,
    pub(in crate::storage::places) leaf: &'s Lineage, // Exact scalar leaf read by the operation; only matching fields bind to `result`.
    pub(in crate::storage::places) result: ScalarTerm, // Fresh SSA term produced by the scalar read.
    pub(in crate::storage::places) scalar_type: ScalarType,
}

impl crate::Bindings for Observed<'_, '_> {
    type Error = crate::Unbound;
    fn validate_float_meaning_source(&mut self, source: &ScalarTerm) -> Result<(), Self::Error> {
        self.held.validate_float_meaning_source(source)
    }

    fn whole_input(&mut self, _root: PlaceId) -> Result<PlaceId, Self::Error> {
        Err(crate::Unbound::Unproved(
            "a scalar read provides no whole-value identity premise",
        ))
    }

    fn projected_identity(
        &mut self,
        _subject: &semantic_vocabulary::ProjectedClauseInput,
    ) -> Result<semantic_vocabulary::ProjectedClauseInput, Self::Error> {
        Err(crate::Unbound::Unproved(
            "a scalar read provides no projected identity premise",
        ))
    }

    fn value(
        &mut self,
        id: ValueId,
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        self.held.value(id, scalar_type)
    }

    fn field(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        if version != semantic_vocabulary::ContentPlaceVersion::Current {
            return Err(crate::Unbound::Refused(self.held.storage.foreign(
                self.held.concerns,
                "a data predicate has no invocation-entry contents",
            )));
        }
        if self.held.beneath(root, path)? != *self.leaf {
            return Err(crate::Unbound::Unproved(
                "a field other than the one read provides no premise",
            ));
        }
        if scalar_type != self.scalar_type {
            return Err(crate::Unbound::Refused(self.held.storage.foreign(
                self.held.concerns,
                "a read has another type than its clause term",
            )));
        }
        Ok(self.result.clone())
    }

    fn structural_read(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[semantic_vocabulary::ScalarReadProjection],
        value_type: ScalarType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        self.held.beneath(root, &[])?;
        let Some(fixed) = super::fixed_read_segments(path) else {
            return Err(crate::Unbound::Unproved(
                "a scalar read provides no non-fixed structural projection premise",
            ));
        };
        crate::Bindings::field(self, version, root, &fixed, value_type)
    }

    fn extent(
        &mut self,
        _root: PlaceId,
        _path: &[CanonicalStructuralPathSegment],
        _scalar_type: semantic_vocabulary::IntegerType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        Err(crate::Unbound::Unproved(
            "a scalar read provides no descriptor extent premise",
        ))
    }

    fn byte_predicate(
        &mut self,
        _predicate: semantic_vocabulary::ByteSequencePredicate,
        _root: PlaceId,
        _path: &[CanonicalStructuralPathSegment],
    ) -> Result<ScalarTerm, crate::Unbound> {
        Err(crate::Unbound::Unproved(
            "a scalar read provides no byte predicate premise",
        ))
    }

    fn case(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        case: StructuralCaseId,
    ) -> Result<crate::CaseAnswer, crate::Unbound> {
        let place = self.selected.ok_or(crate::Unbound::Unproved(
            "the clause tests a case of a value above the storage the read observes",
        ))?;
        self.held.at_place(place).case(version, root, path, case)
    }
}

#[cfg(test)]
mod tests {
    use terminal_check_tables::obligations::ObligationKind;

    fn judge(source: &str) -> Vec<crate::RouteVerdict> {
        crate::test_pipeline::judge_compilation_source(source, None)
    }

    #[test]
    fn standing_data_alignment_invariants_are_checked_on_construction_mutation_and_sibling_reads() {
        let construct_local = r#"
            public data Aligned<'s> requires align_of(self.cell) >= 4u64 {
                cell: @'s u64;
            }
            public machine make() -> u64 {
                let x: u64 = 7u64;
                let a: Aligned = Aligned { cell: @x };
                align_of(a.cell)
            }
        "#;
        let local_verdict = judge(construct_local);
        assert!(
            local_verdict
                .iter()
                .all(|verdict| matches!(verdict, crate::RouteVerdict::Accepted(_))),
            "fresh u64 local should satisfy align_of >= 4 on construction: {local_verdict:?}"
        );

        let construct_parameter = r#"
            public data Aligned<'s> requires align_of(self.cell) >= 4u64 {
                cell: @'s u64;
            }
            public machine wrap<'s>(other: @'s u64) -> Aligned<'s>
            REQ {
                Aligned { cell: other }
            }
        "#;
        let param_ok =
            judge(&construct_parameter.replace("REQ", "requires align_of(other) >= 4u64"));
        assert!(
            param_ok
                .iter()
                .all(|verdict| matches!(verdict, crate::RouteVerdict::Accepted(_))),
            "parameter with matching alignment requirement should construct Aligned: {param_ok:?}"
        );
        let param_bad = judge(&construct_parameter.replace("REQ", ""));
        assert!(
            param_bad.iter().any(|verdict| matches!(
                verdict,
                crate::RouteVerdict::Rejected { unproved, .. }
                    if unproved
                        .iter()
                        .any(|row| matches!(row.kind, ObligationKind::DataDomain { .. }))
            )),
            "unguarded parameter must reject at DataDomain on construction: {param_bad:?}"
        );

        let mutate_ref = r#"
            public data Aligned<'s> requires align_of(self.cell) >= 4u64 {
                cell: @'s u64;
            }
            public machine rebind<'s>(a: @mutable Aligned<'s>, other: @'s u64)
            REQ {
                a.cell = other;
            }
        "#;
        let mutate_ok = judge(&mutate_ref.replace("REQ", "requires align_of(other) >= 4u64"));
        assert!(
            mutate_ok
                .iter()
                .all(|verdict| matches!(verdict, crate::RouteVerdict::Accepted(_))),
            "rebinding a.cell to an aligned parameter must accept: {mutate_ok:?}"
        );
        let mutate_bad = judge(&mutate_ref.replace("REQ", ""));
        assert!(
            mutate_bad.iter().any(|verdict| matches!(
                verdict,
                crate::RouteVerdict::Rejected { unproved, .. }
                    if unproved
                        .iter()
                        .any(|row| matches!(row.kind, ObligationKind::DataDomain { .. }))
            )),
            "rebinding a.cell without alignment proof must reject at DataDomain: {mutate_bad:?}"
        );

        let sibling_write_and_read = r#"
            public data AlignedCount<'s> requires align_of(self.cell) >= 4u64, self.count > 0u64 {
                cell: @'s u64;
                count: u64;
            }
            public machine bump<'s>(a: @mutable AlignedCount<'s>) -> u64
            ensures result > 0u64 {
                a.count = NEXT;
                a.count
            }
        "#;
        let sibling_ok = judge(&sibling_write_and_read.replace("NEXT", "2u64"));
        assert!(
            sibling_ok
                .iter()
                .all(|verdict| matches!(verdict, crate::RouteVerdict::Accepted(_))),
            "writing a valid sibling field and reading it back must accept: {sibling_ok:?}"
        );
        let sibling_bad = judge(&sibling_write_and_read.replace("NEXT", "0u64"));
        assert!(
            sibling_bad.iter().any(|verdict| matches!(
                verdict,
                crate::RouteVerdict::Rejected { unproved, .. }
                    if unproved
                        .iter()
                        .any(|row| matches!(row.kind, ObligationKind::DataDomain { .. }))
            )),
            "violating the sibling count invariant must reject at DataDomain: {sibling_bad:?}"
        );
    }

    fn judge_with_byte_observation(source: &str) -> Vec<crate::RouteVerdict> {
        crate::test_pipeline::judge_compilation_with_byte_observation(source)
    }

    #[test]
    fn scalar_read_from_data_with_view_extent_and_byte_predicate_requires_keeps_scalar_conjunct() {
        let with_extent = r#"
            public data Packet<'a>
            requires self.bytes.length > 0u64 && self.count > 0u64 {
                bytes: @'a [u8];
                count: u64;
            }
            public machine read_count<'a>(p: @Packet<'a>) -> u64
            ensures result > BOUND {
                p.count
            }
        "#;
        let with_predicate = r#"
            public data TextPacket<'a>
            requires |byte_observation|::ascii_only(self.bytes) && self.count > 0u64 {
                bytes: @'a [u8];
                count: u64;
            }
            public machine read_count<'a>(p: @TextPacket<'a>) -> u64
            ensures result > BOUND {
                p.count
            }
        "#;
        for (label, template, run_judge) in [
            (
                "extent",
                with_extent,
                judge as fn(&str) -> Vec<crate::RouteVerdict>,
            ),
            (
                "byte_predicate",
                with_predicate,
                judge_with_byte_observation as fn(&str) -> Vec<crate::RouteVerdict>,
            ),
        ] {
            let positive = run_judge(&template.replace("BOUND", "0u64"));
            assert!(
                positive
                    .iter()
                    .all(|verdict| matches!(verdict, crate::RouteVerdict::Accepted(_))),
                "{label} positive must learn scalar conjunct instead of refusing Unsupported: {positive:?}"
            );
            let negative = run_judge(&template.replace("BOUND", "1u64"));
            assert!(
                negative.iter().any(|verdict| matches!(
                    verdict,
                    crate::RouteVerdict::Rejected { unproved, .. }
                        if unproved
                            .iter()
                            .any(|row| matches!(row.kind, ObligationKind::NormalGuarantee { .. }))
                )),
                "{label} negative must reject at NormalGuarantee: {negative:?}"
            );
        }
    }
}
