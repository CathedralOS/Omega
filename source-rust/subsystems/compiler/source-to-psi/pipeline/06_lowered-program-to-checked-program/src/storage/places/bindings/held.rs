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
    pub(in crate::storage::places) point: Option<ProgramPoint>,
    pub(in crate::storage::places) storage: &'s Storage<'a>,
    pub(in crate::storage::places) references: &'s mut DescriptorAnalysis<'a>,
    pub(in crate::storage::places) tables: &'s MachineTables,
    pub(in crate::storage::places) place: &'s Lineage,
    pub(in crate::storage::places) block: BlockId,
    pub(in crate::storage::places) up_to: usize,
    pub(in crate::storage::places) concerns: Construct,
    pub(in crate::storage::places) recast_bounds: Option<Vec<Proposition>>,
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
            return Err(crate::Unbound::Unsupported(
                "a data clause names storage other than its own value",
            ));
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
                None => Some(storage.boundaries.entry_cases.as_slice()),
                Some(call) => storage
                    .boundaries
                    .call_cases
                    .get(index(call.get()))
                    .map(Vec::as_slice),
            };
            names
                .and_then(|names| case_name(names, place, case))
                .map(CaseAnswer::Named)
        };
        match read(None, true)? {
            Reached::Case(selected) => return Ok(Some(CaseAnswer::Holds(selected == case))),
            Reached::NamedCase { place, after } => return Ok(named(place, after)),
            _ => {}
        }

        let Shape::Typed(sum_type) = storage.shape(sum, concerns)? else {
            return Ok(None);
        };
        let StructuralTypeShape::Sum { cases } = &storage.declaration(sum_type, concerns)?.shape
        else {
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
                // A case decision refines a boundary observation. When paths
                // disagree on that refinement, their unchanged boundary can
                // still identify the Boolean. Writes stay on the reaching walk.
                return Ok(match read(None, false)? {
                    Reached::NamedCase { place, after } => named(place, after),
                    _ => None,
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
        let storage = self.storage;
        if !matches!(
            storage
                .shape(leaf, self.concerns)
                .map_err(crate::Unbound::Refused)?,
            Shape::Scalar(declared) if declared == scalar_type
        ) {
            return Err(crate::Unbound::Unsupported(
                "a clause names storage with another scalar type",
            ));
        }
        let mut budget = storage.snapshot_budget();
        budget.used = self.point;
        let reached = storage
            .reaching(
                self.references,
                self.tables,
                Asked::Contents(leaf),
                (self.block, self.up_to),
                &mut budget,
                self.concerns,
            )
            .map_err(crate::Unbound::Refused)?;
        if let Reached::Extent(producer) = reached {
            let block = storage.block(self.block).map_err(crate::Unbound::Refused)?;
            let point = self
                .up_to
                .min(block.operations.len())
                .checked_sub(1)
                .map_or(ProgramPoint::BlockEntry(self.block), |previous| {
                    ProgramPoint::AfterOperation(block.operations[previous].id)
                });
            return storage
                .extent_contents(
                    self.references,
                    self.tables,
                    producer,
                    point,
                    scalar_type,
                    &budget,
                )
                .map_err(crate::Unbound::Refused)?
                .ok_or(crate::Unbound::Unproved(
                    "the descriptor's extent has no current endpoint correspondence",
                ));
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
                        crate::Unbound::Unsupported(
                            "cross-carrier storage view has inconsistent scalar semantics",
                        )
                    })?
                    .ok_or(crate::Unbound::Unsupported(
                        "cross-carrier storage view has no range guard",
                    ))?
                    .kernel_proposition()
                    .map_err(|_| {
                        crate::Unbound::Unsupported(
                            "cross-carrier storage view has no canonical range guard",
                        )
                    })?;
                if !bounds.contains(&goal) {
                    bounds.push(goal);
                }
                return Ok(cast);
            }
            if held_type == ScalarType::Boolean
                && matches!(
                    terminal_semantics::ScalarRepresentationViewPair::classify(
                        scalar_type,
                        ScalarType::Boolean,
                    ),
                    Some(terminal_semantics::ScalarRepresentationViewPair::ByteBoolean { .. })
                )
            {
                return Err(crate::Unbound::Unproved(
                    "the clause's observation holds a boolean written through a byte view",
                ));
            }
            return Err(crate::Unbound::Unsupported(
                "a clause's observation holds a value of another type than its term",
            ));
        }
        Ok(held)
    }

    /// A returned worker slice keeps its supplied bounds across private calls.
    /// Each incoming owner must lead to the same length; an open input or a
    /// recursive arrival needs its own contract.
    pub(in crate::storage::places) fn returned_byte_view_extent(
        &mut self,
        place: &Lineage,
    ) -> Option<u64> {
        use terminal_semantics::descriptor_results::DescriptorSourceOrigin;
        let storage = self.storage;
        let formed = storage.formed?;
        let calls = formed.private_call_sites?;
        let at = storage.descriptor_position((self.block, self.up_to))?;
        let origins = self.references.symbolic_source_origins(
            storage.machine,
            at,
            &place.descriptor_location()?,
        )?;
        if origins.is_empty()
            || !origins
                .iter()
                .any(|origin| matches!(origin, DescriptorSourceOrigin::OwnerBacking(_)))
        {
            return None;
        }
        let mut caller_references = calls.caller_borrowed_storage(formed, storage.machine)?;
        let mut work = vec![(storage.machine, Some(origins))];
        let mut expanding = arena::IdSet::new();
        let mut visited = std::collections::BTreeSet::new();
        let mut length = None;
        while let Some((machine, origins)) = work.pop() {
            let Some(origins) = origins else {
                expanding.remove(machine);
                continue;
            };
            if !expanding.insert(machine) {
                return None;
            }
            work.push((machine, None));
            let body = storage.module.machine(machine)?;
            for origin in origins {
                if !visited.insert((machine, origin.clone())) {
                    continue;
                }
                if let Some(found) = caller_references.fixed_byte_view_extent(machine, &origin) {
                    if length.replace(found).is_some_and(|prior| prior != found) {
                        return None;
                    }
                    continue;
                }
                terminal_semantics::incoming_view_occurrence(
                    storage.module,
                    body,
                    std::slice::from_ref(&origin),
                )
                .ok()?;
                calls.for_each_private_arrival(
                    storage.module,
                    machine,
                    |caller, position, owner| {
                        let actuals = caller_references
                            .substitute_call_source_at(caller, position, owner, &origin)?;
                        if actuals.is_empty() {
                            return None;
                        }
                        work.push((caller, Some(actuals)));
                        Some(())
                    },
                )?;
            }
        }
        length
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
                return Err(crate::Unbound::Unsupported(
                    "an array view extent that is not a u64",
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
        let observed = self.observation(&leaf, ScalarType::Integer(scalar_type));
        if !matches!(
            &observed,
            Ok(ScalarTerm::Value { .. }) | Err(crate::Unbound::Unproved(_))
        ) || ScalarType::Integer(scalar_type) != views::byte_views::count_type()
        {
            return observed;
        }
        let Some(length) = self.returned_byte_view_extent(place) else {
            return observed;
        };
        ScalarTerm::integer(
            scalar_type,
            semantic_vocabulary::IntegerValue::Unsigned(u128::from(length)),
        )
        .map_err(|error| {
            crate::Unbound::Refused(self.storage.foreign(
                self.concerns,
                &format!("invalid returned byte view extent: {error:?}"),
            ))
        })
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
        _ => Err(crate::Unbound::Unsupported(
            "a data clause names a value that is no field of its own value",
        )),
    }
}

impl crate::Bindings for Held<'_, '_> {
    type Error = crate::Unbound;
    fn value(
        &mut self,
        value: ValueId,
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        clause_input(self.tables, value, scalar_type)
    }

    fn field(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        if version != semantic_vocabulary::ContentPlaceVersion::Current {
            return Err(crate::Unbound::Unsupported(
                "a data predicate has no invocation-entry contents",
            ));
        }
        self.observation(&self.beneath(root, path)?, scalar_type)
    }

    fn field_alternatives(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: ScalarType,
    ) -> Result<Vec<ScalarTerm>, crate::Unbound> {
        if version != semantic_vocabulary::ContentPlaceVersion::Current {
            return Err(crate::Unbound::Unsupported(
                "a data predicate has no invocation-entry contents",
            ));
        }
        self.observation_alternatives(&self.beneath(root, path)?, scalar_type)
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
        // Membership selects a debt, never its proof. Only the existing byte
        // source judgment may supply a fact about these actual contents.
        let actual = self.beneath(root, path)?;
        self.storage.byte_source_at(
            self.references,
            self.tables,
            predicate,
            &actual,
            self.concerns,
            (self.block, self.up_to),
        )
    }

    fn case(
        &mut self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        case: StructuralCaseId,
    ) -> Result<crate::CaseAnswer, crate::Unbound> {
        let sum = self.beneath(root, path)?;
        self.case_at(&sum, case)
            .map_err(crate::Unbound::Refused)?
            .ok_or(crate::Unbound::Unproved(
                "nothing says which case the storage a contract clause tests holds here",
            ))
    }
}

/// Records the places a data type's `requires` clause reads beneath the
/// value it is about, and changes nothing: a field stays the term it was.
/// A case test is recorded as its sum's place and left unstated, so that the
/// substitution follows every part of the connective around it.
pub(in crate::storage::places) struct Named<'s> {
    pub(in crate::storage::places) place: &'s Lineage,
    pub(in crate::storage::places) found: Vec<Lineage>,
}

impl Named<'_> {
    pub(in crate::storage::places) fn beneath(
        &mut self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
    ) -> Result<(), crate::Unbound> {
        if Some(root) != terminal_check_tables::program::self_place() {
            return Err(crate::Unbound::Unsupported(
                "a data clause names storage other than its own value",
            ));
        }
        self.found.push(extended(self.place.clone(), path)?);
        Ok(())
    }
}

impl crate::Bindings for Named<'_> {
    type Error = crate::Unbound;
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
            return Err(crate::Unbound::Unsupported(
                "a data predicate has no invocation-entry contents",
            ));
        }
        self.beneath(root, path)?;
        match scalar_type {
            ScalarType::Integer(scalar_type) => Ok(ScalarTerm::IntegerField {
                version,
                root,
                path: path.to_vec(),
                scalar_type,
            }),
            ScalarType::Boolean => Ok(ScalarTerm::BooleanField {
                version,
                root,
                path: path.to_vec(),
            }),
            ScalarType::IeeeFloat(_) => Err(crate::Unbound::Unsupported(
                "a clause term outside the scalar subset",
            )),
            ScalarType::Callable(_) => Err(crate::Unbound::Unsupported(
                "an opaque callable value is not a mathematical clause term",
            )),
        }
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

    fn case(
        &mut self,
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
    pub(in crate::storage::places) leaf: &'s Lineage,
    pub(in crate::storage::places) result: ScalarTerm,
    pub(in crate::storage::places) scalar_type: ScalarType,
}

impl crate::Bindings for Observed<'_, '_> {
    type Error = crate::Unbound;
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
            return Err(crate::Unbound::Unsupported(
                "a data predicate has no invocation-entry contents",
            ));
        }
        if self.held.beneath(root, path)? != *self.leaf {
            return Err(crate::Unbound::Unproved(
                "a field other than the one read provides no premise",
            ));
        }
        if scalar_type != self.scalar_type {
            return Err(crate::Unbound::Unsupported(
                "a read has another type than its clause term",
            ));
        }
        Ok(self.result.clone())
    }

    fn case(
        &mut self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        case: StructuralCaseId,
    ) -> Result<crate::CaseAnswer, crate::Unbound> {
        let place = self.selected.ok_or(crate::Unbound::Unproved(
            "the clause tests a case of a value above the storage the read observes",
        ))?;
        self.held.at_place(place).case(root, path, case)
    }
}
