use super::super::*;

/// See `Storage::at_entry`.
pub(crate) struct AtEntry<'s, 'a> {
    pub(in crate::storage::places) storage: &'s Storage<'a>,
    pub(in crate::storage::places) references: &'s mut DescriptorAnalysis<'a>,
    pub(in crate::storage::places) tables: &'s MachineTables,
    /// See `Storage::at_entry_over_shared_inputs`.
    pub(in crate::storage::places) over_shared_inputs: bool,
}

impl AtEntry<'_, '_> {
    pub(in crate::storage::places) fn observation(
        &self,
        leaf: Lineage,
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        let storage = self.storage;
        let concerns = Construct::Machine;
        let kind = storage
            .root_kind(leaf.root, concerns)
            .map_err(crate::Unbound::Refused)?;
        if !matches!(kind, StructuralPlaceKind::Parameter { .. }) {
            return Err(crate::Unbound::Unsupported(
                "an entry clause names storage that is no formal",
            ));
        }
        if !matches!(
            storage
                .shape(&leaf, concerns)
                .map_err(crate::Unbound::Refused)?,
            Shape::Scalar(_)
        ) {
            return Err(crate::Unbound::Unsupported(
                "an entry clause names storage that is no scalar field",
            ));
        }
        let held = storage
            .interned(self.tables, &leaf, concerns)
            .map_err(crate::Unbound::Refused)?
            .and_then(|place| storage.boundaries.entry.get(index(place.get())).copied())
            .flatten()
            .ok_or(crate::Unbound::Unproved(
                "no operation names the field, so its entry content has no value identity",
            ))?;
        let held_type = self
            .tables
            .values
            .checked(held, storage.machine, concerns)
            .map_err(crate::Unbound::Refused)?
            .scalar_type;
        if held_type != scalar_type {
            return Err(crate::Unbound::Unsupported(
                "a formal's field holds a value of another type than its clause term",
            ));
        }
        Ok(ScalarTerm::value(held, scalar_type))
    }
}

impl crate::Bindings for AtEntry<'_, '_> {
    type Error = crate::Unbound;
    fn whole_input(&mut self, root: PlaceId) -> Result<PlaceId, Self::Error> {
        self.input_place(root, &[]).map(|place| place.root)
    }

    /// Entry propositions can name only projections whose scalar sources
    /// belong to this machine. Rejoin them at the same owner as call imports.
    fn validate_float_meaning_source(&mut self, source: &ScalarTerm) -> Result<(), Self::Error> {
        self.storage.validate_float_meaning_source(source)
    }
    fn value(
        &mut self,
        id: ValueId,
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        Ok(ScalarTerm::value(id, scalar_type))
    }

    fn field(
        &mut self,
        _: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        self.observation(self.input_place(root, path)?, scalar_type)
    }

    fn structural_read(
        &mut self,
        root: PlaceId,
        path: &[semantic_vocabulary::ScalarReadProjection],
        ty: ScalarType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        let input = self.input_place(root, &[])?;
        if let Some((semantic_vocabulary::ScalarReadProjection::Alignment, location)) =
            path.split_last()
        {
            return self
                .storage
                .bind_alignment(self.tables, &input, location, ty);
        }
        let actual = match indexed_place(
            self.storage,
            self.references,
            self.tables,
            input.clone(),
            path,
            ProgramPoint::BlockEntry(self.storage.lowered.entry),
        ) {
            Ok(actual) => actual,
            Err(error @ crate::Unbound::Unproved(_)) => {
                return self
                    .storage
                    .entry_read(self.tables, &input, path, ty, EntryContents::Unwritten)
                    .ok_or(error);
            }
            Err(error) => return Err(error),
        };
        let captured = self
            .storage
            .interned(self.tables, &actual, Construct::Machine)
            .map_err(crate::Unbound::Refused)?
            .is_some();
        if captured && !self.over_shared_inputs {
            return self.observation(actual, ty);
        }
        // A computed selector can resolve to a fixed field even when the body
        // never loads it. A shared input keeps that field's value throughout
        // the invocation, the same observation as a literal field clause.
        if !captured
            && terminal_psi::StructuralParameterDeclaration::find_by_place(
                &self.storage.lowered.structural_parameters,
                root,
            )
            .is_some_and(|formal| formal.access == StructuralAccess::SharedBorrow)
            && actual.root == input.root
            && !actual.segments.contains(&Segment::Referent)
            && let Some(fixed) = actual
                .segments
                .iter()
                .map(super::call_observations::canonical_segment)
                .collect::<Option<Vec<_>>>()
            && matches!(self.storage.shape(&actual, Construct::Machine)
                .map_err(crate::Unbound::Refused)?, Shape::Scalar(declared) if declared == ty)
        {
            return Ok(match ty {
                ScalarType::Integer(integer) => {
                    ScalarTerm::integer_field_path(root, fixed, integer)
                }
                ScalarType::Boolean => ScalarTerm::boolean_field_path(root, fixed),
                ScalarType::IeeeFloat(format) => {
                    ScalarTerm::ieee_float_field_path(root, fixed, format)
                }
                ScalarType::Callable(_) => {
                    return Err(crate::Unbound::Unsupported(
                        "a callable value has no scalar field observation",
                    ));
                }
            });
        }
        // A cell no operation captures still names the input's entry
        // contents, with its selectors stated over this machine's values,
        // the form a call gives the same cell (`AtCall::structural_read`).
        match self
            .storage
            .entry_read(self.tables, &input, path, ty, EntryContents::Unwritten)
        {
            Some(read) => Ok(read),
            None if captured => self.observation(actual, ty),
            None => Err(crate::Unbound::Unproved(
                "no operation captures this indexed input at entry",
            )),
        }
    }

    fn extent(
        &mut self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: semantic_vocabulary::IntegerType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        let mut leaf = extended(
            Lineage {
                root,
                segments: Vec::new(),
            },
            path,
        )?;
        leaf.segments.push(Segment::Extent);
        self.observation(leaf, ScalarType::Integer(scalar_type))
    }

    /// The machine's own shared input view keeps its entry bytes, so the
    /// predicate of them stays the term over that input.
    fn byte_predicate(
        &mut self,
        predicate: semantic_vocabulary::ByteSequencePredicate,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
    ) -> Result<ScalarTerm, crate::Unbound> {
        self.input_place(root, path)?;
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
        case: StructuralCaseId,
    ) -> Result<crate::CaseAnswer, crate::Unbound> {
        // An entry clause tests the case the place's entry names stand for:
        // `outcome in Outcome::Good` assumes that name true, and
        // `(outcome in Outcome::Good) || flag` a disjunction over it.
        let place = extended(
            Lineage {
                root,
                segments: Vec::new(),
            },
            path,
        )?;
        self.storage
            .interned(self.tables, &place, Construct::Machine)
            .map_err(crate::Unbound::Refused)?
            .and_then(|exact| case_name(&self.storage.boundaries.entry_cases, exact, case))
            .map(crate::CaseAnswer::Named)
            .ok_or(crate::Unbound::Unsupported(
                "an entry clause tests the case of storage that has no entry name",
            ))
    }
}

impl<'a> InputPlaces<'a> for AtEntry<'_, 'a> {
    fn references(&mut self) -> &mut DescriptorAnalysis<'a> {
        self.references
    }

    fn input_place(
        &self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
    ) -> Result<Lineage, crate::Unbound> {
        // An entry condition names the supplied value symbolically. Only an
        // executable observation needs read permission from this formal.
        terminal_psi::StructuralParameterDeclaration::find_by_place(
            &self.storage.lowered.structural_parameters,
            root,
        )
        .ok_or(crate::Unbound::Unsupported(
            "a clause names storage that is no input",
        ))?;
        extended(
            Lineage {
                root,
                segments: Vec::new(),
            },
            path,
        )
    }
}
