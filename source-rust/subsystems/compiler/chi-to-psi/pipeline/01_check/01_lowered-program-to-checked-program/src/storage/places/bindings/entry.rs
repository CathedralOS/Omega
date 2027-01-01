// Binds a machine's own entry `requires` clauses to its formal parameters, entry boundary snapshots, and symbolic shared-input reads.

use super::super::*;

impl Storage<'_> {
    /// The checked invocation snapshot and the symbolic input read identify
    /// the same initial array element. State that correspondence only within
    /// this goal. In particular a post-call name, a header snapshot or an
    /// executed read after a write cannot introduce such a premise.
    pub(crate) fn with_indexed_entry_names(
        &self,
        tables: &MachineTables,
        goal: Proposition,
    ) -> Proposition {
        let mut names = Vec::new();
        goal.visit_value_ids(|value| {
            if let Some(equation) = self.indexed_entry_name(tables, value) {
                names.push(equation);
            }
        });
        if names.is_empty() {
            return goal;
        }
        names.sort();
        names.dedup();
        let premise = if names.len() == 1 {
            names.pop().expect("one entry name")
        } else {
            Proposition::Conjunction(names)
        };
        Proposition::Implication {
            premise: Box::new(premise),
            conclusion: Box::new(goal),
        }
    }

    fn indexed_entry_name(&self, tables: &MachineTables, value: ValueId) -> Option<Proposition> {
        use semantic_vocabulary::{IntegerSign, IntegerValue};
        let row = tables.values.get(value)?;
        let ValueOrigin::StorageContent { place, after: None } = row.origin else {
            return None;
        };
        if self
            .boundaries
            .entry
            .get(index(place.get()))
            .copied()
            .flatten()?
            != value
            || !matches!(row.scalar_type, ScalarType::Integer(_))
        {
            return None;
        }
        let leaf = lineage(self.machine, &tables.places, place).ok()?;
        let [Segment::RuntimeIndex { selector }] = leaf.segments.as_slice() else {
            return None;
        };
        let input = tables.values.get(*selector)?;
        let ScalarType::Integer(integer) = input.scalar_type else {
            return None;
        };
        if !matches!(input.origin, ValueOrigin::MachineParameter { .. })
            || integer.sign() != IntegerSign::Unsigned
            || integer.is_address()
        {
            return None;
        }
        let owner = self.root_type(leaf.root, Construct::Machine).ok()?;
        let StructuralTypeShape::FixedArray {
            length: terminal_psi::ArrayExtent::Literal(length),
            ..
        } = self.declaration(owner, Construct::Machine).ok()?.shape
        else {
            return None;
        };
        let read = self.entry_read(
            tables,
            &leaf,
            &[],
            row.scalar_type,
            EntryContents::Unwritten,
        )?;
        // The read may be partial under a guard. Introduce no premise
        // unless an unconditional entry bound covers this exact selector.
        let bound =
            ScalarTerm::integer(integer, IntegerValue::Unsigned(u128::from(length))).ok()?;
        let within = Proposition::LessThan(ScalarTerm::value(*selector, input.scalar_type), bound);
        self.lowered.contract.requires.iter().any(|requirement| {
            requirement == &within || matches!(requirement, Proposition::Conjunction(parts) if parts.contains(&within))
        }).then(|| Proposition::Equal(ScalarTerm::value(value, row.scalar_type), read))
    }
}

/// See `Storage::at_entry`.
pub(crate) struct AtEntry<'s, 'a> {
    pub(in crate::storage::places) storage: &'s Storage<'a>,
    pub(in crate::storage::places) references: &'s mut DescriptorAnalysis<'a>,
    pub(in crate::storage::places) tables: &'s MachineTables,
    /// See `Storage::at_entry_over_shared_inputs`.
    pub(in crate::storage::places) over_shared_inputs: bool, // When true, keep shared-input indexed cells symbolic (`entry_read`) even if captured by an op.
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
            return Err(crate::Unbound::Refused(storage.foreign(
                concerns,
                "an entry clause names storage that is no formal",
            )));
        }
        if !matches!(
            storage
                .shape(&leaf, concerns)
                .map_err(crate::Unbound::Refused)?,
            Shape::Scalar(_)
        ) {
            return Err(crate::Unbound::Refused(storage.foreign(
                concerns,
                "an entry clause names storage that is no scalar field",
            )));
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
            return Err(crate::Unbound::Refused(storage.foreign(
                concerns,
                "a formal's field holds a value of another type than its clause term",
            )));
        }
        Ok(ScalarTerm::value(held, scalar_type))
    }
}

impl crate::Bindings for AtEntry<'_, '_> {
    type Error = crate::Unbound;
    fn whole_input(&mut self, root: PlaceId) -> Result<PlaceId, Self::Error> {
        self.input_place(root, &[]).map(|place| place.root)
    }

    fn projected_identity(
        &mut self,
        subject: &semantic_vocabulary::ProjectedClauseInput,
    ) -> Result<semantic_vocabulary::ProjectedClauseInput, Self::Error> {
        if let Some(fixed) = subject.static_subject() {
            return self.identity_input(&fixed).map(Into::into);
        }
        let root = self.whole_input(subject.root)?;
        Ok(semantic_vocabulary::ProjectedClauseInput {
            root,
            path: subject.path.clone(),
        })
    }

    fn identity_input(
        &mut self,
        subject: &semantic_vocabulary::StructuralCaseSubject,
    ) -> Result<semantic_vocabulary::StructuralCaseSubject, Self::Error> {
        self.input_place(subject.root(), subject.path())?;
        Ok(subject.clone())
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
        _: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[semantic_vocabulary::ScalarReadProjection],
        value_type: ScalarType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        let input = self.input_place(root, &[])?;
        if let Some((semantic_vocabulary::ScalarReadProjection::Alignment, location)) =
            path.split_last()
        {
            return self
                .storage
                .bind_alignment(self.tables, &input, location, value_type);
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
                    .entry_read(
                        self.tables,
                        &input,
                        path,
                        value_type,
                        EntryContents::Unwritten,
                    )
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
            return self.observation(actual, value_type);
        }
        // A cell no operation captures still names the input's entry
        // contents, with its selectors stated over this machine's values,
        // the form a call gives the same cell (`AtCall::structural_read`).
        match self.storage.entry_read(
            self.tables,
            &input,
            path,
            value_type,
            EntryContents::Unwritten,
        ) {
            Some(read) => Ok(read),
            None if captured => self.observation(actual, value_type),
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

    fn byte_contents(
        &mut self,
        _version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[semantic_vocabulary::ScalarReadProjection],
    ) -> Result<semantic_vocabulary::ByteContentsClauseValue, crate::Unbound> {
        let formal = terminal_psi::StructuralParameterDeclaration::find_by_place(
            &self.storage.lowered.structural_parameters,
            root,
        )
        .ok_or_else(|| {
            crate::Unbound::Refused(self.storage.foreign(
                Construct::Machine,
                "a clause names storage that is no input",
            ))
        })?;
        if formal.access == terminal_psi::StructuralAccess::WriteOnlyBorrow {
            return Err(crate::Unbound::Unproved(
                "a write-only parameter has no readable byte contents",
            ));
        }
        Ok(semantic_vocabulary::ByteContentsClauseValue::Observation {
            version: semantic_vocabulary::ContentPlaceVersion::Entry,
            root,
            path: path.to_vec(),
        })
    }

    fn case(
        &mut self,
        _version: semantic_vocabulary::ContentPlaceVersion,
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
            .ok_or(crate::Unbound::Unproved(
                "no operation names the sum, so its entry case has no value identity",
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
        .ok_or_else(|| {
            crate::Unbound::Refused(self.storage.foreign(
                Construct::Machine,
                "a clause names storage that is no input",
            ))
        })?;
        extended(
            Lineage {
                root,
                segments: Vec::new(),
            },
            path,
        )
    }
}
