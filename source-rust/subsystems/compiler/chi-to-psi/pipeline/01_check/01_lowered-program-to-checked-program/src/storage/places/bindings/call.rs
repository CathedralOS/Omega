// Binds callee `requires` clauses (`AtCall`) and logical theorem applications (`TheoremSubjects`) to caller storage observations at a call site or edge.

use super::super::*;
use super::canonical_segment;

/// See `Storage::at_call`.
pub(crate) struct AtCall<'s, 'a> {
    pub(in crate::storage::places) storage: &'s Storage<'a>,
    pub(in crate::storage::places) references: &'s mut DescriptorAnalysis<'a>,
    pub(in crate::storage::places) tables: &'s MachineTables,
    pub(in crate::storage::places) scalars: Vec<ValueId>, // Scalar actuals in the callee's scalar lane order.
    /// The record actuals, in the callee's structural lane order.
    pub(in crate::storage::places) places: Vec<Lineage>,
    pub(in crate::storage::places) callee_formals:
        &'s [terminal_psi::StructuralParameterDeclaration], // Callee structural parameters indexed by `formal.position`.
    pub(in crate::storage::places) extent_owner: Option<MachineId>, // Callee machine ID when resolving const-array/nominal call matches.
    /// The invocation whose checked nominal correspondence relates a
    /// const-generic record actual to the callee's own instance of that
    /// record type. Absent where no invocation supplies the inputs.
    pub(in crate::storage::places) site: Option<terminal_psi::CallSite>,
    pub(in crate::storage::places) block: BlockId, // Block containing the call or edge observation point.
    pub(in crate::storage::places) up_to: usize, // Operation prefix length before the call (or `block.operations.len()` on an edge).
    pub(in crate::storage::places) concerns: Construct,
}

/// A logical application's subjects, each read where its edge leaves.
pub(in crate::storage::places) struct TheoremSubjects<'t, 's, 'a> {
    pub(in crate::storage::places) subjects: &'t [ScalarTerm],
    /// Each sum subject's place in the contract, and the sum formal of this
    /// machine the application gives it.
    pub(in crate::storage::places) sums: &'t [(PlaceId, PlaceId)],
    pub(in crate::storage::places) held: AtCall<'s, 'a>,
}

impl TheoremSubjects<'_, '_, '_> {
    pub(in crate::storage::places) fn is_formal(&self, place: PlaceId) -> bool {
        self.held
            .callee_formals
            .iter()
            .any(|formal| formal.place == place)
    }

    /// The place at `path` beneath a sum this machine establishes, read in
    /// place as a record it establishes is.
    pub(in crate::storage::places) fn established(
        &self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
    ) -> Result<Lineage, crate::Unbound> {
        let storage = self.held.storage;
        let concerns = self.held.concerns;
        let base = Lineage {
            root,
            segments: Vec::new(),
        };
        let established = storage.projection_type(&base, concerns).ok_or_else(|| {
            crate::Unbound::Refused(storage.foreign(concerns, "logical sum subject has no type"))
        })?;
        storage.actual_projection(&base, established, path, concerns)
    }

    pub(in crate::storage::places) fn sum(&self, root: PlaceId) -> Result<PlaceId, crate::Unbound> {
        self.sums
            .iter()
            .find(|(subject, _)| *subject == root)
            .map(|&(_, actual)| actual)
            .ok_or_else(|| {
                crate::Unbound::Refused(self.held.storage.foreign(
                    self.held.concerns,
                    "a logical contract's clause observes storage",
                ))
            })
    }
}

impl crate::Bindings for TheoremSubjects<'_, '_, '_> {
    type Error = crate::Unbound;

    fn value(
        &mut self,
        id: ValueId,
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        let subject = usize::try_from(id.get() - 1)
            .ok()
            .and_then(|position| self.subjects.get(position))
            .filter(|subject| subject.scalar_type() == scalar_type)
            .ok_or_else(|| {
                crate::Unbound::Refused(self.held.storage.foreign(
                    self.held.concerns,
                    "logical clause names a subject the application does not supply",
                ))
            })?;
        match subject {
            ScalarTerm::IntegerField {
                version,
                root,
                path,
                ..
            }
            | ScalarTerm::BooleanField {
                version,
                root,
                path,
                ..
            }
            | ScalarTerm::IeeeFloatField {
                version,
                root,
                path,
                ..
            } if self
                .held
                .callee_formals
                .iter()
                .any(|formal| formal.place == *root) =>
            {
                crate::Bindings::field(&mut self.held, *version, *root, path, scalar_type)
            }
            // A record this machine establishes is read in place: its
            // contents reaching the edge are the subject's value.
            ScalarTerm::IntegerField { root, path, .. }
            | ScalarTerm::BooleanField { root, path, .. }
            | ScalarTerm::IeeeFloatField { root, path, .. } => {
                self.held.caller_scalar(*root, path, scalar_type)
            }
            other @ ScalarTerm::DeclarationApplication { .. }
            | other @ ScalarTerm::Application { .. }
            | other @ ScalarTerm::StructuralRead { .. }
            | other @ ScalarTerm::IeeeFloatLiteral(_)
            | other @ ScalarTerm::Value { .. }
            | other @ ScalarTerm::ViewExtent { .. }
            | other @ ScalarTerm::Boolean(_)
            | other @ ScalarTerm::BooleanNot { .. }
            | other @ ScalarTerm::BooleanEqual { .. }
            | other @ ScalarTerm::IntegerEqual { .. }
            | other @ ScalarTerm::IntegerLessThan { .. }
            | other @ ScalarTerm::IntegerLessOrEqual { .. }
            | other @ ScalarTerm::IntegerBitwiseAnd { .. }
            | other @ ScalarTerm::IntegerBitwiseNot { .. }
            | other @ ScalarTerm::IntegerWiden { .. }
            | other @ ScalarTerm::IntegerExactCast { .. }
            | other @ ScalarTerm::IntegerBitwiseOr { .. }
            | other @ ScalarTerm::IntegerBitwiseXor { .. }
            | other @ ScalarTerm::WrappingIntegerShiftLeft { .. }
            | other @ ScalarTerm::WrappingIntegerShiftRight { .. }
            | other @ ScalarTerm::ExactIntegerShiftLeft { .. }
            | other @ ScalarTerm::ExactIntegerShiftRight { .. }
            | other @ ScalarTerm::ExactIntegerAdd { .. }
            | other @ ScalarTerm::ExactIntegerSubtract { .. }
            | other @ ScalarTerm::ExactIntegerMultiply { .. }
            | other @ ScalarTerm::ExactIntegerDivide { .. }
            | other @ ScalarTerm::ExactIntegerRemainder { .. }
            | other @ ScalarTerm::WrappingIntegerDivide { .. }
            | other @ ScalarTerm::WrappingIntegerRemainder { .. }
            | other @ ScalarTerm::SaturatingIntegerDivide { .. }
            | other @ ScalarTerm::SaturatingIntegerRemainder { .. }
            | other @ ScalarTerm::Integer { .. }
            | other @ ScalarTerm::WrappingIntegerAdd { .. }
            | other @ ScalarTerm::SaturatingIntegerAdd { .. }
            | other @ ScalarTerm::WrappingIntegerSubtract { .. }
            | other @ ScalarTerm::SaturatingIntegerSubtract { .. }
            | other @ ScalarTerm::WrappingIntegerMultiply { .. }
            | other @ ScalarTerm::SaturatingIntegerMultiply { .. }
            | other @ ScalarTerm::ByteSequencePredicate { .. }
            | other @ ScalarTerm::WideInteger { .. }
            | other @ ScalarTerm::IeeeFloatBits { .. } => Ok(other.clone()),
        }
    }

    // A sum subject's case and payloads are those of the sum the application
    // gives it, held where the edge leaves: a formal's through the call-site
    // bindings, and an established sum's read in place.
    fn whole_input(&mut self, root: PlaceId) -> Result<PlaceId, crate::Unbound> {
        let actual = self.sum(root)?;
        if !self.is_formal(actual) {
            return Ok(actual);
        }
        crate::Bindings::whole_input(&mut self.held, actual)
    }

    fn field(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        let actual = self.sum(root)?;
        if self.is_formal(actual) {
            return crate::Bindings::field(&mut self.held, version, actual, path, scalar_type);
        }
        let place = self.established(actual, path)?;
        self.held.held_at(&place).observation(&place, scalar_type)
    }

    fn case(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        case: StructuralCaseId,
    ) -> Result<CaseAnswer, crate::Unbound> {
        let actual = self.sum(root).map_err(|_| {
            crate::Unbound::Refused(self.held.storage.foreign(
                self.held.concerns,
                "a logical contract's clause tests a case",
            ))
        })?;
        if self.is_formal(actual) {
            return crate::Bindings::case(&mut self.held, version, actual, path, case);
        }
        let place = self.established(actual, path)?;
        self.held
            .held_at(&place)
            .case_at(&place, case)
            .map_err(crate::Unbound::Refused)?
            .ok_or(crate::Unbound::Unproved(
                "nothing says which case the sum a theorem is applied to holds there",
            ))
    }
}

impl<'a> AtCall<'_, 'a> {
    /// Record the value at the actual call, before a later write could change
    /// the same cell. The storage checker supplies the value that reaches it.
    pub(crate) fn freeze_erased_terms(
        &mut self,
        terms: &mut Vec<(ValueId, ScalarTerm)>,
        needed: impl Fn(ValueId) -> bool,
    ) -> Result<(), crate::Unbound> {
        // Only immutable observations used by these clauses may enter their
        // substitution. An unused current-place term can never escape unbound.
        terms.retain(|(formal, _)| needed(*formal));
        for (_, term) in terms {
            let (root, path) = match &*term {
                ScalarTerm::IntegerField { root, path, .. }
                | ScalarTerm::BooleanField { root, path, .. }
                | ScalarTerm::IeeeFloatField { root, path, .. } => (*root, path),
                ScalarTerm::DeclarationApplication { .. }
                | ScalarTerm::Application { .. }
                | ScalarTerm::StructuralRead { .. }
                | ScalarTerm::IeeeFloatLiteral(_)
                | ScalarTerm::Value { .. }
                | ScalarTerm::ViewExtent { .. }
                | ScalarTerm::Boolean(_)
                | ScalarTerm::BooleanNot { .. }
                | ScalarTerm::BooleanEqual { .. }
                | ScalarTerm::IntegerEqual { .. }
                | ScalarTerm::IntegerLessThan { .. }
                | ScalarTerm::IntegerLessOrEqual { .. }
                | ScalarTerm::IntegerBitwiseAnd { .. }
                | ScalarTerm::IntegerBitwiseNot { .. }
                | ScalarTerm::IntegerWiden { .. }
                | ScalarTerm::IntegerExactCast { .. }
                | ScalarTerm::IntegerBitwiseOr { .. }
                | ScalarTerm::IntegerBitwiseXor { .. }
                | ScalarTerm::WrappingIntegerShiftLeft { .. }
                | ScalarTerm::WrappingIntegerShiftRight { .. }
                | ScalarTerm::ExactIntegerShiftLeft { .. }
                | ScalarTerm::ExactIntegerShiftRight { .. }
                | ScalarTerm::ExactIntegerAdd { .. }
                | ScalarTerm::ExactIntegerSubtract { .. }
                | ScalarTerm::ExactIntegerMultiply { .. }
                | ScalarTerm::ExactIntegerDivide { .. }
                | ScalarTerm::ExactIntegerRemainder { .. }
                | ScalarTerm::WrappingIntegerDivide { .. }
                | ScalarTerm::WrappingIntegerRemainder { .. }
                | ScalarTerm::SaturatingIntegerDivide { .. }
                | ScalarTerm::SaturatingIntegerRemainder { .. }
                | ScalarTerm::Integer { .. }
                | ScalarTerm::WrappingIntegerAdd { .. }
                | ScalarTerm::SaturatingIntegerAdd { .. }
                | ScalarTerm::WrappingIntegerSubtract { .. }
                | ScalarTerm::SaturatingIntegerSubtract { .. }
                | ScalarTerm::WrappingIntegerMultiply { .. }
                | ScalarTerm::SaturatingIntegerMultiply { .. }
                | ScalarTerm::ByteSequencePredicate { .. }
                | ScalarTerm::WideInteger { .. }
                | ScalarTerm::IeeeFloatBits { .. } => continue,
            };
            *term = self.caller_scalar(root, path, term.scalar_type())?;
        }
        Ok(())
    }

    fn caller_scalar(
        &mut self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        let base = Lineage {
            root,
            segments: Vec::new(),
        };
        let established = self
            .storage
            .projection_type(&base, self.concerns)
            .ok_or_else(|| {
                crate::Unbound::Refused(
                    self.storage
                        .foreign(self.concerns, "logical data subject's record has no type"),
                )
            })?;
        let place = self
            .storage
            .actual_projection(&base, established, path, self.concerns)?;
        self.held_at(&place).observation(&place, scalar_type)
    }

    pub(in crate::storage::places) fn actual(
        &self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
    ) -> Result<Lineage, crate::Unbound> {
        // The callee's root is one of its record formals; the actual is the
        // place at the same position of the structural lane.
        let formal = self
            .callee_formals
            .iter()
            .find(|parameter| parameter.place == root)
            .ok_or_else(|| {
                crate::Unbound::Refused(self.storage.foreign(
                    self.concerns,
                    "clause names storage that is no record formal of the callee",
                ))
            })?;
        self.storage.actual_projection(
            self.contract_actual(formal)?,
            formal.structural_type,
            path,
            self.concerns,
        )
    }

    pub(in crate::storage::places) fn readable_actual(
        &self,
        formal: &terminal_psi::StructuralParameterDeclaration,
    ) -> Result<&Lineage, crate::Unbound> {
        if !terminal_psi::structural_access_covers(
            formal.access,
            terminal_psi::StructuralAccess::SharedBorrow,
        ) {
            return Err(crate::Unbound::Refused(
                self.storage
                    .foreign(self.concerns, "a clause reads a write-only input"),
            ));
        }
        self.contract_actual(formal)
    }

    pub(in crate::storage::places) fn contract_actual(
        &self,
        formal: &terminal_psi::StructuralParameterDeclaration,
    ) -> Result<&Lineage, crate::Unbound> {
        usize::try_from(formal.position)
            .ok()
            .and_then(|position| self.places.get(position))
            .ok_or_else(|| {
                crate::Unbound::Refused(self.storage.foreign(
                    self.concerns,
                    "clause names storage that is no record formal of the callee",
                ))
            })
    }

    /// Trace the whole value at a root through copies and incoming edges
    /// to the input or operation that established it.
    pub(in crate::storage::places) fn reaching_whole_root(
        &mut self,
        root: PlaceId,
    ) -> Result<Reached, crate::Unbound> {
        let whole = Lineage {
            root,
            segments: Vec::new(),
        };
        let mut trace = self.storage.budget();
        trace.observations = Observations::WholeInput;
        self.storage
            .reaching(
                self.references,
                self.tables,
                Asked::Contents(&whole),
                (self.block, self.up_to),
                &mut trace,
                self.concerns,
            )
            .map_err(crate::Unbound::Refused)
    }

    /// An inline cell of a caller input that still holds its entry
    /// contents: a shared input always, a `@mutable` one when its whole
    /// contents reach this call from entry unchanged. A clause may name that
    /// cell even if no operation captures its index.
    pub(in crate::storage::places) fn entry_input_read(
        &mut self,
        actual: &Lineage,
        path: &[semantic_vocabulary::ScalarReadProjection],
        value_type: ScalarType,
    ) -> Result<Option<ScalarTerm>, crate::Unbound> {
        let reached = self.reaching_whole_root(actual.root)?;
        let contents = if reached == Reached::Input(actual.root) {
            EntryContents::Unwritten
        } else {
            EntryContents::MaybeWritten
        };
        if let Some(read) = self
            .storage
            .entry_read(self.tables, actual, path, value_type, contents)
        {
            return Ok(Some(read));
        }
        // An actual whose whole value is still another input's entry value,
        // such as a slice lent on unchanged, names that input's storage. The
        // copy carries the descriptor, not the storage behind it, so the
        // source's own contents are traced separately: a `@mutable` source
        // is named only where no write has reached it on any path.
        let Reached::Input(source) = reached else {
            return Ok(None);
        };
        if source == actual.root {
            return Ok(None);
        }
        let source_reached = self.reaching_whole_root(source)?;
        let contents = if source_reached == Reached::Input(source) {
            EntryContents::Unwritten
        } else {
            EntryContents::MaybeWritten
        };
        let source = Lineage {
            root: source,
            segments: actual.segments.clone(),
        };
        Ok(self
            .storage
            .entry_read(self.tables, &source, path, value_type, contents))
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
}

impl AtCall<'_, '_> {
    fn supplied_identity(
        &mut self,
        subject: &semantic_vocabulary::StructuralCaseSubject,
    ) -> Result<semantic_vocabulary::ProjectedClauseInput, crate::Unbound> {
        let actual = self.actual(subject.root(), subject.path())?;
        let mut trace = self.storage.budget();
        trace.observations = Observations::WholeInput;
        let origin = match self
            .storage
            .reaching(
                self.references,
                self.tables,
                Asked::Contents(&actual),
                (self.block, self.up_to),
                &mut trace,
                self.concerns,
            )
            .map_err(crate::Unbound::Refused)?
        {
            Reached::Input(root) => {
                return Ok(semantic_vocabulary::ProjectedClauseInput {
                    root,
                    path: Vec::new(),
                });
            }
            Reached::InputProjection(exact) => {
                lineage(self.storage.machine, &self.tables.places, exact)
                    .map_err(crate::Unbound::Refused)?
            }
            Reached::Established(_) => actual,
            Reached::Value(_) if !actual.segments.is_empty() => {
                // A shared borrow of an inline scalar observes the cell at
                // the call, including a value written before this argument.
                // A local copy has its own home and cannot name that cell.
                let observed = self.projected_input(&actual)?;
                if subject.path().is_empty()
                    && let Some(caller) = self.storage.lowered.structural_parameter(actual.root)
                    && let Some(callee) =
                        terminal_psi::StructuralParameterDeclaration::find_by_place(
                            self.callee_formals,
                            subject.root(),
                        )
                    && callee.access == StructuralAccess::SharedBorrow
                    && terminal_semantics::indexed_borrowed_scalar_declaration(
                        self.storage.type_index,
                        caller.structural_type,
                        &observed.path,
                    ) == Some(callee.structural_type)
                {
                    return Ok(observed);
                }
                return Err(crate::Unbound::Unproved(
                    "no single input supplies this projected value",
                ));
            }
            _ if actual.segments.is_empty() => actual,
            Reached::Cycle
            | Reached::Value(_)
            | Reached::ErasedTerm(_)
            | Reached::Zero(_)
            | Reached::Extent(_)
            | Reached::PackedLane { .. }
            | Reached::BytePredicate(_)
            | Reached::Case(_)
            | Reached::ExcludedCase
            | Reached::NamedCase { .. }
            | Reached::Unknown
            | Reached::Unestablished
            | Reached::Open
            | Reached::PossiblyOpen
            | Reached::Closed => {
                return Err(crate::Unbound::Unproved(
                    "no single input supplies this projected value",
                ));
            }
        };
        self.projected_input(&origin)
    }

    fn projected_input(
        &self,
        origin: &Lineage,
    ) -> Result<semantic_vocabulary::ProjectedClauseInput, crate::Unbound> {
        let mut path = Vec::with_capacity(origin.segments.len());
        for segment in &origin.segments {
            let step = match *segment {
                Segment::RuntimeIndex { selector } => {
                    let value = self
                        .tables
                        .values
                        .checked(selector, self.storage.machine, self.concerns)
                        .map_err(crate::Unbound::Refused)?;
                    semantic_vocabulary::ScalarReadProjection::Index(Box::new(ScalarTerm::value(
                        selector,
                        value.scalar_type,
                    )))
                }
                Segment::Field(_)
                | Segment::Case(_)
                | Segment::FixedIndex(_)
                | Segment::FixedRange { .. }
                | Segment::Extent
                | Segment::RepresentationView { .. }
                | Segment::Referent
                | Segment::AnyElement
                | Segment::UnknownContents => canonical_segment(segment)
                    .ok_or(crate::Unbound::Unproved(
                        "an identity operand has no input path",
                    ))?
                    .into(),
            };
            path.push(step);
        }
        Ok(semantic_vocabulary::ProjectedClauseInput {
            root: origin.root,
            path,
        })
    }
}

impl crate::Bindings for AtCall<'_, '_> {
    type Error = crate::Unbound;

    fn identity_input(
        &mut self,
        subject: &semantic_vocabulary::StructuralCaseSubject,
    ) -> Result<semantic_vocabulary::StructuralCaseSubject, Self::Error> {
        self.supplied_identity(subject)?
            .static_subject()
            .ok_or(crate::Unbound::Unproved(
                "an identity operand has no static input path",
            ))
    }

    fn projected_identity(
        &mut self,
        subject: &semantic_vocabulary::ProjectedClauseInput,
    ) -> Result<semantic_vocabulary::ProjectedClauseInput, Self::Error> {
        if let Some(fixed) = subject.static_subject() {
            return self.supplied_identity(&fixed);
        }
        let formal = terminal_psi::StructuralParameterDeclaration::find_by_place(
            self.callee_formals,
            subject.root,
        )
        .ok_or_else(|| {
            crate::Unbound::Refused(
                self.storage
                    .foreign(self.concerns, "indexed identity has no formal"),
            )
        })?;
        let actual = self.readable_actual(formal)?;
        if self.storage.projection_type(actual, self.concerns) != Some(formal.structural_type) {
            return Err(crate::Unbound::Unproved(
                "indexed identity needs corresponding storage types",
            ));
        }
        let mut input = self.supplied_identity(
            &semantic_vocabulary::StructuralCaseSubject::new(subject.root, Vec::new()),
        )?;
        input.path.extend_from_slice(&subject.path);
        Ok(input)
    }
    fn whole_input(&mut self, root: PlaceId) -> Result<PlaceId, Self::Error> {
        let actual = self.actual(root, &[])?;
        let mut trace = self.storage.budget();
        trace.observations = Observations::WholeInput;
        match self
            .storage
            .reaching(
                self.references,
                self.tables,
                Asked::Contents(&actual),
                (self.block, self.up_to),
                &mut trace,
                self.concerns,
            )
            .map_err(crate::Unbound::Refused)?
        {
            Reached::Input(parameter) => Ok(parameter),
            _ if actual.segments.is_empty() => Ok(actual.root),
            Reached::InputProjection(_)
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
            | Reached::NamedCase { .. }
            | Reached::Unknown
            | Reached::Unestablished
            | Reached::Open
            | Reached::PossiblyOpen
            | Reached::Closed => Err(crate::Unbound::Unproved(
                "no single input supplies this whole value",
            )),
        }
    }
    fn validate_float_meaning_source(&mut self, source: &ScalarTerm) -> Result<(), Self::Error> {
        self.storage.validate_float_meaning_source(source)
    }

    fn value(
        &mut self,
        id: ValueId,
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        crate::scalar_actual(&self.scalars, self.tables, id, scalar_type)
    }

    fn field(
        &mut self,
        _: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        let actual = self.actual(root, path)?;
        self.held_at(&actual).observation(&actual, scalar_type)
    }

    fn structural_read(
        &mut self,
        _: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[semantic_vocabulary::ScalarReadProjection],
        value_type: ScalarType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        let formal =
            terminal_psi::StructuralParameterDeclaration::find_by_place(self.callee_formals, root)
                .ok_or_else(|| {
                    crate::Unbound::Refused(
                        self.storage
                            .foreign(self.concerns, "indexed contract has no structural formal"),
                    )
                })?;
        let actual = self.readable_actual(formal)?.clone();
        if let Some((semantic_vocabulary::ScalarReadProjection::Alignment, location)) =
            path.split_last()
        {
            return self.bind_call_alignment(&actual, formal, location, value_type);
        }
        let actual_type = self.storage.projection_type(&actual, self.concerns);
        // A const-generic record that a nested machine re-lowers is another
        // instance of the same declaration, so its field ids differ. The
        // call's checked nominal correspondence relates the two; the clause's
        // path is then rewritten onto the actual's own fields.
        let nominal_actual = actual_type
            .zip(self.site)
            .zip(self.extent_owner)
            .filter(|((actual_type, site), callee)| {
                *actual_type != formal.structural_type
                    && self.storage.nominal_parameter_matches(
                        *site,
                        *callee,
                        formal.position,
                        *actual_type,
                        formal.structural_type,
                    )
            })
            .map(|((actual_type, _), _)| actual_type);
        let translated;
        let path = match nominal_actual {
            Some(actual_type) => {
                translated = terminal_semantics::call_projection::translate_read(
                    self.storage.types,
                    formal.structural_type,
                    actual_type,
                    path,
                )
                .ok_or_else(|| {
                    crate::Unbound::Refused(self.storage.foreign(
                        self.concerns,
                        "a contract projection has no corresponding field on the actual storage",
                    ))
                })?;
                translated.as_slice()
            }
            None => path,
        };
        if actual_type != Some(formal.structural_type)
            && nominal_actual.is_none()
            && !actual_type.is_some_and(|actual_type| {
                self.storage
                    .reads_as_lent_view(actual_type, formal.structural_type)
            })
            && !actual_type
                .zip(self.extent_owner)
                .is_some_and(|(actual_type, owner)| {
                    self.storage.module.machine(owner).is_some_and(|callee| {
                        terminal_semantics::calls::const_array_argument_matches(
                            self.storage.module,
                            self.storage.lowered,
                            callee,
                            &self.scalars,
                            actual_type,
                            formal.structural_type,
                        )
                    })
                })
        {
            return Err(crate::Unbound::Unproved(
                "indexed contract formal and actual need corresponding element projections",
            ));
        }
        let at = self
            .storage
            .block_point(self.block, self.up_to)
            .map_err(crate::Unbound::Refused)?;
        let observed = indexed_place(
            self.storage,
            self.references,
            self.tables,
            actual.clone(),
            path,
            at,
        )
        .and_then(|leaf| self.held_at(&leaf).observation(&leaf, value_type));
        match observed {
            Err(error @ crate::Unbound::Unproved(_)) => {
                if let Some(read) = self.entry_input_read(&actual, path, value_type)? {
                    return Ok(read);
                }
                if actual.segments.is_empty()
                    && let [semantic_vocabulary::ScalarReadProjection::Index(term)] = path
                    && let ScalarType::Integer(integer) = value_type
                    && !integer.is_address()
                    && integer.sign() == semantic_vocabulary::IntegerSign::Unsigned
                    && integer.bits() == Some(8)
                    && let Some(index) = index_literal(self.storage, self.tables, term)
                        .and_then(reads::read_selectors::fixed_index)
                    && let Some(byte) = self
                        .storage
                        .literal_byte_at(actual.root, index, self.concerns)
                        .map_err(crate::Unbound::Refused)?
                {
                    return ScalarTerm::integer(
                        integer,
                        semantic_vocabulary::IntegerValue::Unsigned(u128::from(byte)),
                    )
                    .map_err(|scalar_error| {
                        crate::Unbound::Refused(self.storage.foreign(
                            self.concerns,
                            &format!("invalid literal byte scalar: {scalar_error:?}"),
                        ))
                    });
                }
                Err(error)
            }
            other => other,
        }
    }

    fn field_alternatives(
        &mut self,
        _: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: ScalarType,
    ) -> Result<GoalValues, crate::Unbound> {
        let actual = self.actual(root, path)?;
        self.held_at(&actual)
            .observation_alternatives(&actual, scalar_type)
    }

    fn structural_read_alternatives(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[semantic_vocabulary::ScalarReadProjection],
        value_type: ScalarType,
    ) -> Result<GoalValues, crate::Unbound> {
        const MAX_FIXED_ARRAY_ALTERNATIVES: u64 = 64;
        match self.structural_read(version, root, path, value_type) {
            Ok(value) => Ok(GoalValues::single(value)),
            Err(error @ crate::Unbound::Unproved(_)) => {
                let Some(formal) = terminal_psi::StructuralParameterDeclaration::find_by_place(
                    self.callee_formals,
                    root,
                ) else {
                    return Err(error);
                };
                let Ok(actual) = self.readable_actual(formal).cloned() else {
                    return Err(error);
                };
                let at = self
                    .storage
                    .block_point(self.block, self.up_to)
                    .map_err(crate::Unbound::Refused)?;
                let Ok(leaf) =
                    indexed_place(self.storage, self.references, self.tables, actual, path, at)
                else {
                    return Err(error);
                };
                match self
                    .held_at(&leaf)
                    .observation_alternatives(&leaf, value_type)
                {
                    Ok(values) => return Ok(values),
                    Err(crate::Unbound::Unproved(_)) => {}
                    Err(other) => return Err(other),
                }
                let mut runtime_positions =
                    leaf.segments
                        .iter()
                        .enumerate()
                        .filter_map(|(segment_index, seg)| {
                            matches!(seg, Segment::RuntimeIndex { .. }).then_some(segment_index)
                        });
                let (Some(runtime_position), None) =
                    (runtime_positions.next(), runtime_positions.next())
                else {
                    return Err(error);
                };
                let prefix = Lineage {
                    root: leaf.root,
                    segments: leaf.segments[..runtime_position].to_vec(),
                };
                let Shape::Typed(array_type) = self
                    .storage
                    .shape(&prefix, self.concerns)
                    .map_err(crate::Unbound::Refused)?
                else {
                    return Err(error);
                };
                let StructuralTypeShape::FixedArray {
                    length: terminal_psi::ArrayExtent::Literal(length),
                    ..
                } = self
                    .storage
                    .declaration(array_type, self.concerns)
                    .map_err(crate::Unbound::Refused)?
                    .shape
                else {
                    return Err(error);
                };
                if length == 0 || length > MAX_FIXED_ARRAY_ALTERNATIVES {
                    return Err(error);
                }
                let mut alternatives = Vec::new();
                for index in 0..length {
                    let mut segments = leaf.segments.clone();
                    segments[runtime_position] = Segment::FixedIndex(index);
                    let cell = Lineage {
                        root: leaf.root,
                        segments,
                    };
                    match self
                        .held_at(&cell)
                        .observation_alternatives(&cell, value_type)
                    {
                        Ok(values) => alternatives.extend(values.into_values()),
                        Err(crate::Unbound::Unproved(_)) => return Err(error),
                        Err(other) => return Err(other),
                    }
                }
                alternatives.sort();
                alternatives.dedup();
                if alternatives.is_empty() {
                    return Err(error);
                }
                Ok(GoalValues::choices(alternatives))
            }
            Err(other) => Err(other),
        }
    }

    fn extent(
        &mut self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: semantic_vocabulary::IntegerType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        let actual = self.actual(root, path)?;
        self.held_at(&actual).extent_of(&actual, scalar_type)
    }

    fn byte_predicate(
        &mut self,
        predicate: semantic_vocabulary::ByteSequencePredicate,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
    ) -> Result<ScalarTerm, crate::Unbound> {
        let actual = self.actual(root, path)?;
        self.storage.byte_source_at(
            self.references,
            self.tables,
            predicate,
            &actual,
            self.concerns,
            (self.block, self.up_to),
        )
    }

    fn byte_contents(
        &mut self,
        _version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[semantic_vocabulary::ScalarReadProjection],
    ) -> Result<semantic_vocabulary::ByteContentsClauseValue, crate::Unbound> {
        let formal =
            terminal_psi::StructuralParameterDeclaration::find_by_place(self.callee_formals, root)
                .ok_or_else(|| {
                    crate::Unbound::Refused(self.storage.foreign(
                        self.concerns,
                        "a clause names storage that is no callee parameter",
                    ))
                })?;
        let base = self.readable_actual(formal)?.clone();
        let actual = if path.is_empty() {
            base
        } else {
            let at = self
                .storage
                .block_point(self.block, self.up_to)
                .map_err(crate::Unbound::Refused)?;
            indexed_place(self.storage, self.references, self.tables, base, path, at)?
        };
        self.storage.byte_contents_at(
            self.references,
            self.tables,
            &actual,
            self.concerns,
            (self.block, self.up_to),
        )
    }

    fn case(
        &mut self,
        _version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        case: StructuralCaseId,
    ) -> Result<crate::CaseAnswer, crate::Unbound> {
        // A callee's `requires` that tests a case is owed like any other
        // clause: what was stored in the argument must show that case.
        let actual = self.actual(root, path)?;
        self.held_at(&actual)
            .case_at(&actual, case)
            .map_err(crate::Unbound::Refused)?
            .ok_or(crate::Unbound::Unproved(
                "nothing says which case the argument a requires clause tests holds at this call",
            ))
    }
}

impl<'a> InputPlaces<'a> for AtCall<'_, 'a> {
    fn references(&mut self) -> &mut DescriptorAnalysis<'a> {
        self.references
    }

    fn input_place(
        &self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
    ) -> Result<Lineage, crate::Unbound> {
        self.actual(root, path)
    }
}
