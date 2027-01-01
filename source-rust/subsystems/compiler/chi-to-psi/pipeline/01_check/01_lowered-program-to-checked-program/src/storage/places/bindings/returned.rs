// Binds postcondition (`ensures`) clauses at call completion and machine return over returned storage and borrowed inputs while keeping owned/entry inputs at their pre-state.

use super::super::*;

/// Input substitution and returned storage share the existing clause binding
/// interface. The result uses its actual returned storage, and borrowed inputs
/// use their captured storage at completion. Owned inputs and explicit entry
/// reads keep the input observation. All use the same checked storage walk.
pub(crate) struct Returned<'s, 'a, Inputs> {
    pub(in crate::storage::places) inputs: Inputs, // Pre-state binding (`AtCall` or `AtEntry`) for owned inputs and explicit `Entry` versions.
    pub(in crate::storage::places) input_formals:
        &'s [terminal_psi::StructuralParameterDeclaration], // Structural formals of the completing machine or callee.
    pub(in crate::storage::places) storage: &'s Storage<'a>,
    pub(in crate::storage::places) tables: &'s MachineTables,
    pub(in crate::storage::places) structural: Option<(PlaceId, StructuralTypeId, Lineage)>, // `(declared_result_place, formal_type, actual_returned_place)` for structural results.
    pub(in crate::storage::places) scalar: Option<(ValueId, ValueId)>, // `(formal_result_id, actual_value_id)` for scalar results.
    pub(in crate::storage::places) point: ProgramPoint, // Completion point (`AfterOperation` for calls, `Edge` for returns).
    pub(in crate::storage::places) concerns: Construct,
}

/// Keep the actual place selected when the invocation's arguments were
/// evaluated. A completion read changes its observation point, never the
/// argument or the reference identity it follows.
pub(crate) trait InputPlaces<'a>: crate::Bindings<Error = crate::Unbound> {
    fn references(&mut self) -> &mut DescriptorAnalysis<'a>;
    fn input_place(
        &self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
    ) -> Result<Lineage, crate::Unbound>;
}

impl<'s, 'a, Inputs: InputPlaces<'a>> Returned<'s, 'a, Inputs> {
    pub(in crate::storage::places) fn formal(
        &self,
        root: PlaceId,
    ) -> Result<&terminal_psi::StructuralParameterDeclaration, crate::Unbound> {
        terminal_psi::StructuralParameterDeclaration::find_by_place(self.input_formals, root)
            .ok_or_else(|| {
                crate::Unbound::Refused(self.storage.foreign(
                    self.concerns,
                    "a completion clause names storage that is no formal",
                ))
            })
    }

    pub(in crate::storage::places) fn formal_access(
        &self,
        root: PlaceId,
    ) -> Result<terminal_psi::StructuralAccess, crate::Unbound> {
        Ok(self.formal(root)?.access)
    }

    pub(in crate::storage::places) fn result_place(&self, root: PlaceId) -> Option<&Lineage> {
        let (declared, _, actual) = self.structural.as_ref()?;
        (*declared == root || (actual.segments.is_empty() && actual.root == root)).then_some(actual)
    }

    pub(in crate::storage::places) fn result_projection(
        &self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
    ) -> Result<Option<Lineage>, crate::Unbound> {
        let Some((declared, formal_type, actual)) = self.structural.as_ref() else {
            return Ok(None);
        };
        if *declared != root && !(actual.segments.is_empty() && actual.root == root) {
            return Ok(None);
        }
        self.storage
            .actual_projection(actual, *formal_type, path, self.concerns)
            .map(Some)
    }

    pub(in crate::storage::places) fn translate_case(
        &self,
        actual: &Lineage,
        formal_type: StructuralTypeId,
        path: &[CanonicalStructuralPathSegment],
        case: StructuralCaseId,
    ) -> Result<(Lineage, StructuralCaseId), crate::Unbound> {
        let mut full = Vec::with_capacity(path.len() + 1);
        full.extend_from_slice(path);
        full.push(CanonicalStructuralPathSegment::Case(case));
        let Some(actual_type) = self.storage.projection_type(actual, self.concerns) else {
            return Err(crate::Unbound::Refused(self.storage.foreign(
                self.concerns,
                "a contract projection has no corresponding case on the actual storage",
            )));
        };
        let translated = terminal_semantics::call_projection::translate(
            self.storage.types,
            formal_type,
            actual_type,
            &full,
        )
        .ok_or_else(|| {
            crate::Unbound::Refused(self.storage.foreign(
                self.concerns,
                "a contract projection has no corresponding case on the actual storage",
            ))
        })?;
        let Some((CanonicalStructuralPathSegment::Case(translated_case), prefix)) =
            translated.split_last()
        else {
            return Err(crate::Unbound::Refused(self.storage.foreign(
                self.concerns,
                "a contract projection has no corresponding case on the actual storage",
            )));
        };
        Ok((extended(actual.clone(), prefix)?, *translated_case))
    }

    pub(in crate::storage::places) fn result_case(
        &self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        case: StructuralCaseId,
    ) -> Result<Option<(Lineage, StructuralCaseId)>, crate::Unbound> {
        let Some((declared, formal_type, actual)) = self.structural.as_ref() else {
            return Ok(None);
        };
        if *declared != root && !(actual.segments.is_empty() && actual.root == root) {
            return Ok(None);
        }
        self.translate_case(actual, *formal_type, path, case)
            .map(Some)
    }

    pub(in crate::storage::places) fn held_at<'p>(
        &'p mut self,
        place: &'p Lineage,
    ) -> Result<Held<'p, 'a>, crate::Unbound> {
        let (block, up_to) = self
            .storage
            .graph
            .locate(self.point)
            .map_err(crate::Unbound::Refused)?;
        Ok(Held {
            point: Some(self.point),
            storage: self.storage,
            references: self.inputs.references(),
            tables: self.tables,
            place,
            block,
            up_to,
            concerns: self.concerns,
            recast_bounds: None,
        })
    }
}

impl<'a, Inputs: InputPlaces<'a>> crate::Bindings for Returned<'_, 'a, Inputs> {
    type Error = crate::Unbound;

    fn identity_input(
        &mut self,
        subject: &semantic_vocabulary::StructuralCaseSubject,
    ) -> Result<semantic_vocabulary::StructuralCaseSubject, Self::Error> {
        if let Some((declared, formal_type, actual)) = self.structural.clone()
            && declared == subject.root()
        {
            let translated = if subject.path().is_empty() {
                Vec::new()
            } else {
                let actual_type = self
                    .storage
                    .projection_type(&actual, self.concerns)
                    .ok_or_else(|| {
                        crate::Unbound::Refused(self.storage.foreign(
                            self.concerns,
                            "a contract projection has no corresponding field on the actual storage",
                        ))
                    })?;
                terminal_semantics::call_projection::translate(
                    self.storage.types,
                    formal_type,
                    actual_type,
                    subject.path(),
                )
                .ok_or_else(|| {
                    crate::Unbound::Refused(self.storage.foreign(
                        self.concerns,
                        "a contract projection has no corresponding field on the actual storage",
                    ))
                })?
            };
            let projected = extended(actual.clone(), &translated)?;
            let (block, up_to) = self
                .storage
                .graph
                .locate(self.point)
                .map_err(crate::Unbound::Refused)?;
            let mut trace = self.storage.budget();
            trace.observations = Observations::WholeInput;
            match self.storage.reaching(
                self.inputs.references(),
                self.tables,
                Asked::Contents(&projected),
                (block, up_to),
                &mut trace,
                self.concerns,
            ) {
                Ok(Reached::Input(origin)) => {
                    return Ok(semantic_vocabulary::StructuralCaseSubject::new(
                        origin,
                        Vec::new(),
                    ));
                }
                Ok(Reached::InputProjection(exact)) => {
                    let origin = lineage(self.storage.machine, &self.tables.places, exact)
                        .map_err(crate::Unbound::Refused)?;
                    if let Some(path) = origin
                        .segments
                        .iter()
                        .map(super::canonical_segment)
                        .collect::<Option<Vec<_>>>()
                    {
                        return Ok(semantic_vocabulary::StructuralCaseSubject::new(
                            origin.root,
                            path,
                        ));
                    }
                }
                Ok(
                    Reached::Cycle
                    | Reached::Value(..)
                    | Reached::ErasedTerm(..)
                    | Reached::Zero(..)
                    | Reached::Extent(..)
                    | Reached::PackedLane { .. }
                    | Reached::BytePredicate(..)
                    | Reached::Case(..)
                    | Reached::ExcludedCase
                    | Reached::Established(..)
                    | Reached::NamedCase { .. }
                    | Reached::Unknown
                    | Reached::Unestablished
                    | Reached::Open
                    | Reached::PossiblyOpen
                    | Reached::Closed,
                )
                | Err(_) => {}
            }
            return Ok(semantic_vocabulary::StructuralCaseSubject::new(
                self.whole_input(subject.root())?,
                translated,
            ));
        }
        self.formal_access(subject.root())?;
        self.inputs.identity_input(subject)
    }
    fn projected_identity(
        &mut self,
        subject: &semantic_vocabulary::ProjectedClauseInput,
    ) -> Result<semantic_vocabulary::ProjectedClauseInput, Self::Error> {
        if self
            .structural
            .as_ref()
            .is_some_and(|(result, _, _)| *result == subject.root)
        {
            let fixed = subject.static_subject().ok_or(crate::Unbound::Unproved(
                "no indexed correspondence on the returned storage",
            ))?;
            return self.identity_input(&fixed).map(Into::into);
        }
        self.formal_access(subject.root)?;
        self.inputs.projected_identity(subject)
    }
    fn whole_input(&mut self, root: PlaceId) -> Result<PlaceId, Self::Error> {
        if let Some((declared, _, actual)) = self.structural.clone()
            && declared == root
            && actual.segments.is_empty()
        {
            let (block, up_to) = self
                .storage
                .graph
                .locate(self.point)
                .map_err(crate::Unbound::Refused)?;
            let mut trace = self.storage.budget();
            trace.observations = Observations::WholeInput;
            if let Ok(Reached::Input(origin)) = self.storage.reaching(
                self.inputs.references(),
                self.tables,
                Asked::Contents(&actual),
                (block, up_to),
                &mut trace,
                self.concerns,
            ) {
                return Ok(origin);
            }
            return Ok(actual.root);
        }
        let _ = self.formal_access(root)?;
        self.inputs.whole_input(root)
    }
    fn validate_float_meaning_source(&mut self, source: &ScalarTerm) -> Result<(), Self::Error> {
        self.storage.validate_float_meaning_source(source)
    }

    fn value(
        &mut self,
        id: ValueId,
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        if let Some((formal, actual)) = self.scalar
            && id == formal
        {
            let actual_type = self
                .tables
                .values
                .checked(actual, self.storage.machine, self.concerns)
                .map_err(crate::Unbound::Refused)?
                .scalar_type;
            if actual_type != scalar_type {
                return Err(crate::Unbound::Refused(self.storage.foreign(
                    self.concerns,
                    "returned scalar type differs from its contract",
                )));
            }
            return Ok(ScalarTerm::value(actual, scalar_type));
        }
        self.inputs.value(id, scalar_type)
    }
    fn field(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        if let Some(actual) = self.result_projection(root, path)? {
            if version == semantic_vocabulary::ContentPlaceVersion::Entry {
                return Err(crate::Unbound::Refused(self.storage.foreign(
                    self.concerns,
                    "a result has no invocation-entry contents",
                )));
            }
            return self.held_at(&actual)?.observation(&actual, scalar_type);
        }
        let access = self.formal_access(root)?;
        if version == semantic_vocabulary::ContentPlaceVersion::Entry
            || access == terminal_psi::StructuralAccess::Owned
        {
            return self.inputs.field(version, root, path, scalar_type);
        }
        let actual = self.inputs.input_place(root, path)?;
        self.held_at(&actual)?.observation(&actual, scalar_type)
    }
    fn structural_read(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[semantic_vocabulary::ScalarReadProjection],
        value_type: ScalarType,
    ) -> Result<ScalarTerm, Self::Error> {
        if version == semantic_vocabulary::ContentPlaceVersion::Entry {
            // The root is in the contract namespace. A caller's result
            // place may have the same numeric ID as an unrelated formal.
            if self.formal_access(root)? == terminal_psi::StructuralAccess::WriteOnlyBorrow {
                return Err(crate::Unbound::Refused(self.storage.foreign(
                    self.concerns,
                    "a write-only borrow cannot supply entry contents",
                )));
            }
            return self.inputs.structural_read(version, root, path, value_type);
        }
        if let Some((semantic_vocabulary::ScalarReadProjection::Alignment, location)) =
            path.split_last()
        {
            if let Some((declared, formal_type, actual)) = self.structural.clone()
                && declared == root
            {
                let mut crosses_view = false;
                let mut crosses_reference = false;
                let _ = terminal_semantics::structural_read_type_with_crossings(
                    self.storage.type_index,
                    formal_type,
                    path,
                    |_, extent| {
                        if extent.is_none() {
                            crosses_view = true;
                        }
                    },
                    |_, _| crosses_reference = true,
                );
                if !crosses_view && !crosses_reference {
                    return Err(crate::Unbound::Unproved(
                        "the returned storage needs its own alignment correspondence",
                    ));
                }
                let actual_type = self.storage.projection_type(&actual, self.concerns);
                let translated;
                let location = match actual_type.filter(|actual_type| *actual_type != formal_type) {
                    Some(actual_type) => {
                        translated = terminal_semantics::call_projection::translate_read(
                            self.storage.types,
                            formal_type,
                            actual_type,
                            location,
                        )
                        .ok_or_else(|| {
                            crate::Unbound::Refused(self.storage.foreign(
                                self.concerns,
                                "a contract projection has no corresponding field on the actual storage",
                            ))
                        })?;
                        translated.as_slice()
                    }
                    None => location,
                };
                let is_call_result = actual.segments.is_empty()
                    && matches!(
                        self.storage
                            .root_kind(actual.root, self.concerns)
                            .map_err(crate::Unbound::Refused)?,
                        StructuralPlaceKind::OperationResult { producer, .. }
                            if self.point == ProgramPoint::AfterOperation(producer)
                    );
                if is_call_result {
                    return self
                        .storage
                        .bind_alignment(self.tables, &actual, location, value_type);
                }
                return self
                    .held_at(&actual)?
                    .alignment_of(&actual, location, value_type);
            }
            // A loan keeps its location through completion. The input binding
            // accepts the correspondence only if the selected address is stable.
            return self.inputs.structural_read(version, root, path, value_type);
        }
        // The selectors have already been substituted into this activation.
        // Resolve the returned storage or the actual borrowed input at completion.
        let (actual, shared_input) = if let Some(result) = self.result_place(root) {
            (result.clone(), false)
        } else {
            let access = self.formal_access(root)?;
            if access == StructuralAccess::Owned {
                return self.inputs.structural_read(version, root, path, value_type);
            }
            (
                self.inputs.input_place(root, &[])?,
                access == StructuralAccess::SharedBorrow,
            )
        };
        let observed = indexed_place(
            self.storage,
            self.inputs.references(),
            self.tables,
            actual,
            path,
            self.point,
        )
        .and_then(|leaf| self.held_at(&leaf)?.observation(&leaf, value_type));
        match observed {
            Err(crate::Unbound::Unproved(_)) if shared_input => {
                self.inputs.structural_read(version, root, path, value_type)
            }
            other => other,
        }
    }

    fn structural_read_alternatives(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[semantic_vocabulary::ScalarReadProjection],
        value_type: ScalarType,
    ) -> Result<GoalValues, crate::Unbound> {
        match self.structural_read(version, root, path, value_type) {
            Ok(term) => return Ok(GoalValues::single(term)),
            Err(crate::Unbound::Unproved(_))
                if version == semantic_vocabulary::ContentPlaceVersion::Current
                    && !matches!(
                        path.last(),
                        Some(semantic_vocabulary::ScalarReadProjection::Alignment)
                    ) => {}
            Err(error) => return Err(error),
        }
        let actual = if let Some(result) = self.result_place(root) {
            result.clone()
        } else if self.formal_access(root)? == StructuralAccess::Owned {
            return self
                .inputs
                .structural_read_alternatives(version, root, path, value_type);
        } else {
            self.inputs.input_place(root, &[])?
        };
        let leaf = indexed_place(
            self.storage,
            self.inputs.references(),
            self.tables,
            actual,
            path,
            self.point,
        )?;
        self.held_at(&leaf)?
            .observation_alternatives(&leaf, value_type)
    }

    fn field_alternatives(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: ScalarType,
    ) -> Result<GoalValues, crate::Unbound> {
        if let Some(actual) = self.result_projection(root, path)? {
            if version == semantic_vocabulary::ContentPlaceVersion::Entry {
                return Err(crate::Unbound::Refused(self.storage.foreign(
                    self.concerns,
                    "a result has no invocation-entry contents",
                )));
            }
            return self
                .held_at(&actual)?
                .observation_alternatives(&actual, scalar_type);
        }
        let access = self.formal_access(root)?;
        if version == semantic_vocabulary::ContentPlaceVersion::Entry
            || access == StructuralAccess::Owned
        {
            return self
                .inputs
                .field_alternatives(version, root, path, scalar_type);
        }
        let actual = self.inputs.input_place(root, path)?;
        self.held_at(&actual)?
            .observation_alternatives(&actual, scalar_type)
    }

    fn extent(
        &mut self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: semantic_vocabulary::IntegerType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        if let Some(actual) = self.result_projection(root, path)? {
            return self.held_at(&actual)?.extent_of(&actual, scalar_type);
        }
        if self.formal_access(root)? == terminal_psi::StructuralAccess::Owned {
            return self.inputs.extent(root, path, scalar_type);
        }
        let actual = self.inputs.input_place(root, path)?;
        self.held_at(&actual)?.extent_of(&actual, scalar_type)
    }
    /// A shared input view shows at completion the bytes it showed at entry,
    /// and an owned input keeps its invocation-entry observation. Mutable and
    /// write-only borrowed inputs observe their storage at completion.
    fn byte_predicate(
        &mut self,
        predicate: semantic_vocabulary::ByteSequencePredicate,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
    ) -> Result<ScalarTerm, crate::Unbound> {
        if let Some(actual) = self.result_projection(root, path)? {
            return self.held_at(&actual)?.byte_predicate_of(predicate, &actual);
        }
        match self.formal_access(root)? {
            terminal_psi::StructuralAccess::Owned
            | terminal_psi::StructuralAccess::SharedBorrow => {
                self.inputs.byte_predicate(predicate, root, path)
            }
            terminal_psi::StructuralAccess::MutableBorrow
            | terminal_psi::StructuralAccess::WriteOnlyBorrow => {
                let actual = self.inputs.input_place(root, path)?;
                self.held_at(&actual)?.byte_predicate_of(predicate, &actual)
            }
        }
    }
    fn byte_contents(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[semantic_vocabulary::ScalarReadProjection],
    ) -> Result<semantic_vocabulary::ByteContentsClauseValue, crate::Unbound> {
        if let Some(result) = self.result_place(root).cloned() {
            if version == semantic_vocabulary::ContentPlaceVersion::Entry {
                return Err(crate::Unbound::Refused(self.storage.foreign(
                    self.concerns,
                    "a result has no invocation-entry contents",
                )));
            }
            let leaf = if path.is_empty() {
                result
            } else {
                indexed_place(
                    self.storage,
                    self.inputs.references(),
                    self.tables,
                    result,
                    path,
                    self.point,
                )?
            };
            return self.held_at(&leaf)?.byte_contents_of(&leaf);
        }
        let access = self.formal_access(root)?;
        if access == terminal_psi::StructuralAccess::WriteOnlyBorrow {
            return Err(crate::Unbound::Unproved(
                "a write-only parameter has no readable byte contents",
            ));
        }
        if version == semantic_vocabulary::ContentPlaceVersion::Entry
            || matches!(
                access,
                terminal_psi::StructuralAccess::Owned
                    | terminal_psi::StructuralAccess::SharedBorrow
            )
        {
            return self.inputs.byte_contents(
                semantic_vocabulary::ContentPlaceVersion::Entry,
                root,
                path,
            );
        }
        let base = self.inputs.input_place(root, &[])?;
        let leaf = if path.is_empty() {
            base
        } else {
            indexed_place(
                self.storage,
                self.inputs.references(),
                self.tables,
                base,
                path,
                self.point,
            )?
        };
        self.held_at(&leaf)?.byte_contents_of(&leaf)
    }
    fn case(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        case: StructuralCaseId,
    ) -> Result<crate::CaseAnswer, crate::Unbound> {
        if let Some((actual, translated_case)) = self.result_case(root, path, case)? {
            if version == semantic_vocabulary::ContentPlaceVersion::Entry {
                return Err(crate::Unbound::Refused(self.storage.foreign(
                    self.concerns,
                    "a result has no invocation-entry contents",
                )));
            }
            return self.held_at(&actual)?.case_of(&actual, translated_case);
        }
        let formal = self.formal(root)?;
        if version == semantic_vocabulary::ContentPlaceVersion::Entry
            || formal.access == terminal_psi::StructuralAccess::Owned
        {
            return self.inputs.case(
                semantic_vocabulary::ContentPlaceVersion::Entry,
                root,
                path,
                case,
            );
        }
        let formal_type = formal.structural_type;
        let base = self.inputs.input_place(root, &[])?;
        let (actual, translated_case) = self.translate_case(&base, formal_type, path, case)?;
        self.held_at(&actual)?.case_of(&actual, translated_case)
    }
}

#[cfg(test)]
mod tests {
    use terminal_check_tables::obligations::ObligationKind;

    fn judge(source: &str) -> Vec<crate::RouteVerdict> {
        crate::test_pipeline::judge_compilation_source(source, None)
    }

    #[test]
    fn returned_reference_and_holder_alignment_guarantees_hold_across_calls() {
        let direct = r#"
            machine forward<'s>(cell: @'s u64) -> @'s u64
            requires align_of(cell) >= 4u64
            ensures align_of(result) >= 4u64 {
                cell
            }
            public machine caller<'s>(cell: @'s u64) -> u64
            requires align_of(cell) >= 4u64
            ensures result >= BOUND {
                let r: @'s u64 = forward(cell);
                align_of(r)
            }
        "#;
        let direct_ok = judge(&direct.replace("BOUND", "4u64"));
        assert!(
            direct_ok
                .iter()
                .all(|verdict| matches!(verdict, crate::RouteVerdict::Accepted(_))),
            "returned reference alignment ensures should flow to caller: {direct_ok:?}"
        );
        let direct_bad = judge(&direct.replace("BOUND", "8u64"));
        assert!(
            direct_bad.iter().any(|verdict| matches!(
                verdict,
                crate::RouteVerdict::Rejected { unproved, .. }
                    if unproved
                        .iter()
                        .any(|row| matches!(row.kind, ObligationKind::NormalGuarantee { .. }))
            )),
            "stronger caller bound must reject at NormalGuarantee: {direct_bad:?}"
        );

        let wrapped = r#"
            public data Holder<'s> {
                cell: @'s u64;
            }
            machine wrap<'s>(cell: @'s u64, other: @'s u64) -> Holder<'s>
            requires align_of(cell) >= 4u64
            ensures align_of(result.cell) >= 4u64 {
                Holder { cell: CHOSEN }
            }
            public machine caller<'s>(cell: @'s u64, other: @'s u64) -> u64
            requires align_of(cell) >= 4u64
            ensures result >= 4u64 {
                align_of(wrap(cell, other).cell)
            }
        "#;
        let wrapped_ok = judge(&wrapped.replace("CHOSEN", "cell"));
        assert!(
            wrapped_ok
                .iter()
                .all(|verdict| matches!(verdict, crate::RouteVerdict::Accepted(_))),
            "returned holder reference alignment ensures should flow to caller: {wrapped_ok:?}"
        );
        let wrapped_bad = judge(&wrapped.replace("CHOSEN", "other"));
        assert!(
            wrapped_bad.iter().any(|verdict| matches!(
                verdict,
                crate::RouteVerdict::Rejected { unproved, .. }
                    if unproved
                        .iter()
                        .any(|row| matches!(row.kind, ObligationKind::NormalGuarantee { .. }))
            )),
            "returning an unguarded reference field must reject at NormalGuarantee: {wrapped_bad:?}"
        );
    }
}
