use super::super::*;

/// Input substitution and returned storage share the existing clause binding
/// interface. The result uses its actual returned storage, and borrowed inputs
/// use their captured storage at completion. Owned inputs and explicit entry
/// reads keep the input observation. All use the same checked storage walk.
pub(crate) struct Returned<'s, 'a, Inputs> {
    pub(in crate::storage::places) inputs: Inputs,
    pub(in crate::storage::places) input_formals:
        &'s [terminal_psi::StructuralParameterDeclaration],
    pub(in crate::storage::places) storage: &'s Storage<'a>,
    pub(in crate::storage::places) tables: &'s MachineTables,
    pub(in crate::storage::places) structural: Option<(PlaceId, StructuralTypeId, Lineage)>,
    pub(in crate::storage::places) scalar: Option<(ValueId, ValueId)>,
    pub(in crate::storage::places) point: ProgramPoint,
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
    pub(in crate::storage::places) fn formal_access(
        &self,
        root: PlaceId,
    ) -> Result<terminal_psi::StructuralAccess, crate::Unbound> {
        terminal_psi::StructuralParameterDeclaration::find_by_place(self.input_formals, root)
            .map(|formal| formal.access)
            .ok_or(crate::Unbound::Unsupported(
                "a completion clause names storage that is no formal",
            ))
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
        let mut full = Vec::with_capacity(path.len() + 1);
        full.extend_from_slice(path);
        full.push(CanonicalStructuralPathSegment::Case(case));
        let Some(actual_type) = self.storage.projection_type(actual, self.concerns) else {
            return Err(crate::Unbound::Unsupported(
                "a contract projection has no corresponding case on the actual storage",
            ));
        };
        let translated = terminal_semantics::call_projection::translate(
            self.storage.types,
            *formal_type,
            actual_type,
            &full,
        )
        .ok_or(crate::Unbound::Unsupported(
            "a contract projection has no corresponding case on the actual storage",
        ))?;
        let Some((CanonicalStructuralPathSegment::Case(translated_case), prefix)) =
            translated.split_last()
        else {
            return Err(crate::Unbound::Unsupported(
                "a contract projection has no corresponding case on the actual storage",
            ));
        };
        Ok(Some((extended(actual.clone(), prefix)?, *translated_case)))
    }

    pub(in crate::storage::places) fn owned_inputs(
        &mut self,
        root: PlaceId,
    ) -> Result<&mut Inputs, crate::Unbound> {
        if self.formal_access(root)? != terminal_psi::StructuralAccess::Owned {
            return Err(crate::Unbound::Unsupported(
                "borrowed completion storage has no post-call observation",
            ));
        }
        Ok(&mut self.inputs)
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
                let actual_type = self.storage.projection_type(&actual, self.concerns).ok_or(
                    crate::Unbound::Unsupported(
                        "a contract projection has no corresponding field on the actual storage",
                    ),
                )?;
                terminal_semantics::call_projection::translate(
                    self.storage.types,
                    formal_type,
                    actual_type,
                    subject.path(),
                )
                .ok_or(crate::Unbound::Unsupported(
                    "a contract projection has no corresponding field on the actual storage",
                ))?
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
                        .map(super::call_observations::canonical_segment)
                        .collect::<Option<Vec<_>>>()
                    {
                        return Ok(semantic_vocabulary::StructuralCaseSubject::new(
                            origin.root,
                            path,
                        ));
                    }
                }
                _ => {}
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
            if self.tables.values.get(actual).map(|row| row.scalar_type) != Some(scalar_type) {
                return Err(crate::Unbound::Unsupported(
                    "returned scalar type differs from its contract",
                ));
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
                return Err(crate::Unbound::Unsupported(
                    "a result has no invocation-entry contents",
                ));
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
        let subject = terminal_check_tables::program::self_place()
            .ok_or(crate::Unbound::Unsupported("data subject identity"))?;
        self.held_at(&actual)?.field(
            semantic_vocabulary::ContentPlaceVersion::Current,
            subject,
            &[],
            scalar_type,
        )
    }
    fn structural_read(
        &mut self,
        root: PlaceId,
        path: &[semantic_vocabulary::ScalarReadProjection],
        ty: ScalarType,
    ) -> Result<ScalarTerm, Self::Error> {
        if let Some((semantic_vocabulary::ScalarReadProjection::Alignment, _)) = path.split_last() {
            if self
                .structural
                .as_ref()
                .is_some_and(|(declared, _, _)| *declared == root)
            {
                return Err(crate::Unbound::Unproved(
                    "the returned storage needs its own alignment correspondence",
                ));
            }
            // A loan keeps its location through completion. The input binding
            // accepts the correspondence only if the selected address is stable.
            return self.inputs.structural_read(root, path, ty);
        }
        // The selectors have already been substituted into this activation.
        // Resolve the returned storage or the actual borrowed input at completion.
        let (actual, shared_input) = if let Some(result) = self.result_place(root) {
            (result.clone(), false)
        } else {
            let access = self.formal_access(root)?;
            if access == StructuralAccess::Owned {
                return self.inputs.structural_read(root, path, ty);
            }
            if !terminal_psi::structural_access_covers(access, StructuralAccess::SharedBorrow) {
                return Err(crate::Unbound::Unsupported(
                    "a clause reads a write-only input",
                ));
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
        .and_then(|leaf| self.held_at(&leaf)?.observation(&leaf, ty));
        match observed {
            Err(crate::Unbound::Unproved(_)) if shared_input => {
                self.inputs.structural_read(root, path, ty)
            }
            other => other,
        }
    }

    fn field_alternatives(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: ScalarType,
    ) -> Result<Vec<ScalarTerm>, crate::Unbound> {
        if let Some(actual) = self.result_projection(root, path)? {
            if version == semantic_vocabulary::ContentPlaceVersion::Entry {
                return Err(crate::Unbound::Unsupported(
                    "a result has no invocation-entry contents",
                ));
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
    /// A shared input view shows at completion the bytes it showed at entry:
    /// nothing writes through a shared borrow.
    fn byte_predicate(
        &mut self,
        predicate: semantic_vocabulary::ByteSequencePredicate,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
    ) -> Result<ScalarTerm, crate::Unbound> {
        if let Some(actual) = self.result_projection(root, path)? {
            let subject = terminal_check_tables::program::self_place()
                .ok_or(crate::Unbound::Unsupported("data subject identity"))?;
            return self
                .held_at(&actual)?
                .byte_predicate(predicate, subject, &[]);
        }
        if self.formal_access(root)? != terminal_psi::StructuralAccess::SharedBorrow {
            return Err(crate::Unbound::Unsupported(
                "a byte predicate at completion of other than a shared input view",
            ));
        }
        self.inputs.byte_predicate(predicate, root, path)
    }
    fn case(
        &mut self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        case: StructuralCaseId,
    ) -> Result<crate::CaseAnswer, crate::Unbound> {
        if let Some((actual, translated_case)) = self.result_case(root, path, case)? {
            let subject = terminal_check_tables::program::self_place()
                .ok_or(crate::Unbound::Unsupported("data subject identity"))?;
            return self.held_at(&actual)?.case(subject, &[], translated_case);
        }
        self.owned_inputs(root)?.case(root, path, case)
    }
}

impl<'a> Storage<'a> {
    /// Body-derived facts about the extent of a returned element view at one
    /// normal exit: its literal length, or that it is as long as a scalar
    /// formal or a view formal (`result.length == selected.length`). A
    /// helper that returns a view it was given, or a window of literal
    /// extent, lets its caller keep that length across the call. Each fact
    /// is checked like `structural_return_facts`.
    pub(crate) fn view_return_extent_facts(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        exit: EdgeId,
        declared_place: PlaceId,
        declared_type: StructuralTypeId,
    ) -> Checked<Vec<Proposition>> {
        let concerns = Construct::Edge(exit);
        let is_view = |structural_type| {
            self.declaration(structural_type, concerns)
                .is_ok_and(|declaration| {
                    matches!(declaration.shape, StructuralTypeShape::ElementView { .. })
                })
        };
        if !is_view(declared_type) {
            return Ok(Vec::new());
        }
        let view_formals: Vec<PlaceId> = self
            .lowered
            .structural_parameters
            .iter()
            .filter(|formal| formal.place != declared_place && is_view(formal.structural_type))
            .map(|formal| formal.place)
            .collect();
        let count =
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                .expect("u64 is valid");
        let name = |root| ScalarTerm::ViewExtent {
            root,
            path: Vec::new(),
            scalar_type: count,
        };
        let mut returned = self.at_return(references, tables, exit, concerns)?;
        let Ok(extent) = crate::Bindings::extent(&mut returned, declared_place, &[], count) else {
            return Ok(Vec::new());
        };
        let mut facts = Vec::new();
        match &extent {
            ScalarTerm::Integer { .. } => {
                facts.push(Proposition::Equal(name(declared_place), extent.clone()));
            }
            ScalarTerm::Value { id, scalar_type }
                if self
                    .lowered
                    .parameters
                    .iter()
                    .any(|formal| formal.id == *id && formal.scalar_type == *scalar_type) =>
            {
                facts.push(Proposition::Equal(name(declared_place), extent.clone()));
            }
            _ => {}
        }
        for formal in view_formals {
            if crate::Bindings::extent(&mut returned, formal, &[], count)
                .is_ok_and(|formal_extent| formal_extent == extent)
            {
                facts.push(Proposition::Equal(name(declared_place), name(formal)));
            }
        }
        Ok(facts)
    }

    /// Body-derived facts about a returned record/sum or exclusive-borrow
    /// formal at one normal exit, stated on `declared_place` and the machine's
    /// scalar formals. Each fact is later checked by `NormalGuarantee` and
    /// `formation::contract` before entering the local call summary.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn structural_return_facts(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        exit: EdgeId,
        declared_place: PlaceId,
        declared_type: StructuralTypeId,
        returned: PlaceId,
        allow_sum_case: bool,
    ) -> Checked<Vec<Proposition>> {
        let concerns = Construct::Edge(exit);
        let (block, up_to) = self.graph.locate(ProgramPoint::Edge(exit))?;
        let declaration = self.declaration(declared_type, concerns)?;
        let resolve_summary_value = |term: ScalarTerm| -> Option<ScalarTerm> {
            match term {
                ScalarTerm::Integer { .. } | ScalarTerm::Boolean(_) => Some(term),
                ScalarTerm::Value { id, scalar_type } => {
                    if self
                        .lowered
                        .parameters
                        .iter()
                        .any(|formal| formal.id == id && formal.scalar_type == scalar_type)
                    {
                        return Some(ScalarTerm::Value { id, scalar_type });
                    }
                    let ValueOrigin::Operation(producer) = tables.values.get(id)?.origin else {
                        return None;
                    };
                    let operation = self.lowered.operation(producer)?;
                    if let ScalarType::Integer(integer) = scalar_type
                        && let Some((_, literal)) =
                            terminal_semantics::scalar_operation_literal(operation, id)
                    {
                        return Some(ScalarTerm::Integer {
                            scalar_type: integer,
                            value: literal,
                        });
                    }
                    if scalar_type == ScalarType::Boolean
                        && let OperationKind::BooleanConstant { value } = operation.kind
                    {
                        return Some(ScalarTerm::Boolean(value));
                    }
                    None
                }
                _ => None,
            }
        };
        let mut facts = Vec::new();
        let collect_leaf = |segments: Vec<Segment>,
                            path: Vec<CanonicalStructuralPathSegment>,
                            scalar_type: ScalarType,
                            references: &mut DescriptorAnalysis<'a>,
                            facts: &mut Vec<Proposition>|
         -> Checked<()> {
            if !matches!(scalar_type, ScalarType::Integer(_) | ScalarType::Boolean) {
                return Ok(());
            }
            let leaf = Lineage {
                root: returned,
                segments,
            };
            let mut budget = self.snapshot_budget();
            let reached = self.reaching(
                references,
                tables,
                Asked::Contents(&leaf),
                (block, up_to),
                &mut budget,
                concerns,
            )?;
            let Some((held, held_type)) = self.reached_scalar_term(tables, reached, concerns)?
            else {
                return Ok(());
            };
            if held_type != scalar_type {
                return Ok(());
            }
            let Some(held) = resolve_summary_value(held) else {
                return Ok(());
            };
            let field_term = match scalar_type {
                ScalarType::Integer(scalar_type) => ScalarTerm::IntegerField {
                    version: semantic_vocabulary::ContentPlaceVersion::Current,
                    root: declared_place,
                    path,
                    scalar_type,
                },
                ScalarType::Boolean => ScalarTerm::BooleanField {
                    version: semantic_vocabulary::ContentPlaceVersion::Current,
                    root: declared_place,
                    path,
                },
                _ => return Ok(()),
            };
            let fact = Proposition::Equal(field_term, held);
            if !facts.contains(&fact) {
                facts.push(fact);
            }
            Ok(())
        };
        const MAX_INLINE_RECORD_DEPTH: usize = 4;
        let mut work = Vec::new();
        if let StructuralTypeShape::PrimitiveScalar(scalar_type) = &declaration.shape {
            collect_leaf(Vec::new(), Vec::new(), *scalar_type, references, &mut facts)?;
        }
        if let Some(fields) = declaration.shape.direct_fields() {
            work.push((Vec::new(), Vec::new(), fields, 0usize));
        }
        if allow_sum_case && let Some(cases) = declaration.shape.sum_cases() {
            let root = Lineage {
                root: returned,
                segments: Vec::new(),
            };
            let mut budget = self.snapshot_budget();
            if let Reached::Case(case_id) = self.reaching(
                references,
                tables,
                Asked::Case(&root, None),
                (block, up_to),
                &mut budget,
                concerns,
            )? && let Some(case) = cases.iter().find(|case| case.id == case_id)
            {
                let membership = Proposition::StructuralCaseMembership {
                    subject: semantic_vocabulary::StructuralCaseSubject::new(
                        declared_place,
                        Vec::new(),
                    ),
                    case: case_id,
                };
                facts.push(membership);
                work.push((
                    vec![Segment::Case(case_id)],
                    vec![CanonicalStructuralPathSegment::Case(case_id)],
                    case.fields.as_slice(),
                    0usize,
                ));
            }
        }
        while let Some((storage_prefix, canonical_prefix, fields, depth)) = work.pop() {
            for field in fields {
                if field.relevance.is_erased() {
                    continue;
                }
                let mut segments = storage_prefix.clone();
                segments.push(Segment::Field(field.id));
                let mut path = canonical_prefix.clone();
                path.push(CanonicalStructuralPathSegment::Field(field.id));
                if let Some(scalar_type) = field.field_type.scalar_type() {
                    collect_leaf(segments, path, scalar_type, references, &mut facts)?;
                } else if depth < MAX_INLINE_RECORD_DEPTH
                    && let terminal_psi::StructuralFieldType::Structural(nested_type) =
                        field.field_type
                    && let Ok(nested) = self.declaration(nested_type, concerns)
                    && let Some(nested_fields) = nested.shape.direct_fields()
                {
                    work.push((segments, path, nested_fields, depth + 1));
                }
            }
        }
        Ok(facts)
    }
}
