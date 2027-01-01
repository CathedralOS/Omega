// Clause-level logical storage observation naming during lowering.

use super::*;

impl Lowering<'_> {
    /// Name the caller's storage at the proof argument. This path walk cannot
    /// emit an operation or turn an unevaluated index or temporary into a value.
    pub(in crate::lower) fn erased_referent(
        &mut self,
        argument: &crate::body::Expression,
        field: Option<semantic_vocabulary::StructuralFieldId>,
        scalar: ScalarType,
    ) -> Checked<ScalarTerm> {
        use super::super::{Bound, Step};
        use crate::body::{ExpressionKind, ValueType};
        let ExpressionKind::Borrow { place, .. } = &argument.kind else {
            return Err(self.internal("erased reference argument lost its shared borrow"));
        };
        let mut prefix: Vec<_> = field
            .map(CanonicalStructuralPathSegment::Field)
            .into_iter()
            .collect();
        let mut current = place.as_ref();
        let slot = loop {
            match &current.kind {
                ExpressionKind::Slot(slot) => break *slot,
                ExpressionKind::Referent(descriptor) => {
                    prefix.push(CanonicalStructuralPathSegment::Referent);
                    current = descriptor;
                }
                ExpressionKind::Field { base, field } => {
                    let Some(ValueType::Record(owner, ..)) = base.result else {
                        return Err(self.internal("erased projection has no owner"));
                    };
                    let field = self
                        .declared(Step::Field {
                            owner,
                            field: *field,
                        })?
                        .id;
                    prefix.push(CanonicalStructuralPathSegment::Field(field));
                    current = base;
                }
                _ => {
                    return Err(crate::refuse(
                        self.id,
                        Construct::Machine,
                        crate::Unserved::Expression(
                            "erased reference needs a statically named place",
                        ),
                    ));
                }
            }
        };
        let bound = *self.slot_mut(slot)?;
        if prefix.is_empty() && matches!(bound, Some(Bound::Scalar(_) | Bound::Erased(_))) {
            return Ok(self.witness(current)?.term(&self.erased_applications));
        }
        if let Some(Bound::ErasedRecord(first)) = bound
            && let [CanonicalStructuralPathSegment::Field(field)] = prefix.as_slice()
            && let ValueType::Record(owner, ..) = self.slot_type(slot)?
            && let crate::StorageShape::Record(fields) = &self.record_type(owner)?.shape
            && let Some(offset) = fields.iter().position(|declared| declared.id == *field)
        {
            let id = semantic_vocabulary::ValueId::new(first.get() + offset as u64)
                .ok_or_else(|| self.internal("erased referent field identity overflow"))?;
            return Ok(ScalarTerm::Value {
                id,
                scalar_type: scalar,
            });
        }
        let (mut root, mut path) = match bound {
            Some(Bound::Home(root) | Bound::Record(root)) => (root, Vec::new()),
            Some(Bound::Observed(index)) => {
                let (root, segments) = self.lineage(self.observed[index].place())?;
                let mut path = Vec::with_capacity(segments.len());
                for segment in segments {
                    path.push(match segment {
                        Segment::Field(field) => CanonicalStructuralPathSegment::Field(field),
                        Segment::Case(case) => CanonicalStructuralPathSegment::Case(case),
                        Segment::FixedIndex(index) => {
                            CanonicalStructuralPathSegment::FixedIndex(index)
                        }
                        Segment::Referent => CanonicalStructuralPathSegment::Referent,
                        _ => {
                            return Err(crate::refuse(
                                self.id,
                                Construct::Machine,
                                crate::Unserved::Expression(
                                    "erased reference with a dynamic projection",
                                ),
                            ));
                        }
                    });
                }
                (root, path)
            }
            _ => {
                return Err(crate::refuse(
                    self.id,
                    Construct::Machine,
                    crate::Unserved::Expression("erased reference has no established backing"),
                ));
            }
        };
        path.extend(prefix.into_iter().rev());
        // Last-use planning can release a named descriptor immediately when
        // the only remaining use is in a proof. The logical observation names
        // the place lent, whose value and availability are checked at the call.
        if path.first() == Some(&CanonicalStructuralPathSegment::Referent)
            && let Some(lender) = self.direct_shared_lender(root)
        {
            root = lender;
            path.remove(0);
        }
        let mut exact = self.exact_root(root)?;
        for segment in &path {
            exact = self.project(exact, projection(*segment))?;
        }
        self.name_contents(exact, ValueType::plain(scalar))?;
        match scalar {
            ScalarType::BooleanBits(width) => Ok(ScalarTerm::BooleanField {
                version: semantic_vocabulary::ContentPlaceVersion::Current,
                root,
                path,
                width,
            }),
            ScalarType::Integer(integer) => Ok(ScalarTerm::integer_field_path(root, path, integer)),
            ScalarType::IeeeFloat(format) => {
                Ok(ScalarTerm::ieee_float_field_path(root, path, format))
            }
            ScalarType::UnsizedBoolean => Err(crate::refuse(
                self.id,
                Construct::Machine,
                crate::Unserved::Expression("erased reference to an unsized bool field"),
            )),
            ScalarType::Callable(_) => Err(crate::refuse(
                self.id,
                Construct::Machine,
                crate::Unserved::Expression("erased reference to a callable value"),
            )),
        }
    }

    /// The direct shared borrow still has its original lender in this block
    /// when nothing since formation has read, exposed, or written storage.
    /// Other descriptor flows keep their ordinary place and lifetime checks.
    fn direct_shared_lender(&self, descriptor: PlaceId) -> Option<PlaceId> {
        let (kind, _) = self.roots.get(descriptor)?;
        let (producer, _) = kind.as_operation_result()?;
        let operations = &self.blocks.get(self.current?)?.operations;
        // Structural producers are emitted directly into their draft block.
        let mut after = operations.iter().rev();
        let formation = after.find(|operation| {
            if operation.id == producer {
                return true;
            }
            let mut uses_storage = false;
            operation
                .kind
                .visit_storage_uses_with_arguments(|_| true, |_, _| uses_storage = true);
            uses_storage
        })?;
        if formation.id != producer {
            return None;
        }
        let OperationKind::EstablishReference {
            source,
            storage: None,
        } = &formation.kind
        else {
            return None;
        };
        (source.access == StructuralAccess::SharedBorrow && source.path.is_empty())
            .then_some(source.place)
    }

    pub(in crate::lower) fn name_clause_contents(
        &mut self,
        clause: &Proposition,
        bindings: &[(PlaceId, ExactPlaceId)],
        result: Option<PlaceId>,
    ) -> Checked<()> {
        self.name_call_clause_contents(clause, bindings, result, &[], &[])
    }

    pub(in crate::lower) fn name_call_clause_contents(
        &mut self,
        clause: &Proposition,
        bindings: &[(PlaceId, ExactPlaceId)],
        result: Option<PlaceId>,
        argument_types: &[Option<(StructuralTypeId, StructuralTypeId)>],
        literal_scalars: &[(
            semantic_vocabulary::ValueId,
            semantic_vocabulary::IntegerValue,
        )],
    ) -> Checked<()> {
        self.name_observations(
            &Observation::in_call_clause(clause, literal_scalars),
            bindings,
            result,
            argument_types,
        )?;
        self.name_tested_cases(clause, bindings, result, argument_types)?;
        self.name_identity_subjects(clause, bindings, result, argument_types)
    }

    /// Name any scalar leaves (including fixed-index array elements) and
    /// tested sum cases of a structural call result observed by the callee's
    /// postconditions.
    pub(in crate::lower) fn name_result_clause_contents(
        &mut self,
        clause: &Proposition,
        result_place: PlaceId,
        actual: ExactPlaceId,
        result_types: Option<(StructuralTypeId, StructuralTypeId)>,
    ) -> Checked<()> {
        let observations: Vec<Observation> = Observation::in_clause(clause)
            .into_iter()
            .filter(|observation| observation.root == result_place)
            .collect();
        if !observations.is_empty() {
            self.name_observations(
                &observations,
                &[(result_place, actual)],
                None,
                &[result_types],
            )?;
        }
        self.name_tested_cases(clause, &[(result_place, actual)], None, &[result_types])?;
        self.name_identity_subjects(clause, &[(result_place, actual)], None, &[result_types])
    }

    /// Intern projected subjects named by typed `DeclarationIdentity` clauses
    /// so storage whole-input tracing can name those exact call projections
    /// through subsequent copies and identity-preserving calls.
    fn name_identity_subjects(
        &mut self,
        clause: &Proposition,
        bindings: &[(PlaceId, ExactPlaceId)],
        result: Option<PlaceId>,
        argument_types: &[Option<(StructuralTypeId, StructuralTypeId)>],
    ) -> Checked<()> {
        if self.structural_types.is_empty() {
            return Ok(());
        }
        let mut pending = vec![clause];
        while let Some(clause) = pending.pop() {
            match clause {
                Proposition::Conjunction(parts) | Proposition::Disjunction(parts) => {
                    pending.extend(parts.iter().rev());
                }
                Proposition::Implication {
                    premise,
                    conclusion,
                } => {
                    pending.push(conclusion);
                    pending.push(premise);
                }
                Proposition::IsMere(inner)
                | Proposition::Squash(inner)
                | Proposition::Boxed(inner)
                | Proposition::Universal { body: inner, .. } => pending.push(inner),
                Proposition::DeclarationIdentity(identity) => {
                    for value in &identity.values {
                        let semantic_vocabulary::ClauseOperand::Input(subject) = &value.operand
                        else {
                            continue;
                        };
                        if Some(subject.root()) == result || subject.path().is_empty() {
                            continue;
                        }
                        let Some((position, &(_, mut leaf))) = bindings
                            .iter()
                            .enumerate()
                            .find(|(_, (formal, _))| *formal == subject.root())
                        else {
                            continue;
                        };
                        let mut path = subject.path().to_vec();
                        if let Some(&Some((formal, actual))) = argument_types.get(position)
                            && formal != actual
                        {
                            let Some(translated) = terminal_semantics::call_projection::translate(
                                self.structural_types,
                                formal,
                                actual,
                                &path,
                            ) else {
                                continue;
                            };
                            path = translated;
                        }
                        for segment in path {
                            leaf = self.project(leaf, projection(segment))?;
                        }
                    }
                }
                Proposition::Truth
                | Proposition::Falsehood
                | Proposition::Atom(_)
                | Proposition::CpuSupports(_)
                | Proposition::Equal(..)
                | Proposition::LessThan(..)
                | Proposition::LessOrEqual(..)
                | Proposition::IntegerMathEqual(..)
                | Proposition::IntegerMathLessThan(..)
                | Proposition::IntegerMathLessOrEqual(..)
                | Proposition::IeeeFloatComparison { .. }
                | Proposition::ScalarIeeeFloatComparison { .. }
                | Proposition::StructuralCaseMembership { .. }
                | Proposition::ContentConservation(_)
                | Proposition::FloatIntegerConversion(_)
                | Proposition::IeeeFloatIntegerExact { .. }
                | Proposition::IntegerIeeeFloatExact { .. }
                | Proposition::PortWritten { .. }
                | Proposition::ModelSpecificWritten { .. } => {}
            }
        }
        Ok(())
    }

    /// A clause observes the tag at its exact projected place, including when
    /// the body never reads that field.
    fn name_tested_cases(
        &mut self,
        clause: &Proposition,
        bindings: &[(PlaceId, ExactPlaceId)],
        result: Option<PlaceId>,
        argument_types: &[Option<(StructuralTypeId, StructuralTypeId)>],
    ) -> Checked<()> {
        // A callable header has no body storage or snapshot names to publish.
        if self.structural_types.is_empty() {
            return Ok(());
        }
        let mut pending = vec![clause];
        while let Some(clause) = pending.pop() {
            match clause {
                Proposition::Conjunction(parts) | Proposition::Disjunction(parts) => {
                    pending.extend(parts.iter().rev())
                }
                Proposition::Implication {
                    premise,
                    conclusion,
                } => {
                    pending.push(conclusion);
                    pending.push(premise);
                }
                Proposition::IsMere(inner)
                | Proposition::Squash(inner)
                | Proposition::Boxed(inner)
                | Proposition::Universal { body: inner, .. } => pending.push(inner),
                Proposition::StructuralCaseMembership { subject, .. }
                    if Some(subject.root()) != result =>
                {
                    let Some((position, &(_, mut leaf))) = bindings
                        .iter()
                        .enumerate()
                        .find(|(_, (formal, _))| *formal == subject.root())
                    else {
                        continue;
                    };
                    let mut path = subject.path().to_vec();
                    let sum = if let Some(&Some((formal, actual))) = argument_types.get(position) {
                        if formal != actual {
                            path = terminal_semantics::call_projection::translate(
                                self.structural_types,
                                formal,
                                actual,
                                &path,
                            )
                            .ok_or_else(|| {
                                self.internal("case test has no corresponding actual field")
                            })?;
                        }
                        match self.structural_type_index {
                            Some(type_index) => terminal_semantics::canonical_structural_path_tip(
                                type_index, actual, &path,
                            ),
                            None => terminal_semantics::canonical_structural_path_tip(
                                self.structural_types.iter(),
                                actual,
                                &path,
                            ),
                        }
                    } else {
                        let (root, segments) = self.lineage(leaf)?;
                        let Some(&(_, carrier)) = self.roots.get(root) else {
                            continue;
                        };
                        let prefix = segments
                            .into_iter()
                            .map(|segment| match segment {
                                Segment::Field(field_id) => {
                                    Some(CanonicalStructuralPathSegment::Field(field_id))
                                }
                                Segment::Case(case_id) => {
                                    Some(CanonicalStructuralPathSegment::Case(case_id))
                                }
                                Segment::FixedIndex(fixed_index) => {
                                    Some(CanonicalStructuralPathSegment::FixedIndex(fixed_index))
                                }
                                Segment::Referent => Some(CanonicalStructuralPathSegment::Referent),
                                _ => None,
                            })
                            .collect::<Option<Vec<_>>>();
                        let Some(mut exact) = prefix else { continue };
                        exact.extend_from_slice(&path);
                        match self.structural_type_index {
                            Some(type_index) => terminal_semantics::canonical_structural_path_tip(
                                type_index, carrier, &exact,
                            ),
                            None => terminal_semantics::canonical_structural_path_tip(
                                self.structural_types.iter(),
                                carrier,
                                &exact,
                            ),
                        }
                    }
                    .ok_or_else(|| self.internal("a tested case has no declared sum type"))?
                    .id;
                    for segment in path {
                        leaf = self.project(leaf, projection(segment))?;
                    }
                    self.initial_case(leaf, sum)?;
                }
                Proposition::Truth
                | Proposition::Falsehood
                | Proposition::Atom(_)
                | Proposition::CpuSupports(_)
                | Proposition::Equal(..)
                | Proposition::LessThan(..)
                | Proposition::LessOrEqual(..)
                | Proposition::IntegerMathEqual(..)
                | Proposition::IntegerMathLessThan(..)
                | Proposition::IntegerMathLessOrEqual(..)
                | Proposition::IeeeFloatComparison { .. }
                | Proposition::ScalarIeeeFloatComparison { .. }
                | Proposition::StructuralCaseMembership { .. }
                | Proposition::ContentConservation(_)
                | Proposition::FloatIntegerConversion(_)
                | Proposition::IeeeFloatIntegerExact { .. }
                | Proposition::IntegerIeeeFloatExact { .. }
                | Proposition::DeclarationIdentity(_)
                | Proposition::PortWritten { .. }
                | Proposition::ModelSpecificWritten { .. } => {}
            }
        }
        Ok(())
    }

    pub(in crate::lower::places) fn name_observations(
        &mut self,
        observations: &[Observation],
        bindings: &[(PlaceId, ExactPlaceId)],
        result: Option<PlaceId>,
        argument_types: &[Option<(StructuralTypeId, StructuralTypeId)>],
    ) -> Checked<()> {
        for observation in observations {
            let root = observation.root;
            // The declared output is not an invocation input. Its actual
            // returned storage is observed at the exit, not named as an
            // entry snapshot of an unavailable result.
            if Some(root) == result {
                continue;
            }
            let Some((position, &(_, mut leaf))) = bindings
                .iter()
                .enumerate()
                .find(|(_, (formal, _))| *formal == root)
            else {
                return Err(self.internal("a contract observation has no structural subject"));
            };
            let translated;
            let path = if let Some(Some((formal_type, actual_type))) = argument_types.get(position)
                && formal_type != actual_type
            {
                translated = terminal_semantics::call_projection::translate(
                    self.structural_types,
                    *formal_type,
                    *actual_type,
                    &observation.path,
                )
                .ok_or_else(|| {
                    self.internal(
                        "a call contract projection is absent from the actual storage type",
                    )
                })?;
                &translated
            } else {
                &observation.path
            };
            if !self.path_has_valid_fixed_indices(leaf, path)? {
                continue;
            }
            for &segment in path {
                leaf = self.project(leaf, projection(segment))?;
            }
            if observation.extent {
                leaf = self.project(leaf, Segment::Extent)?;
            }
            self.initial_content(leaf, observation.scalar_type)?;
        }
        Ok(())
    }

    fn path_has_valid_fixed_indices(
        &self,
        leaf: ExactPlaceId,
        path: &[CanonicalStructuralPathSegment],
    ) -> Checked<bool> {
        if !path
            .iter()
            .any(|segment| matches!(segment, CanonicalStructuralPathSegment::FixedIndex(_)))
        {
            return Ok(true);
        }
        let (root, base_segments) = self.lineage(leaf)?;
        let Some(&(_, root_type)) = self.roots.get(root) else {
            return Ok(false);
        };
        let mut full = Vec::with_capacity(base_segments.len() + path.len());
        for segment in base_segments {
            let Some(canonical) = (match segment {
                Segment::Field(id) => Some(CanonicalStructuralPathSegment::Field(id)),
                Segment::Case(id) => Some(CanonicalStructuralPathSegment::Case(id)),
                Segment::FixedIndex(index) => {
                    Some(CanonicalStructuralPathSegment::FixedIndex(index))
                }
                Segment::Referent => Some(CanonicalStructuralPathSegment::Referent),
                Segment::Extent
                | Segment::RuntimeIndex { .. }
                | Segment::AnyElement
                | Segment::RepresentationView { .. }
                | Segment::FixedRange { .. }
                | Segment::UnknownContents => None,
            }) else {
                return Ok(false);
            };
            full.push(canonical);
        }
        let prefix_len = full.len();
        full.extend_from_slice(path);
        for (offset, segment) in path.iter().enumerate() {
            let CanonicalStructuralPathSegment::FixedIndex(index) = *segment else {
                continue;
            };
            let Some(container) = (match self.structural_type_index {
                Some(type_index) => terminal_semantics::canonical_structural_path_tip(
                    type_index,
                    root_type,
                    &full[..prefix_len + offset],
                ),
                None => terminal_semantics::canonical_structural_path_tip(
                    self.structural_types.iter(),
                    root_type,
                    &full[..prefix_len + offset],
                ),
            }) else {
                return Ok(false);
            };
            let within = match container.shape {
                StructuralTypeShape::FixedArray {
                    length: terminal_psi::ArrayExtent::Literal(length),
                    ..
                } => index < length,
                StructuralTypeShape::ByteSequence(
                    terminal_psi::ByteSequenceCarrier::BoundedView { capacity, .. },
                ) => index < capacity,
                StructuralTypeShape::ByteSequence(
                    terminal_psi::ByteSequenceCarrier::BorrowedView { .. },
                )
                | StructuralTypeShape::ElementView { .. } => {
                    // Dynamic views have no per-index descriptor slots in
                    // `terminal-semantics`, so a fixed-index path over a view
                    // cannot resolve through `Storage::backing` when it also
                    // crosses a `Referent`. Leave such observations out of
                    // `StorageContent` so Stage 06 binds them via `entry_read`.
                    !full.contains(&CanonicalStructuralPathSegment::Referent)
                }
                _ => false,
            };
            if !within {
                return Ok(false);
            }
        }
        Ok(true)
    }

    pub(in crate::lower) fn name_clause_structural_reads(
        &mut self,
        machine: &TerminalMachine,
    ) -> Checked<()> {
        // Each predicate is already in its owner's scope. A call-site clause
        // still uses the caller's substitutions and is never imported here.
        let mut indexed = Vec::new();
        let premises = machine
            .contract
            .requires
            .iter()
            .chain(self.outputs.invariants.iter().map(|row| &row.predicate));
        // A postcondition can be the only demand for a cell. Register the
        // path on a readable input so snapshot placement can distinguish
        // its entry value from values supplied by intervening calls. Result
        // paths are named separately against the actual return operand.
        let postconditions = machine.contract.ensures.iter().map(|row| &row.proposition);
        for (clause, at_exit) in premises
            .map(|clause| (clause, false))
            .chain(postconditions.map(|clause| (clause, true)))
        {
            clause.visit_scalar_terms(|term| {
                let ScalarTerm::StructuralRead {
                    root,
                    path,
                    scalar_type,
                    ..
                } = term
                else {
                    return;
                };
                if at_exit
                    && !terminal_psi::StructuralParameterDeclaration::find_by_place(
                        &machine.contract.structural_parameters,
                        *root,
                    )
                    .is_some_and(|formal| {
                        terminal_psi::structural_access_covers(
                            formal.access,
                            terminal_psi::StructuralAccess::SharedBorrow,
                        )
                    })
                {
                    return;
                }
                use semantic_vocabulary::ScalarReadProjection as Read;
                let segments: Option<Vec<_>> = path
                    .iter()
                    .map(|step| {
                        Some(match step {
                            Read::Referent => Segment::Referent,
                            Read::Extent => Segment::Extent,
                            // A location's geometry does not have a writable content version.
                            Read::Alignment => return None,
                            Read::Static(step) => projection(*step),
                            Read::Index(term) => match term.as_ref() {
                                ScalarTerm::Value { id, .. } => {
                                    Segment::RuntimeIndex { selector: *id }
                                }
                                _ => return None,
                            },
                        })
                    })
                    .collect();
                if let Some(segments) = segments {
                    indexed.push((*root, segments, *scalar_type));
                }
            });
        }
        for (root, segments, scalar_type) in indexed {
            let mut leaf = self.exact_root(root)?;
            for step in segments {
                leaf = self.project(leaf, step)?;
            }
            self.initial_content(leaf, scalar_type)?;
        }
        Ok(())
    }

    /// Named qualifications and type defaults name the same current storage
    /// that restoration and entry-premise checks inspect. Drive this inventory
    /// from the places and explicit qualifications this machine actually
    /// observes, instead of expanding unreferenced fixed arrays or sum cases.
    pub(super) fn name_default_observations(
        &mut self,
        subject: PlaceId,
        exact: ExactPlaceId,
        observations: &[Observation],
        prev_leaves: &mut Vec<ExactPlaceId>,
    ) -> Checked<()> {
        let mut prev_segments: &[CanonicalStructuralPathSegment] = &[];
        prev_leaves.clear();
        for observation in observations {
            if observation.root != subject {
                return Err(self.internal("a contract observation has no structural subject"));
            }
            if observation.has_fixed_index
                && !self.path_has_valid_fixed_indices(exact, &observation.path)?
            {
                continue;
            }
            let shared = prev_segments
                .iter()
                .zip(observation.path.iter())
                .take_while(|(left, right)| left == right)
                .count();
            prev_segments = &observation.path;
            prev_leaves.truncate(shared);
            let mut leaf = prev_leaves.last().copied().unwrap_or(exact);
            for &segment in &observation.path[shared..] {
                leaf = self.project(leaf, projection(segment))?;
                prev_leaves.push(leaf);
            }
            if observation.extent {
                leaf = self.project(leaf, Segment::Extent)?;
            }
            self.initial_content(leaf, observation.scalar_type)?;
        }
        Ok(())
    }
}
