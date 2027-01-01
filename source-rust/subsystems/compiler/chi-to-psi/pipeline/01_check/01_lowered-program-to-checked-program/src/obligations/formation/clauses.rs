// Implements `ClauseBindings` for symbolic declaration formation scopes,
// checking scalar reads, index bounds, byte predicates, and partial computations.

use semantic_vocabulary::{
    CanonicalStructuralPathSegment as Segment, ContentPlaceVersion as Version, PlaceId,
    Proposition, ScalarTerm, ScalarType, StructuralCaseId, ValueId,
};
use terminal_psi::StructuralAccess;
use terminal_semantics::CanonicalScalarGoal;
use terminal_semantics::substitution::clauses::ClauseBindings;

use super::scope::{BindingError, Observation, Scope};

impl ClauseBindings for Scope<'_, '_> {
    type Error = BindingError;
    fn requires_complete_terms(&self) -> bool {
        true
    }
    fn validate_float_meaning_source(&mut self, _source: &ScalarTerm) -> Result<(), Self::Error> {
        // Formation checks a symbolic declaration equation. It mints no
        // concrete projection or runtime owner. Actual call imports perform
        // source correspondence after their ordinary argument substitution.
        Ok(())
    }
    fn value(&mut self, id: ValueId, ty: ScalarType) -> Result<ScalarTerm, BindingError> {
        let mut candidates = self
            .inputs
            .iter()
            .copied()
            .chain(self.result.filter(|_| self.completion))
            .filter(|value| value.id == id);
        let value = candidates.next().ok_or(BindingError::Malformed(
            "contract value has no declared input or available result",
        ))?;
        if candidates.next().is_some() || value.scalar_type != ty {
            return Err(BindingError::Malformed(
                "contract value has ambiguous or inconsistent declaration",
            ));
        }
        let ty = self.remap_scalar_type(ty)?;
        self.observe(Observation::Input(id), ty)
    }

    fn projected_identity(
        &mut self,
        subject: &semantic_vocabulary::ProjectedClauseInput,
    ) -> Result<semantic_vocabulary::ProjectedClauseInput, BindingError> {
        use semantic_vocabulary::ScalarReadProjection;
        let (_, root) = self.root(subject.root)?;
        let path: Vec<_> = self
            .subject_prefix
            .iter()
            .copied()
            .map(ScalarReadProjection::from)
            .chain(subject.path.iter().cloned())
            .collect();
        if subject.indices().next().is_some() {
            let scalar =
                terminal_semantics::structural_read_scalar_type(self.type_index, root.ty, &path)
                    .ok_or(BindingError::Malformed(
                        "indexed contract borrow has no readable scalar endpoint",
                    ))?;
            // A borrow must prove the same index bounds as a read. The relation
            // identifies the selected storage by its path.
            self.structural_read(Version::Current, subject.root, &subject.path, scalar)?;
        } else if !path.is_empty() {
            let fixed = path
                .iter()
                .map(ScalarReadProjection::static_segment)
                .collect::<Option<Vec<_>>>()
                .ok_or(BindingError::Malformed(
                    "contract input has no structural path",
                ))?;
            terminal_semantics::canonical_structural_path_tip(self.type_index, root.ty, &fixed)
                .ok_or(BindingError::Malformed(
                    "contract input projection has no declared type",
                ))?;
        }
        Ok(semantic_vocabulary::ProjectedClauseInput {
            root: root.place,
            path,
        })
    }

    fn field(
        &mut self,
        version: Version,
        place: PlaceId,
        path: &[Segment],
        value_type: ScalarType,
    ) -> Result<ScalarTerm, BindingError> {
        let (index, root) = self.root(place)?;
        let path = self.subject_path(path);
        if version == Version::Entry && root.parameter_position.is_none() {
            return Err(BindingError::Malformed(
                "contract result or data subject has no entry observation",
            ));
        }
        // A nominal view element does not prove that the element exists.
        // Fixed arrays carry their extent; open views need a separate bound.
        for (depth, segment) in path.iter().enumerate() {
            if matches!(segment, Segment::FixedIndex(_)) {
                let prefix = terminal_semantics::canonical_structural_path_tip(
                    self.type_index,
                    root.ty,
                    &path[..depth],
                )
                .ok_or(BindingError::Malformed(
                    "contract index lost its exact declared collection",
                ))?;
                if !matches!(
                    prefix.shape,
                    terminal_psi::StructuralTypeShape::FixedArray { .. }
                ) {
                    return Err(BindingError::Malformed(
                        "contract view index needs an established extent observation",
                    ));
                }
            }
        }
        let found =
            terminal_semantics::canonical_primitive_read_type(self.type_index, root.ty, &path)
                .ok_or(BindingError::Malformed(
                    "contract field is not an allowed scalar projection",
                ))?;
        if found != value_type {
            return Err(BindingError::Malformed(
                "contract field scalar type differs from its declaration",
            ));
        }
        // Owned parameters without a referent hop cannot mutate across the call,
        // so even at completion they refer to `Version::Entry`; borrowed or
        // referent-reaching paths can change and use `Version::Current`.
        let live = root.access != StructuralAccess::Owned || path.contains(&Segment::Referent);
        let version = if root.parameter_position.is_some()
            && (!self.completion || !live || version == Version::Entry)
        {
            Version::Entry
        } else {
            Version::Current
        };
        self.observe(
            Observation::Field(version, index, path.into_owned()),
            value_type,
        )
    }

    fn structural_read(
        &mut self,
        version: Version,
        place: PlaceId,
        path: &[semantic_vocabulary::ScalarReadProjection],
        ty: ScalarType,
    ) -> Result<ScalarTerm, BindingError> {
        use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, ScalarReadProjection};
        use terminal_psi::ArrayExtent;
        let (root_index, root) = self.root(place)?;
        if version == Version::Entry && root.parameter_position.is_none() {
            return Err(BindingError::Malformed(
                "contract result or data subject has no entry observation",
            ));
        }
        if version == Version::Entry && root.access == StructuralAccess::WriteOnlyBorrow {
            return Err(BindingError::Violation(
                "an indexed entry observation requires a readable storage root",
            ));
        }
        let path = self
            .subject_prefix
            .iter()
            .copied()
            .map(ScalarReadProjection::from)
            .chain(path.iter().cloned())
            .collect::<Vec<_>>();
        if path.last() == Some(&ScalarReadProjection::Alignment) {
            if root.access == StructuralAccess::WriteOnlyBorrow {
                return Err(BindingError::Violation(
                    "location alignment requires a readable storage root",
                ));
            }
            if path
                .iter()
                .any(|step| matches!(step, ScalarReadProjection::Static(Segment::Case(_))))
            {
                // This scope does not bind an active case. The payload has
                // storage only while its own case is selected.
                return Err(BindingError::Unsupported(
                    "location alignment of a payload needs its active case",
                ));
            }
        }
        let mut indices = Vec::new();
        let actual = terminal_semantics::structural_read_type_with_extents(
            self.type_index,
            root.ty,
            &path,
            |position, extent| indices.push((position, extent)),
        )
        .ok_or(BindingError::Malformed(
            "contract observation has no readable scalar at its indexed path",
        ))?;
        if actual != ty {
            return Err(BindingError::Malformed(
                "indexed contract scalar differs from its declaration",
            ));
        }
        let count = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 is a carrier");
        for (position, extent) in indices {
            let index = match &path[position] {
                ScalarReadProjection::Index(term) => term.as_ref().clone(),
                ScalarReadProjection::Static(Segment::FixedIndex(index)) => ScalarTerm::Integer {
                    scalar_type: count,
                    value: IntegerValue::Unsigned(u128::from(*index)),
                },
                ScalarReadProjection::Referent
                | ScalarReadProjection::Extent
                | ScalarReadProjection::Alignment
                | ScalarReadProjection::Static(_) => {
                    return Err(BindingError::Malformed(
                        "contract collection selector is absent",
                    ));
                }
            };
            let length = match extent {
                Some(ArrayExtent::Literal(length)) => ScalarTerm::Integer {
                    scalar_type: count,
                    value: IntegerValue::Unsigned(u128::from(length)),
                },
                Some(ArrayExtent::Parameter { owner, value }) if owner == self.diagnostic => {
                    let ty = self
                        .inputs
                        .iter()
                        .find(|row| row.id == value)
                        .ok_or(BindingError::Malformed(
                            "indexed contract extent has no declared input",
                        ))?
                        .scalar_type;
                    self.value(value, ty)?
                }
                Some(ArrayExtent::Application(id)) => {
                    let scalar_type = self
                        .module
                        .scalars
                        .scalar_applications
                        .declaration(id)
                        .and_then(|application| application.scalar_type())
                        .ok_or(BindingError::Malformed(
                            "indexed contract extent has no declared application",
                        ))?;
                    ScalarTerm::Application {
                        application: id,
                        scalar_type,
                    }
                }
                Some(ArrayExtent::Parameter { .. }) => {
                    return Err(BindingError::Malformed(
                        "indexed contract extent belongs to a different declaration",
                    ));
                }
                None => {
                    // A descriptor that can be replaced needs its count at
                    // the same observation point as the selected element.
                    let descriptor = path[..position]
                        .iter()
                        .map(|part| match part {
                            ScalarReadProjection::Static(segment) => Some(*segment),
                            ScalarReadProjection::Referent => Some(Segment::Referent),
                            ScalarReadProjection::Extent
                            | ScalarReadProjection::Alignment
                            | ScalarReadProjection::Index(_) => None,
                        })
                        .collect::<Option<Vec<_>>>()
                        .ok_or(BindingError::Unsupported(
                            "indexed descriptor needs its own extent observation",
                        ))?;
                    self.descriptor_extent(version, root_index, root, descriptor, count)?
                }
            };
            self.prove_requirement(
                &terminal_semantics::scalar_index_bound(index, length).ok_or(
                    BindingError::Malformed("contract index has no integer count bound"),
                )?,
                "contract index is not proved within its collection extent",
            )?;
        }
        let live = root.access != StructuralAccess::Owned
            || path.contains(&ScalarReadProjection::Referent);
        let version = if root.parameter_position.is_some()
            && (!self.completion || !live || version == Version::Entry)
        {
            Version::Entry
        } else {
            Version::Current
        };
        self.observe(Observation::Indexed(version, root_index, path), ty)
    }

    fn extent(
        &mut self,
        place: PlaceId,
        path: &[Segment],
        value_type: semantic_vocabulary::IntegerType,
    ) -> Result<ScalarTerm, BindingError> {
        let (index, root) = self.root(place)?;
        let path = self.subject_path(path).into_owned();
        self.descriptor_extent(Version::Current, index, root, path, value_type)
    }

    fn byte_predicate(
        &mut self,
        predicate: semantic_vocabulary::ByteSequencePredicate,
        place: PlaceId,
        path: &[Segment],
    ) -> Result<ScalarTerm, BindingError> {
        let (index, root) = self.root(place)?;
        let path = self.subject_path(path);
        // A declaration shape does not establish a selected case or a view's
        // runtime index. Those partial paths need their own observations.
        for (depth, segment) in path.iter().enumerate() {
            match segment {
                Segment::Case(_) => {
                    return Err(BindingError::Unsupported(
                        "contract byte predicate needs an exact selected case",
                    ));
                }
                Segment::FixedIndex(index) => {
                    let prefix = terminal_semantics::canonical_structural_path_tip(
                        self.type_index,
                        root.ty,
                        &path[..depth],
                    )
                    .ok_or(BindingError::Malformed(
                        "contract byte predicate index has no exact declared collection",
                    ))?;
                    if !matches!(prefix.shape,
                        terminal_psi::StructuralTypeShape::FixedArray { ref length, .. }
                            if length.literal().is_some_and(|length| *index < length))
                    {
                        return Err(BindingError::Violation(
                            "contract byte predicate index needs a closed in-bounds array",
                        ));
                    }
                }
                Segment::Field(_) | Segment::Referent => {}
            }
        }
        // Inline byte fields carry their descriptor on the actual field row;
        // they need not have a separately materialized structural type row.
        let inline = match path.split_last() {
            Some((Segment::Field(field), prefix)) => {
                terminal_semantics::observed_field_declaration(
                    self.type_index,
                    root.ty,
                    prefix,
                    *field,
                )
                .is_some_and(|field| field.field_type.byte_sequence_carrier().is_some())
            }
            _ => false,
        };
        if !inline {
            let declared =
                terminal_semantics::canonical_structural_path_tip(self.type_index, root.ty, &path)
                    .is_some_and(|selected| {
                        terminal_semantics::byte_predicate_carrier(self.type_index, selected.id)
                    });
            if !declared {
                return Err(BindingError::Malformed(
                    "contract byte predicate has no exact byte descriptor or u8 array carrier",
                ));
            }
        }
        // These are private logical observations, never a runtime read or a
        // grant of access. Actual storage availability remains independently
        // checked. Completion cannot reuse an entry predicate of live backing.
        // Owned parameters without a referent hop cannot mutate across the call,
        // so even at completion they refer to `Version::Entry`; borrowed or
        // referent-reaching paths can change and use `Version::Current`.
        let live = root.access != StructuralAccess::Owned || path.contains(&Segment::Referent);
        let version = if root.parameter_position.is_some() && (!self.completion || !live) {
            Version::Entry
        } else {
            Version::Current
        };
        self.observe(
            Observation::BytePredicate(version, index, path.into_owned(), predicate),
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        )
    }

    fn byte_contents(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        place: PlaceId,
        path: &[semantic_vocabulary::ScalarReadProjection],
    ) -> Result<semantic_vocabulary::ByteContentsClauseValue, BindingError> {
        use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, ScalarReadProjection};
        use terminal_psi::ArrayExtent;
        let (root_index, root) = self.root(place)?;
        if root.access == StructuralAccess::WriteOnlyBorrow {
            return Err(BindingError::Violation(
                "contract byte-contents observation requires a readable storage root",
            ));
        }
        if version == Version::Entry && root.parameter_position.is_none() {
            return Err(BindingError::Malformed(
                "contract result or data subject has no entry observation",
            ));
        }
        let path = self
            .subject_prefix
            .iter()
            .copied()
            .map(ScalarReadProjection::from)
            .chain(path.iter().cloned())
            .collect::<Vec<_>>();
        let mut indices = Vec::new();
        let valid = terminal_semantics::structural_read_byte_sequence_carrier_with_extents(
            self.type_index,
            root.ty,
            &path,
            |position, extent| indices.push((position, extent)),
        );
        if valid.is_none() {
            return Err(BindingError::Malformed(
                "contract byte-contents observation has no exact byte descriptor or u8 array carrier",
            ));
        }
        let count = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 is a carrier");
        for (position, extent) in indices {
            let index = match &path[position] {
                ScalarReadProjection::Index(term) => term.as_ref().clone(),
                ScalarReadProjection::Static(Segment::FixedIndex(index)) => ScalarTerm::Integer {
                    scalar_type: count,
                    value: IntegerValue::Unsigned(u128::from(*index)),
                },
                ScalarReadProjection::Referent
                | ScalarReadProjection::Extent
                | ScalarReadProjection::Alignment
                | ScalarReadProjection::Static(_) => {
                    return Err(BindingError::Malformed(
                        "contract collection selector is absent",
                    ));
                }
            };
            let length = match extent {
                Some(ArrayExtent::Literal(length)) => ScalarTerm::Integer {
                    scalar_type: count,
                    value: IntegerValue::Unsigned(u128::from(length)),
                },
                Some(ArrayExtent::Parameter { owner, value }) if owner == self.diagnostic => {
                    let ty = self
                        .inputs
                        .iter()
                        .find(|row| row.id == value)
                        .ok_or(BindingError::Malformed(
                            "indexed contract extent has no declared input",
                        ))?
                        .scalar_type;
                    self.value(value, ty)?
                }
                Some(ArrayExtent::Application(id)) => {
                    let scalar_type = self
                        .module
                        .scalars
                        .scalar_applications
                        .declaration(id)
                        .and_then(|application| application.scalar_type())
                        .ok_or(BindingError::Malformed(
                            "indexed contract extent has no declared application",
                        ))?;
                    ScalarTerm::Application {
                        application: id,
                        scalar_type,
                    }
                }
                Some(ArrayExtent::Parameter { .. }) => {
                    return Err(BindingError::Malformed(
                        "indexed contract extent belongs to a different declaration",
                    ));
                }
                None => {
                    let descriptor = path[..position]
                        .iter()
                        .map(|part| match part {
                            ScalarReadProjection::Static(segment) => Some(*segment),
                            ScalarReadProjection::Referent => Some(Segment::Referent),
                            ScalarReadProjection::Extent
                            | ScalarReadProjection::Alignment
                            | ScalarReadProjection::Index(_) => None,
                        })
                        .collect::<Option<Vec<_>>>()
                        .ok_or(BindingError::Unsupported(
                            "indexed descriptor needs its own extent observation",
                        ))?;
                    self.descriptor_extent(version, root_index, root, descriptor, count)?
                }
            };
            self.prove_requirement(
                &terminal_semantics::scalar_index_bound(index, length).ok_or(
                    BindingError::Malformed("contract index has no integer count bound"),
                )?,
                "contract index is not proved within its collection extent",
            )?;
        }
        let live = root.access != StructuralAccess::Owned
            || path.contains(&ScalarReadProjection::Referent);
        let version = if root.parameter_position.is_some()
            && (!self.completion || !live || version == Version::Entry)
        {
            Version::Entry
        } else {
            Version::Current
        };
        Ok(semantic_vocabulary::ByteContentsClauseValue::Observation {
            version,
            root: place,
            path,
        })
    }

    fn case(
        &mut self,
        requested_version: Version,
        place: PlaceId,
        path: &[Segment],
        case: StructuralCaseId,
    ) -> Result<crate::CaseAnswer, BindingError> {
        let (index, root) = self.root(place)?;
        if requested_version == Version::Entry && root.parameter_position.is_none() {
            return Err(BindingError::Malformed(
                "a result has no invocation-entry contents",
            ));
        }
        let path = self.subject_path(path);
        let selected =
            terminal_semantics::canonical_structural_path_tip(self.type_index, root.ty, &path)
                .ok_or(BindingError::Malformed(
                    "contract case observation has no declared sum",
                ))?;
        let Some(cases) = selected.shape.sum_cases() else {
            return Err(BindingError::Malformed(
                "contract case observation targets a non-sum type",
            ));
        };
        if !cases.iter().any(|declared| declared.id == case) {
            return Err(BindingError::Malformed(
                "contract case observation names an undeclared sum case",
            ));
        }
        // Owned parameters without a referent hop cannot mutate across the call,
        // so even at completion they refer to `Version::Entry`; borrowed or
        // referent-reaching paths can change and use `Version::Current` unless
        // the clause explicitly asks for `Version::Entry` via `old(...)`.
        let live = root.access != StructuralAccess::Owned || path.contains(&Segment::Referent);
        let version = if requested_version == Version::Entry
            || (root.parameter_position.is_some() && (!self.completion || !live))
        {
            Version::Entry
        } else {
            Version::Current
        };
        let ScalarTerm::Value { id, .. } = self.observe(
            Observation::Case(version, index, path.into_owned(), case),
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        )?
        else {
            return Err(BindingError::Malformed(
                "contract case observation lost its logical boolean identity",
            ));
        };
        Ok(crate::CaseAnswer::Named(id))
    }

    fn computed(&mut self, mut term: ScalarTerm) -> Result<ScalarTerm, BindingError> {
        if let ScalarTerm::IntegerExactCast {
            source_type,
            target_type,
            ..
        } = &mut term
        {
            *source_type = self.remap_integer_type(*source_type)?;
            *target_type = self.remap_integer_type(*target_type)?;
        }
        // The result's carrier range is unavailable while proving formation.
        // Only the already formed operands can justify the new computation.
        term.visit_terms(|subject: &ScalarTerm| {
            if let Some(bound) = terminal_semantics::layout_observation_bound(
                &self.module.scalars.scalar_applications,
                subject,
            ) && !self.facts.equations.contains(&bound)
            {
                self.facts.equations.push(bound);
            }
        });
        let classify = |error: terminal_semantics::OperationSemanticError, detail: &'static str| {
            if crate::discharge::is_unsupported_operation_semantics(&error) {
                BindingError::Unsupported(detail)
            } else {
                BindingError::Malformed(detail)
            }
        };
        if let Some(goal) = CanonicalScalarGoal::for_term(&term).map_err(|error| {
            classify(
                error,
                "contract computation has inconsistent scalar semantics",
            )
        })? {
            let goal = goal.kernel_proposition().map_err(|error| {
                classify(error, "contract arithmetic has no canonical scalar goal")
            })?;
            self.prove(&goal)?;
        }
        let value = self.observe(Observation::Computed(term.clone()), term.scalar_type())?;
        let equation = Proposition::Equal(value.clone(), term);
        if !self.facts.equations.contains(&equation) {
            self.facts.equations.push(equation);
        }
        Ok(value)
    }

    fn computed_integer_math(
        &mut self,
        term: semantic_vocabulary::IntegerMathTerm,
    ) -> Result<semantic_vocabulary::IntegerMathTerm, BindingError> {
        use semantic_vocabulary::{IntegerMathTerm, IntegerValue};
        if let IntegerMathTerm::Quotient(_, divisor) | IntegerMathTerm::Remainder(_, divisor) =
            &term
        {
            let mut stack = vec![divisor.as_ref()];
            while let Some(node) = stack.pop() {
                if let IntegerMathTerm::Embed(embedded) = node {
                    embedded.visit_terms(|subject: &ScalarTerm| {
                        if let Some(bound) = terminal_semantics::layout_observation_bound(
                            &self.module.scalars.scalar_applications,
                            subject,
                        ) && !self.facts.equations.contains(&bound)
                        {
                            self.facts.equations.push(bound);
                        }
                    });
                } else {
                    stack.extend(node.operands());
                }
            }
            let zero = IntegerMathTerm::literal(IntegerValue::Unsigned(0));
            let nonzero = Proposition::Disjunction(vec![
                Proposition::IntegerMathLessThan((**divisor).clone(), zero.clone()),
                Proposition::IntegerMathLessThan(zero, (**divisor).clone()),
            ]);
            self.prove(&nonzero)?;
        }
        Ok(term)
    }

    fn push_implication_premise(&mut self, premise: &Proposition) -> usize {
        if !matches!(premise, Proposition::Conjunction(_)) {
            self.facts.premises.push(premise.clone());
            return 1;
        }
        let before = self.facts.premises.len();
        let mut flat = Vec::new();
        crate::proofs::conjuncts::append(premise, &mut flat);
        self.facts.premises.reserve(flat.len());
        for item in flat {
            self.facts.premises.push(item.clone());
        }
        self.facts.premises.len() - before
    }

    fn pop_implication_premise(&mut self, count: usize) {
        let new_len = self.facts.premises.len().saturating_sub(count);
        self.facts.premises.truncate(new_len);
        // Any cached goal proved while a now-popped premise was on the stack
        // must be evicted so temporary branch/disjunction assumptions cannot
        // leak into later sibling clauses.
        while self
            .facts
            .proved_log
            .last()
            .is_some_and(|&(premise_len, _)| premise_len > new_len)
        {
            if let Some((_, goal)) = self.facts.proved_log.pop() {
                self.facts.proved_goals.remove(&goal);
            }
        }
    }

    fn connective_supplies_premises(&self) -> bool {
        self.connective_premises
    }
}
