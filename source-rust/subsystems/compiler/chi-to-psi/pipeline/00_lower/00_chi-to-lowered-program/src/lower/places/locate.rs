// Resolves structural expressions to their canonical root, path, and exact
// place, emitting operations for fresh structural producers.

use super::*;

fn slice_count_type() -> ScalarType {
    ScalarType::Integer(
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
            .expect("u64 is valid"),
    )
}

impl<'a> Lowering<'a> {
    /// Measure the captured descriptor after endpoint evaluation. The window
    /// operation must immediately follow this observation of its exact home.
    fn measure_slice_window(
        &mut self,
        record: StructuralTypeId,
        source: &StructuralArgument,
        origin: SourceOrigin,
    ) -> Checked<(ExactPlaceId, ValueId)> {
        let exact = self.exact_root(source.place)?;
        self.name_contents(exact, ValueType::record(record))?;
        self.project(exact, Segment::Extent)?;
        let read = self
            .record_type(record)?
            .shape
            .descriptor_length_operation()
            .ok_or_else(|| self.internal("a slice window has no readable descriptor"))?;
        let measurement = self.operation_identity(origin);
        let Value::Scalar(length) =
            self.emit(measurement, Some(slice_count_type()), read(source.clone()))?
        else {
            return Err(self.internal("a view length is not scalar"));
        };
        Ok((exact, length))
    }

    /// The multiplicity the root `value` was declared with, which a cast
    /// passes on unchanged: a freshly formed reference owns its loan and is
    /// affine although its type permits copies
    /// (`required_result_multiplicity`). A root this machine declared
    /// nowhere has its type's.
    pub(super) fn held_multiplicity(
        &self,
        value: PlaceId,
        record: StructuralTypeId,
    ) -> Checked<StructuralMultiplicity> {
        for (_, draft) in self.blocks.iter() {
            if let Some(parameter) = draft
                .structural_parameters
                .iter()
                .find(|parameter| parameter.place == value)
            {
                return Ok(parameter.multiplicity);
            }
            if let Some(result) = draft
                .operations
                .iter()
                .filter_map(|operation| operation.result.structural())
                .find(|result| result.place == value)
            {
                return Ok(result.multiplicity);
            }
        }
        self.records.multiplicity(record, self.id)
    }

    /// The memberships of a root holding a value of `record` in
    /// `qualification`: the type's own domains and its fields'.
    pub(in crate::lower) fn memberships(
        &self,
        record: StructuralTypeId,
        qualification: Qualification,
    ) -> Checked<Memberships> {
        self.records
            .value_memberships(record, qualification, self.qualifications, self.id)
    }

    /// Emits an operation whose result is a fresh record root.
    pub(in crate::lower) fn produce(
        &mut self,
        operation: OperationId,
        value_type: ValueType,
        kind: OperationKind,
    ) -> Checked<(PlaceId, ExactPlaceId)> {
        let ValueType::Record(record, qualification, _) = value_type else {
            return Err(self.internal("a structural result has no complete record type"));
        };
        let memberships = self.memberships(record, qualification)?;
        let (place, exact) = self.root(
            StructuralPlaceKind::OperationResult {
                producer: operation,
                structural_type: record,
            },
            record,
        )?;
        let type_multiplicity = self.records.multiplicity(record, self.id)?;
        // The operation can create an owned permission independently of
        // the type's copy permission. Keep that creation contract while
        // ordinary value producers retain their type's multiplicity.
        let multiplicity = terminal_semantics::StructuralEffectSemanticRow::for_tag(
            terminal_semantics::OperationSemanticTag::for_operation(&kind),
        )
        .and_then(|row| row.schema().required_result_multiplicity())
        .unwrap_or(type_multiplicity);
        self.draft()?.operations.push(Operation::unsuspended(
            operation,
            OperationResult::Structural(terminal_psi::SlabItem::new(owned_result(
                place,
                record,
                multiplicity,
                memberships,
            ))),
            kind,
        ));
        self.point = Some(ProgramPoint::AfterOperation(operation));
        Ok((place, exact))
    }

    /// The value a join parameter of `multiplicity` receives from `place`.
    /// A fresh `EstablishReference` result is an affine loan carrier even
    /// though its reference type is copyable, while the join of a value
    /// `match` holds the type's unrestricted copy. Such an arrival passes a
    /// copy, just as an arm naming a reference local does, and ordinary
    /// affine cleanup ends the arm's own root. A view's descriptor already
    /// crosses the join as its affine root and keeps doing so.
    pub(in crate::lower) fn join_arrival(
        &mut self,
        place: PlaceId,
        record: StructuralTypeId,
        qualification: Qualification,
        multiplicity: StructuralMultiplicity,
        source: SourceOrigin,
    ) -> Checked<PlaceId> {
        if !matches!(
            self.record_type(record)?.shape,
            StorageShape::Reference { .. }
        ) {
            return Ok(place);
        }
        let Some((StructuralPlaceKind::OperationResult { producer, .. }, _)) =
            self.roots.get(place).copied()
        else {
            return Ok(place);
        };
        // A fresh formation is produced in the arm's own block, where the
        // arrival jumps from; a value made earlier is found in its block.
        let arm = self.current()?;
        let produced = self
            .blocks
            .get(arm)
            .into_iter()
            .chain(self.blocks.values())
            .flat_map(|draft| &draft.operations)
            .find(|operation| operation.id == producer)
            .and_then(|operation| match &operation.result {
                OperationResult::Structural(result) if result.place == place => {
                    Some(result.multiplicity)
                }
                _ => None,
            })
            .ok_or_else(|| self.internal("a match arrival has no producing operation"))?;
        if produced == multiplicity || multiplicity != StructuralMultiplicity::Unrestricted {
            return Ok(place);
        }
        let operation = self.operation_identity(source);
        let value_type = ValueType::Record(record, qualification, crate::body::Regions::NONE);
        let (copy, exact) = self.produce(
            operation,
            value_type,
            OperationKind::StructuralLeafCopy {
                source: place,
                path: Vec::new(),
            },
        )?;
        self.write(
            exact,
            ProgramPoint::AfterOperation(operation),
            Content::Overwritten,
        )?;
        Ok(copy)
    }

    /// A call's record result holds values this machine cannot name.
    pub(in crate::lower) fn unknown_contents(
        &mut self,
        root: ExactPlaceId,
        operation: OperationId,
    ) -> Checked<()> {
        self.write(
            root,
            ProgramPoint::AfterOperation(operation),
            Content::Overwritten,
        )
    }

    pub(in crate::lower) fn observe(
        &mut self,
        slot: usize,
        expression: &Expression,
    ) -> Evaluation<()> {
        let observed = match expression.result {
            Some(ValueType::Record(..)) => Observed::Record(continuing!(self.located(expression))),
            Some(ValueType::Scalar(..)) => {
                let (root, path, place, _) = continuing!(self.capture_place(expression));
                Observed::Scalar { root, place, path }
            }
            _ => return Err(self.internal("an observed place has no storage carrier")),
        };
        let index = self.observed.len();
        self.observed.push(observed);
        *self.slot_mut(slot)? = Some(Bound::Observed(index));
        Ok(Reached::Value(()))
    }

    pub(in crate::lower) fn read_observed_scalar(
        &mut self,
        index: usize,
        expression: &Expression,
    ) -> Checked<Value> {
        match &self.observed[index] {
            Observed::Scalar { root, place, path } => {
                let (root, place, path) = (*root, *place, path.clone());
                self.read_projected_scalar(root, place, &path, expression)
            }
            Observed::Record(_) => Err(self.internal("a record slot has a scalar type")),
        }
    }

    pub(super) fn located(&mut self, expression: &Expression) -> Evaluation<Located> {
        let Some(value_type @ ValueType::Record(record, qualification, _)) = expression.result
        else {
            return Err(self.internal("a scalar expression is used as a record"));
        };
        match &expression.kind {
            ExpressionKind::TheoremApplication { .. } => {
                Err(self.internal("a logical application is used as storage"))
            }
            ExpressionKind::Atomic(crate::body::AtomicOperation::Access(access)) => {
                let Value::Record(root) =
                    continuing!(self.atomic_access(access, Some(value_type), expression.source))
                else {
                    return Err(self.internal("a structural atomic operation produced no outcome"));
                };
                Ok(Reached::Value(Located {
                    root,
                    place: self.exact_root(root)?,
                    path: Vec::new(),
                    record,
                    fresh: true,
                }))
            }
            ExpressionKind::Atomic(crate::body::AtomicOperation::Fence(_)) => {
                Err(self.internal("an atomic fence has no result"))
            }
            ExpressionKind::RegisterAccess { .. } | ExpressionKind::DescriptorControl(_) => {
                Err(self.internal("a scalar hardware control operation is used as storage"))
            }
            ExpressionKind::ReleaseActivationClaim { .. } => {
                Err(self.internal("an activation release has no result"))
            }
            ExpressionKind::EstablishActivationClaim {
                bound,
                committed,
                backing,
            } => {
                let committed = continuing!(self.scalar(committed));
                // The attempt's declared outcomes are the operation's ABI:
                // `Established(claim)` first, then the empty `Rejected`.
                let (established_case, rejected_case) = match &self.record_type(record)?.shape {
                    StorageShape::Sum(cases) => match cases.as_ref() {
                        [established, rejected]
                            if established.fields.len() == 1 && rejected.fields.is_empty() =>
                        {
                            (established.id, rejected.id)
                        }
                        _ => {
                            return Err(self
                                .internal("an activation attempt lost its two declared outcomes"));
                        }
                    },
                    _ => return Err(self.internal("an activation attempt is not a sum")),
                };
                let operation = self.operation_identity(expression.source);
                let (root, place) = self.produce(
                    operation,
                    value_type,
                    OperationKind::EstablishActivationClaim {
                        bound: *bound,
                        committed,
                        backing_type: *backing,
                        established_case,
                        rejected_case,
                    },
                )?;
                self.write(
                    place,
                    ProgramPoint::AfterOperation(operation),
                    Content::Overwritten,
                )?;
                Ok(Reached::Value(Located {
                    root,
                    place,
                    path: Vec::new(),
                    record,
                    fresh: true,
                }))
            }
            ExpressionKind::Block { statements, value } => {
                for statement in statements.iter() {
                    continuing!(self.statement(statement));
                }
                let value = value
                    .as_deref()
                    .ok_or_else(|| self.internal("a structural block has no final value"))?;
                self.located(value)
            }
            ExpressionKind::OwnedTemporary { .. } => {
                let (root, path, place, _) = continuing!(self.capture_place(expression));
                // A reference into this copy can outlive the call that borrows it.
                // Normal owned-root cleanup retires its storage.
                Ok(Reached::Value(Located {
                    root,
                    place,
                    path,
                    record,
                    fresh: false,
                }))
            }
            ExpressionKind::Zero => {
                let (root, place) = self.establish_zeroed(value_type, expression.source)?;
                Ok(Reached::Value(Located {
                    root,
                    place,
                    path: Vec::new(),
                    record,
                    fresh: true,
                }))
            }
            ExpressionKind::TestMembership {
                subject,
                domain,
                predicate,
            } => {
                continuing!(self.observe_membership(subject, *domain, expression.source));
                self.located(predicate)
            }
            ExpressionKind::SavedSubject(capture) => {
                let mut at = self
                    .selected
                    .iter()
                    .rev()
                    .filter_map(|chosen| chosen.capture.as_ref())
                    .find(|(id, _)| id == capture)
                    .map(|(_, place)| place.clone())
                    .ok_or_else(|| self.internal("a saved subject is outside its match capture"))?;
                if at.record != record {
                    return Err(self.internal("a saved subject has another type than its capture"));
                }
                at.fresh = false;
                Ok(Reached::Value(at))
            }
            ExpressionKind::Slot(slot) => {
                let bound = *self.slot_mut(*slot)?;
                match bound {
                    Some(Bound::Observed(index)) => match &self.observed[index] {
                        Observed::Record(at) => Ok(Reached::Value(at.clone())),
                        Observed::Scalar { .. } => {
                            Err(self.internal("a scalar observed slot is used as a record"))
                        }
                    },
                    Some(Bound::Record(root)) => Ok(Reached::Value(Located {
                        root,
                        place: self.exact_root(root)?,
                        path: Vec::new(),
                        record,
                        fresh: false,
                    })),
                    Some(
                        Bound::Scalar(_)
                        | Bound::UninitializedRegister
                        | Bound::Home(_)
                        | Bound::Erased(_)
                        | Bound::ErasedFormal(_)
                        | Bound::ErasedRecord(_),
                    ) => Err(self.internal("a scalar slot is used as a record")),
                    None => Err(self.internal("a slot is read before it is bound")),
                }
            }
            ExpressionKind::Field { base, field } => {
                let mut at = continuing!(self.located(base));
                let step = Step::Field {
                    owner: at.record,
                    field: *field,
                };
                at.place = self.step(at.place, step)?;
                at.path.push(step);
                at.record = record;
                Ok(Reached::Value(at))
            }
            ExpressionKind::Payload { base, case, field } => {
                let mut at = continuing!(self.located(base));
                let step = Step::Payload {
                    owner: at.record,
                    case: *case,
                    field: *field,
                };
                at.place = self.step(at.place, step)?;
                at.path.push(step);
                at.record = record;
                Ok(Reached::Value(at))
            }
            ExpressionKind::Index {
                base,
                index,
                contract,
            } => {
                let mut at = continuing!(self.located(base));
                let (element, _, _) = self.array_element(at.record)?;
                if element != record {
                    return Err(self.internal("an indexed value has another element storage type"));
                }
                let step =
                    continuing!(self.index_step(at.record, element, at.place, index, contract));
                at.place = self.step(at.place, step)?;
                at.path.push(step);
                at.record = record;
                Ok(Reached::Value(at))
            }
            ExpressionKind::Array { elements } => {
                let (root, place) =
                    continuing!(self.establish_array(record, elements, expression.source));
                Ok(Reached::Value(Located {
                    root,
                    place,
                    path: Vec::new(),
                    record,
                    fresh: true,
                }))
            }
            ExpressionKind::ByteLiteral(bytes) => {
                if !matches!(self.record_type(record)?.shape,
                    crate::StorageShape::ByteSequence(carrier) if carrier.is_shared_readable_view())
                {
                    return Err(self.internal("a byte literal requires a shared byte view"));
                }
                let operation = self.operation_identity(expression.source);
                let (root, place) = self.root(
                    StructuralPlaceKind::ByteSequenceLiteral {
                        declaration_ordinal: self.position(self.roots.len())?,
                        structural_type: record,
                    },
                    record,
                )?;
                self.emit(
                    operation,
                    None,
                    OperationKind::EstablishByteSequenceLiteral {
                        destination: root,
                        bytes: bytes.to_vec(),
                        qualifications: self.qualifications.structural(
                            self.id,
                            record,
                            value_type.qualification(),
                        )?,
                    },
                )?;
                self.write(
                    place,
                    ProgramPoint::AfterOperation(operation),
                    Content::Overwritten,
                )?;
                Ok(Reached::Value(Located {
                    root,
                    place,
                    path: Vec::new(),
                    record,
                    fresh: true,
                }))
            }
            ExpressionKind::CollectionView {
                base,
                access,
                element,
                contract,
            } => {
                let Some(backing_type @ ValueType::Record(backing, _, _)) = base.result else {
                    return Err(self.internal("a collection view has no collection backing"));
                };
                // A range produces a fresh descriptor. Locate it once, just
                // as for a named collection, so measurement and loan select
                // the same window even when its endpoints have effects.
                let captured = continuing!(self.located(base));
                // A whole shared view of the same shared descriptor carries
                // the original loan through a tail edge. Only a new window,
                // contract or access change needs another formation.
                if backing_type == value_type
                    && contract.is_none()
                    && *access == language_core::ReferenceAccess::Shared
                    && (matches!(self.record_type(backing)?.shape,
                        StorageShape::ElementView {
                            access: Some(terminal_psi::StructuralAccess::SharedBorrow),
                            element: stored, ..
                        } if stored == *element)
                        || matches!(
                            self.record_type(backing)?.shape,
                            StorageShape::ByteSequence(
                                terminal_psi::ByteSequenceCarrier::BorrowedView {
                                    access: Some(terminal_psi::StructuralAccess::SharedBorrow),
                                }
                            )
                        ))
                {
                    return Ok(Reached::Value(captured));
                }
                let representation = match self.record_type(backing)?.shape {
                    StorageShape::FixedArray {
                        element: stored, ..
                    }
                    | StorageShape::ElementView {
                        element: stored, ..
                    } => stored != *element,
                    StorageShape::ByteSequence(_) => false,
                    _ => return Err(self.internal("a collection view has another backing shape")),
                };
                // Measure the captured descriptor, not a later read of its
                // source expression. The separate safety obligation checks
                // that scaling this exact count fits the result's u64 count.
                let source_length = if representation {
                    Some(self.collection_length_at(&captured, expression.source)?.2)
                } else {
                    None
                };
                let lent_access = borrowed_access(*access);
                let lent = self.captured_loan(
                    base,
                    lent_access,
                    (captured.root, captured.path, captured.place, backing_type),
                    None,
                )?;
                let operation = self.operation_identity(expression.source);
                let before = self.here()?;
                let region = if let Some(source_length) = source_length {
                    let obligation = self.obligation(
                        ObligationKind::OperationSafety {
                            site: ExecutionSite::Operation(operation),
                        },
                        before,
                        expression.source,
                    );
                    terminal_psi::ElementViewRegion::WholeRepresentation {
                        source_length,
                        obligation,
                    }
                } else {
                    terminal_psi::ElementViewRegion::WholeCollection
                };
                self.obligation(
                    ObligationKind::Loan {
                        captured: lent.place,
                        access: *access,
                        lender: lent.lender,
                    },
                    before,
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
                let (root, place) = self.root(
                    StructuralPlaceKind::OperationResult {
                        producer: operation,
                        structural_type: record,
                    },
                    record,
                )?;
                if let Some(contract) = contract {
                    self.collection_requirement(
                        (**contract).clone(),
                        ExecutionSite::Operation(operation),
                        before,
                        lent.place,
                        None,
                        Vec::new(),
                        Some(place),
                        expression.source,
                    )?;
                }
                let kind = match access {
                    language_core::ReferenceAccess::Shared => OperationKind::EstablishElementView {
                        destination: root,
                        source,
                        element: *element,
                        region,
                    },
                    language_core::ReferenceAccess::Mutable => {
                        OperationKind::EstablishMutableElementView {
                            destination: root,
                            source,
                            element: *element,
                            region,
                        }
                    }
                    language_core::ReferenceAccess::WriteOnly => {
                        return Err(self.internal("write-only array view"));
                    }
                };
                let multiplicity = self.records.multiplicity(record, self.id)?;
                let memberships = self.memberships(record, value_type.qualification())?;
                self.draft()?.operations.push(Operation::unsuspended(
                    operation,
                    OperationResult::Structural(terminal_psi::SlabItem::new(owned_result(
                        root,
                        record,
                        multiplicity,
                        memberships,
                    ))),
                    kind,
                ));
                self.point = Some(ProgramPoint::AfterOperation(operation));
                self.write(
                    place,
                    ProgramPoint::AfterOperation(operation),
                    Content::Overwritten,
                )?;
                Ok(Reached::Value(Located {
                    root,
                    place,
                    path: Vec::new(),
                    record,
                    fresh: true,
                }))
            }
            ExpressionKind::CollectionFixedArray { base, extent } => {
                // The reference covers the captured view's whole window, and
                // owes that window's measured length equal to its extent.
                let captured = continuing!(self.record(base));
                let Some(ValueType::Record(view, _, _)) = base.result else {
                    return Err(self.internal("a fixed-array cast lost its view"));
                };
                // The reference lends the view's own access.
                let shape = &self.record_type(view)?.shape;
                let access = match shape {
                    StorageShape::ElementView {
                        access:
                            Some(
                                access @ (StructuralAccess::SharedBorrow
                                | StructuralAccess::MutableBorrow),
                            ),
                        ..
                    }
                    | StorageShape::ByteSequence(
                        terminal_psi::ByteSequenceCarrier::BorrowedView {
                            access:
                                Some(
                                    access @ (StructuralAccess::SharedBorrow
                                    | StructuralAccess::MutableBorrow),
                                ),
                        },
                    ) => *access,
                    _ => {
                        return Err(self.internal(
                            "a fixed-array cast of a view that is neither shared nor mutable",
                        ));
                    }
                };
                let source = StructuralArgument {
                    place: captured,
                    path: terminal_psi::ThinList::new(),
                    access,
                };
                let (_, length) = self.measure_slice_window(view, &source, expression.source)?;
                let operation = self.operation_identity(expression.source);
                let before = self.here()?;
                let obligation = self.obligation(
                    ObligationKind::OperationSafety {
                        site: ExecutionSite::Operation(operation),
                    },
                    before,
                    expression.source,
                );
                let (root, place) = self.produce(
                    operation,
                    value_type,
                    OperationKind::ElementViewFixedArray {
                        source,
                        length,
                        extent: *extent,
                        obligation,
                    },
                )?;
                self.write(
                    place,
                    ProgramPoint::AfterOperation(operation),
                    Content::Overwritten,
                )?;
                Ok(Reached::Value(Located {
                    root,
                    place,
                    path: Vec::new(),
                    record,
                    fresh: true,
                }))
            }
            ExpressionKind::CollectionSubslice {
                base,
                start,
                end,
                contract,
            } => {
                // Capture the descriptor before evaluating either endpoint.
                // A later call may replace the original descriptor home.
                let captured = continuing!(self.record(base));
                let start = if let Some(start) = start {
                    continuing!(self.scalar(start))
                } else {
                    let operation = self.operation_identity(expression.source);
                    let Value::Scalar(zero) = self.emit(
                        operation,
                        Some(slice_count_type()),
                        OperationKind::IntegerConstant {
                            value: semantic_vocabulary::IntegerValue::Unsigned(0),
                        },
                    )?
                    else {
                        return Err(self.internal("a range start is not scalar"));
                    };
                    zero
                };
                let end = if let Some(end) = end {
                    Some(continuing!(self.scalar(end)))
                } else {
                    None
                };
                let source = StructuralArgument {
                    place: captured,
                    path: terminal_psi::ThinList::new(),
                    // A window of a descriptor reads it as the descriptor
                    // measurement does. A mutable byte formal has no access in
                    // its carrier (its slot holds the permission), so its
                    // window observes the bytes shared, like `collection_length_at`.
                    access: match self.record_type(record)?.shape {
                        StorageShape::ByteSequence(
                            terminal_psi::ByteSequenceCarrier::BorrowedView {
                                access: Some(access),
                            },
                        )
                        | StorageShape::ElementView {
                            access: Some(access),
                            ..
                        } => access,
                        StorageShape::ByteSequence(
                            terminal_psi::ByteSequenceCarrier::BorrowedView { access: None },
                        ) => StructuralAccess::SharedBorrow,
                        _ => return Err(self.internal("a range lost its descriptor access")),
                    },
                };
                let reads_elements = matches!(
                    self.record_type(record)?.shape,
                    StorageShape::ElementView { .. }
                );
                let (exact, length) =
                    self.measure_slice_window(record, &source, expression.source)?;
                let operation = self.operation_identity(expression.source);
                let before = self.here()?;
                let end = end.unwrap_or(length);
                let contract_id = self.tables.collection_contracts.push(
                    terminal_check_tables::contracts::CollectionOperationContract {
                        site: ExecutionSite::Operation(operation),
                        primitive: contract.primitive,
                        terminal_obligation: None,
                        point: before,
                        collection_place: exact,
                        collection_length: Some(length),
                        extent: contract.extent.clone(),
                        scalar_actuals: vec![start, end],
                        result_place: None,
                        requires: contract.requires.to_vec(),
                        ensures: contract.ensures.to_vec(),
                        requirement_obligations: Vec::with_capacity(contract.requires.len()),
                    },
                );
                let mut obligations = Vec::with_capacity(contract.requires.len());
                for clause in 0..contract.requires.len() {
                    let clause = self.position(clause)?;
                    obligations.push(self.obligation(
                        ObligationKind::CollectionRequirement {
                            contract: contract_id,
                            clause,
                        },
                        before,
                        expression.source,
                    ));
                }
                let obligation = obligations.first().copied().ok_or_else(|| {
                    self.internal("collection subslice contract owes no bound requirement")
                })?;
                let kind = if reads_elements {
                    OperationKind::ElementViewSubslice {
                        source,
                        start,
                        end,
                        length,
                        obligation,
                    }
                } else {
                    OperationKind::ByteSequenceSubslice {
                        source,
                        start,
                        end,
                        length,
                        obligation,
                    }
                };
                let (root, place) = self.produce(operation, value_type, kind)?;
                if let Some(row) = self.tables.collection_contracts.get_mut(contract_id) {
                    row.terminal_obligation = Some(obligation);
                    row.result_place = Some(place);
                    row.requirement_obligations = obligations;
                }
                self.write(
                    place,
                    ProgramPoint::AfterOperation(operation),
                    Content::Overwritten,
                )?;
                Ok(Reached::Value(Located {
                    root,
                    place,
                    path: Vec::new(),
                    record,
                    fresh: true,
                }))
            }
            ExpressionKind::Record {
                mutable_omission,
                fields,
                erased,
                package_witnesses,
            } => {
                let (root, place) = continuing!(self.establish(
                    record,
                    fields,
                    erased,
                    package_witnesses,
                    *mutable_omission,
                    expression.source
                ));
                Ok(Reached::Value(Located {
                    root,
                    place,
                    path: Vec::new(),
                    record,
                    fresh: true,
                }))
            }
            ExpressionKind::Case {
                mutable_omission,
                case,
                fields,
                erased,
            } => {
                let (root, place) = continuing!(self.establish_case(
                    record,
                    *case,
                    fields,
                    erased,
                    *mutable_omission,
                    expression.source
                ));
                Ok(Reached::Value(Located {
                    root,
                    place,
                    path: Vec::new(),
                    record,
                    fresh: true,
                }))
            }
            ExpressionKind::PackedInteger {
                operation: primitive,
                obligations,
                operands,
            } => {
                let mut captured = Vec::with_capacity(operands.len());
                let mut homes = Vec::new();
                for (position, operand) in operands.iter().enumerate() {
                    let ExpressionKind::Borrow {
                        access: language_core::ReferenceAccess::Shared,
                        place,
                        ..
                    } = &operand.kind
                    else {
                        return Err(self
                            .internal("packed arithmetic requires a shared loan for each input"));
                    };
                    let lent = continuing!(self.lend(
                        place,
                        language_core::ReferenceAccess::Shared,
                        position + 1 < operands.len()
                    ));
                    captured.push(lent.argument);
                    homes.extend(lent.temporary);
                }
                let operation = self.operation_identity(expression.source);
                let site = terminal_check_tables::obligations::ExecutionSite::Operation(operation);
                let arguments = self.structural_arguments(captured, site, expression.source)?;
                let kind = match primitive {
                    crate::body::PackedIntegerOperation::Unary(primitive) => {
                        let [source] = arguments.try_into().map_err(|_| {
                            self.internal("packed unary operation requires one array")
                        })?;
                        OperationKind::PackedIntegerUnary {
                            operation: *primitive,
                            source,
                        }
                    }
                    crate::body::PackedIntegerOperation::Binary(primitive) => {
                        let [left, right] = arguments.try_into().map_err(|_| {
                            self.internal("packed binary operation requires two arrays")
                        })?;
                        OperationKind::PackedIntegerBinary {
                            operation: *primitive,
                            left,
                            right,
                        }
                    }
                    crate::body::PackedIntegerOperation::FloatBinary(primitive) => {
                        let [left, right] = arguments.try_into().map_err(|_| {
                            self.internal("packed float binary operation requires two arrays")
                        })?;
                        OperationKind::PackedFloatBinary {
                            operation: *primitive,
                            left,
                            right,
                        }
                    }
                    crate::body::PackedIntegerOperation::FloatUnary(primitive) => {
                        let [source] = arguments.try_into().map_err(|_| {
                            self.internal("packed float unary operation requires one array")
                        })?;
                        OperationKind::PackedFloatUnary {
                            operation: *primitive,
                            source,
                        }
                    }
                    crate::body::PackedIntegerOperation::Ternary(primitive) => {
                        let [first, second, third] = arguments.try_into().map_err(|_| {
                            self.internal("packed integer ternary operation requires three arrays")
                        })?;
                        OperationKind::PackedIntegerTernary {
                            operation: *primitive,
                            a: first,
                            b: second,
                            c: third,
                        }
                    }
                    crate::body::PackedIntegerOperation::FloatTernary(primitive) => {
                        let [first, second, third] = arguments.try_into().map_err(|_| {
                            self.internal("packed float ternary operation requires three arrays")
                        })?;
                        OperationKind::PackedFloatTernary {
                            operation: *primitive,
                            a: first,
                            b: second,
                            c: third,
                        }
                    }
                };
                if !obligations.is_empty() {
                    let before = self.here()?;
                    self.obligation(
                        terminal_check_tables::obligations::ObligationKind::CrashCoverage {
                            site: terminal_check_tables::obligations::CrashSite::Operation(
                                operation,
                            ),
                            cause: semantic_vocabulary::CrashCause::Trap,
                        },
                        before,
                        expression.source,
                    );
                    self.tables.cpu_obligations.extend(
                        obligations
                            .iter()
                            .map(|&(feature, policy)| (operation, feature, policy)),
                    );
                }
                let (root, place) = self.produce(operation, value_type, kind)?;
                self.unknown_contents(place, operation)?;
                self.name_contents(place, value_type)?;
                self.retire_homes(&homes, expression.source)?;
                Ok(Reached::Value(Located {
                    root,
                    place,
                    path: Vec::new(),
                    record,
                    fresh: true,
                }))
            }
            ExpressionKind::Call {
                callee,
                required_contract,
                static_reach_binding,
                static_reach_arguments,
                forwarded_binders,
                proof_arguments,
                arguments,
                designated,
            } => {
                match continuing!(self.call(
                    callee,
                    *required_contract,
                    arguments,
                    *designated,
                    expression.result,
                    (
                        expression.source,
                        *static_reach_binding,
                        static_reach_arguments,
                        forwarded_binders,
                        proof_arguments,
                    ),
                    expression.call_context.unwrap_or_default(),
                )) {
                    Value::Record(root) => Ok(Reached::Value(Located {
                        root,
                        place: self.exact_root(root)?,
                        path: Vec::new(),
                        record,
                        fresh: true,
                    })),
                    Value::Scalar(_) | Value::Unit => {
                        Err(self.internal("a record call produced no record"))
                    }
                }
            }
            ExpressionKind::Match {
                subjects,
                arms,
                default,
            } => {
                let result_type = expression
                    .result
                    .ok_or_else(|| self.internal("a data match has no complete result type"))?;
                let Value::Record(root) = continuing!(self.match_value(
                    subjects,
                    arms,
                    default.as_deref(),
                    Some(result_type),
                    expression.source,
                )) else {
                    return Err(
                        self.internal("a data match did not produce its structural parameter")
                    );
                };
                Ok(Reached::Value(Located {
                    root,
                    place: self.exact_root(root)?,
                    path: Vec::new(),
                    record,
                    fresh: true,
                }))
            }
            ExpressionKind::Integer(_)
            | ExpressionKind::WideInteger(_)
            | ExpressionKind::Float(_)
            | ExpressionKind::Boolean(_)
            | ExpressionKind::CpuSupports(_)
            | ExpressionKind::MachineValue { .. }
            | ExpressionKind::IsCase { .. }
            | ExpressionKind::ByteElement { .. }
            | ExpressionKind::ByteWordLoad { .. }
            | ExpressionKind::ByteWordStore { .. }
            | ExpressionKind::CpuHint { .. }
            | ExpressionKind::StorageLocation { .. }
            | ExpressionKind::MachineAddress { .. }
            | ExpressionKind::CollectionMeasure { .. }
            | ExpressionKind::ByteSequencePredicate { .. }
            | ExpressionKind::ScalarApplication { .. }
            | ExpressionKind::Strict { .. }
            | ExpressionKind::Not(_)
            | ExpressionKind::BitwiseNot(_)
            | ExpressionKind::IntegerBitOp { .. }
            | ExpressionKind::Cast(_)
            | ExpressionKind::ShortCircuit { .. }
            | ExpressionKind::ScalarSelect { .. }
            | ExpressionKind::ScalarClassify(_)
            | ExpressionKind::ScalarDeclassify { .. } => {
                Err(self.internal("a scalar operation has a record type"))
            }
            ExpressionKind::ReclassifyStorage(operand) => {
                let value_type = expression.result.ok_or_else(|| {
                    self.internal("a reclassification has no complete record type")
                })?;
                let at = continuing!(self.located(operand));
                let access = match self.record_type(record)?.shape {
                    StorageShape::ElementView {
                        access: None | Some(StructuralAccess::SharedBorrow),
                        ..
                    } => StructuralAccess::SharedBorrow,
                    StorageShape::FixedArray { .. } => StructuralAccess::Owned,
                    _ => {
                        return Err(self.internal(
                            "reclassify storage requires a shared element view or owned fixed array",
                        ));
                    }
                };
                let operation = self.operation_identity(expression.source);
                let path = self.storage_path(
                    &at.path,
                    ExecutionSite::Operation(operation),
                    expression.source,
                )?;
                let (root, place) = self.produce(
                    operation,
                    value_type,
                    OperationKind::ReclassifyStorage {
                        source: StructuralArgument {
                            place: at.root,
                            path: path.into(),
                            access,
                        },
                    },
                )?;
                self.unknown_contents(place, operation)?;
                self.name_contents(place, value_type)?;
                Ok(Reached::Value(Located {
                    root,
                    place,
                    path: Vec::new(),
                    record,
                    fresh: true,
                }))
            }
            // The operand's value under another set of domains: nothing is
            // computed (domains.md: "removing `D` with a cast changes no bits
            // or geometry"), but the result is a distinct place of a distinct
            // type, reached through the cast's own edge.
            ExpressionKind::Requalify(operand) => self.requalify(operand, expression, &[], None),
            ExpressionKind::Establish {
                operand,
                clauses,
                stated,
                ..
            } => self.requalify(operand, expression, clauses, Some(stated)),
            ExpressionKind::RequireValueIndices { operand, indices } => {
                self.require_value_indices(operand, indices, expression)
            }
            ExpressionKind::Borrow {
                access,
                place,
                window,
                ..
            } => {
                let StorageShape::Reference {
                    referent,
                    access: declared,
                } = self.record_type(record)?.shape
                else {
                    let mut error =
                        self.internal("a persistent loan has no reference descriptor type");
                    error.source_span = expression.source.span();
                    return Err(error);
                };
                if declared != borrowed_access(*access) {
                    return Err(self.internal("a reference formation changed its source access"));
                }
                let reinterpret = window.is_some()
                    || place.result.map(ValueType::erased)
                        != Some(self.storage_value_type(referent, qualification)?.erased());
                // A persistent reference borrows the original storage. The
                // descriptor snapshot used for a call argument expires with
                // that call and cannot become this reference's backing.
                let captured = continuing!(self.capture_loan_backing(place, *access));
                let shared_descriptor = reinterpret
                    && declared == StructuralAccess::SharedBorrow
                    && captured.1.is_empty()
                    && self.root_loan_access(captured.0) == Some(StructuralAccess::MutableBorrow)
                    && if let ValueType::Record(actual, _, _) = captured.3 {
                        match (
                            &self.record_type(actual)?.shape,
                            &self.record_type(referent)?.shape,
                        ) {
                            (
                                StorageShape::ByteSequence(source),
                                StorageShape::ByteSequence(referent),
                            ) => terminal_semantics::shared_byte_descriptor_storage_matches(
                                *source, *referent,
                            ),
                            _ => false,
                        }
                    } else {
                        false
                    };
                let lent = self.captured_loan(place, declared, captured, None)?;
                let runtime =
                    if let Some(crate::body::BorrowWindow::Runtime { start, end }) = window {
                        Some((
                            continuing!(self.scalar(start)),
                            continuing!(self.scalar(end)),
                        ))
                    } else {
                        None
                    };
                let static_offset = if reinterpret && !shared_descriptor && runtime.is_none() {
                    Some(
                        self.zero(
                            ScalarType::Integer(
                                semantic_vocabulary::IntegerType::new(
                                    semantic_vocabulary::IntegerSign::Unsigned,
                                    64,
                                )
                                .expect("u64 is valid"),
                            ),
                            expression.source,
                        )?,
                    )
                } else {
                    None
                };
                let operation = self.operation_identity(expression.source);
                let before = self.here()?;
                let storage = if let Some((start, end)) = runtime {
                    let obligation = self.obligation(
                        ObligationKind::OperationSafety {
                            site: ExecutionSite::Operation(operation),
                        },
                        before,
                        expression.source,
                    );
                    Some(terminal_psi::ReferenceStorageView {
                        byte_offset: start,
                        window_end: Some((end, obligation)),
                        stored_scalar: None,
                    })
                } else if let Some(byte_offset) = static_offset {
                    let stored_scalar = match self.record_type(referent)?.shape {
                        StorageShape::PrimitiveScalar { scalar_type, .. } if window.is_none() => {
                            let stored = place.result.and_then(ValueType::scalar);
                            // Descriptor analysis needs a valid scalar projection even
                            // before the checker measures the actual backing. Otherwise
                            // a later load or store loses the origin of the bad cast.
                            if let Some(codec) = stored
                                && terminal_semantics::reference_storage_byte_width(codec).is_some()
                                && terminal_semantics::reference_storage_byte_width(scalar_type)
                                    .is_some()
                                && !terminal_semantics::reference_storage_view_is_compatible(
                                    codec,
                                    scalar_type,
                                )
                            {
                                return Err(crate::reject(
                                    self.id,
                                    expression.source,
                                    "source and target types are not representation-compatible",
                                ));
                            }
                            stored
                        }
                        _ => None,
                    };
                    Some(terminal_psi::ReferenceStorageView {
                        byte_offset,
                        window_end: None,
                        stored_scalar,
                    })
                } else {
                    None
                };
                let mut path = self.storage_path(
                    &lent.argument.1,
                    ExecutionSite::Operation(operation),
                    expression.source,
                )?;
                // The view covers only the window's elements of the captured
                // array; Psi judges that region's geometry against the target.
                let captured =
                    if let Some(crate::body::BorrowWindow::Fixed { start, end }) = *window {
                        path.push(StructuralPathSegment::FixedRange { start, end });
                        self.project(lent.place, Segment::FixedRange { start, end })?
                    } else {
                        lent.place
                    };
                self.obligation(
                    ObligationKind::Loan {
                        captured,
                        access: *access,
                        lender: lent.lender,
                    },
                    before,
                    expression.source,
                );
                let source = StructuralArgument {
                    place: lent.argument.0,
                    path: path.into(),
                    access: lent.argument.2,
                };
                let (root, place) = self.produce(
                    operation,
                    value_type,
                    OperationKind::EstablishReference { source, storage },
                )?;
                self.write(
                    place,
                    ProgramPoint::AfterOperation(operation),
                    Content::Overwritten,
                )?;
                Ok(Reached::Value(Located {
                    root,
                    place,
                    path: Vec::new(),
                    record,
                    fresh: true,
                }))
            }
            ExpressionKind::EstablishAccessReference { access, place } => {
                let Some(value_type @ ValueType::Record(record, _, _)) = expression.result else {
                    return Err(self.internal("placed access reference has no record result"));
                };
                let StorageShape::Reference {
                    access: declared, ..
                } = self.record_type(record)?.shape
                else {
                    return Err(
                        self.internal("placed access reference has no reference descriptor type")
                    );
                };
                if declared != borrowed_access(*access) {
                    return Err(self.internal("placed access reference changed its source access"));
                }
                let captured = continuing!(self.capture_loan_backing(place, *access));
                let lent = self.captured_loan(place, declared, captured, None)?;
                let operation = self.operation_identity(expression.source);
                let before = self.here()?;
                self.obligation(
                    ObligationKind::Loan {
                        captured: lent.place,
                        access: *access,
                        lender: lent.lender,
                    },
                    before,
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
                let (root, place) = self.produce(
                    operation,
                    value_type,
                    // This expression borrows a declared RAM place. It carries
                    // no provider extent or external residency claim.
                    OperationKind::EstablishAccessReference {
                        source,
                        resident: None,
                    },
                )?;
                self.write(
                    place,
                    ProgramPoint::AfterOperation(operation),
                    Content::Overwritten,
                )?;
                Ok(Reached::Value(Located {
                    root,
                    place,
                    path: Vec::new(),
                    record,
                    fresh: true,
                }))
            }
            ExpressionKind::NativeCodeLayout { machine } => {
                let operation = self.operation_identity(expression.source);
                let (root, place) = self.produce(
                    operation,
                    value_type,
                    OperationKind::EstablishNativeCodeLayout { machine: *machine },
                )?;
                self.write(
                    place,
                    ProgramPoint::AfterOperation(operation),
                    Content::Overwritten,
                )?;
                let ValueType::Record(record, ..) = value_type else {
                    return Err(self.internal("a native code layout has no record result type"));
                };
                Ok(Reached::Value(Located {
                    root,
                    place,
                    path: Vec::new(),
                    record,
                    fresh: true,
                }))
            }
            ExpressionKind::NativeBorrow {
                operation: form,
                operand,
                element_count,
                ..
            } => {
                use language_core::sealed_intrinsics::NativeBorrow;
                let (operation, kind, backing) = match form {
                    NativeBorrow::SharedAt
                    | NativeBorrow::MutableAt
                    | NativeBorrow::SharedSliceAt
                    | NativeBorrow::MutableSliceAt => {
                        let address = continuing!(self.scalar(operand));
                        let element_count = if let Some(count) = element_count {
                            Some(continuing!(self.scalar(count)))
                        } else {
                            None
                        };
                        (
                            self.operation_identity(expression.source),
                            OperationKind::BorrowAt {
                                address,
                                element_count,
                            },
                            None,
                        )
                    }
                    NativeBorrow::Upgrade => {
                        let at = continuing!(self.located(operand));
                        let operation = self.operation_identity(expression.source);
                        let path = self.storage_path(
                            &at.path,
                            ExecutionSite::Operation(operation),
                            expression.source,
                        )?;
                        let captured = match self.record_type(at.record)?.shape {
                            StorageShape::Reference { .. } => {
                                self.step(at.place, Step::Referent { owner: at.record })?
                            }
                            StorageShape::ByteSequence(_) | StorageShape::ElementView { .. } => {
                                at.place
                            }
                            _ => {
                                return Err(self.internal(
                                    "upgrade operand has no reference or view descriptor",
                                ));
                            }
                        };
                        let lender = if self.root_loan_access(at.root).is_some() {
                            Lender::Incoming
                        } else {
                            Lender::Owner
                        };
                        (
                            operation,
                            OperationKind::UpgradeMutability {
                                source: StructuralArgument {
                                    place: at.root,
                                    path: path.into(),
                                    access: StructuralAccess::SharedBorrow,
                                },
                            },
                            Some((captured, lender)),
                        )
                    }
                };
                let before = self.here()?;
                let (root, place) = self.produce(operation, value_type, kind)?;
                let (captured, lender) = backing.unwrap_or((place, Lender::NativeAddress));
                let access = if form.is_shared() {
                    language_core::ReferenceAccess::Shared
                } else {
                    language_core::ReferenceAccess::Mutable
                };
                self.obligation(
                    ObligationKind::Loan {
                        captured,
                        access,
                        lender,
                    },
                    before,
                    expression.source,
                );
                self.write(
                    place,
                    ProgramPoint::AfterOperation(operation),
                    Content::Overwritten,
                )?;
                Ok(Reached::Value(Located {
                    root,
                    place,
                    path: Vec::new(),
                    record,
                    fresh: true,
                }))
            }
            ExpressionKind::Referent(_) => {
                let (root, path, place, _) = continuing!(self.capture_place(expression));
                Ok(Reached::Value(Located {
                    root,
                    path,
                    place,
                    record,
                    fresh: false,
                }))
            }
        }
    }
}
