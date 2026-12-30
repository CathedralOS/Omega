// Lowers structural field, payload, index, byte-sequence, and element-view
// reads, access-permission checks, length measurements, and structural equality.

use super::*;

pub(crate) fn require_access(
    machine: MachineId,
    source: SourceOrigin,
    granted: StructuralAccess,
    requested: StructuralAccess,
) -> Checked<()> {
    let reason = match (granted, requested) {
        (
            StructuralAccess::Owned,
            StructuralAccess::Owned
            | StructuralAccess::SharedBorrow
            | StructuralAccess::MutableBorrow
            | StructuralAccess::WriteOnlyBorrow,
        )
        | (
            StructuralAccess::MutableBorrow,
            StructuralAccess::SharedBorrow
            | StructuralAccess::MutableBorrow
            | StructuralAccess::WriteOnlyBorrow,
        )
        | (StructuralAccess::SharedBorrow, StructuralAccess::SharedBorrow)
        | (StructuralAccess::WriteOnlyBorrow, StructuralAccess::WriteOnlyBorrow) => return Ok(()),
        (
            StructuralAccess::SharedBorrow
            | StructuralAccess::MutableBorrow
            | StructuralAccess::WriteOnlyBorrow,
            StructuralAccess::Owned,
        ) => {
            "this place requires owned source access, and the reference it is reached through grants borrowed access only"
        }
        (
            StructuralAccess::SharedBorrow,
            StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow,
        ) => {
            "this place requires mutable source access, and the reference it is reached through grants shared access only"
        }
        (StructuralAccess::WriteOnlyBorrow, StructuralAccess::SharedBorrow) => {
            "cannot read stored contents through write-only access"
        }
        (StructuralAccess::WriteOnlyBorrow, StructuralAccess::MutableBorrow) => {
            "this place requires mutable source access, and the reference it is reached through grants write-only access only"
        }
    };
    Err(crate::reject(machine, source, reason))
}

impl<'a> Lowering<'a> {
    /// The scalar payload field `field` of case `case` of the sum `base`
    /// names. Inside the arm of a dispatch on that same place and case it
    /// is the arm block's parameter, until a write or exclusive loan touches
    /// the subject (`touch_selected`). Anywhere else it is a read whose
    /// carrier ends in the `Case` step (structural_access.md: "One `Case`
    /// step may end the carrier when the preceding carrier steps reach a
    /// sum. The final field is then a relevant scalar payload field of that
    /// exact declared case."), and whether the case is selected there is
    /// the checker's judgment.
    pub(in crate::lower) fn read_payload(
        &mut self,
        base: &Expression,
        case: usize,
        field: usize,
        expression: &Expression,
    ) -> Evaluation<Value> {
        let at = continuing!(self.located(base));
        let bound = self
            .selected
            .iter()
            .rev()
            .find(|chosen| chosen.place == at.place && chosen.case == Some(case))
            .and_then(|chosen| chosen.parameters.get(field).copied().flatten());
        if let Some(value) = bound {
            return Ok(Reached::Value(Value::Scalar(value)));
        }
        let step = Step::Payload {
            owner: at.record,
            case,
            field,
        };
        let leaf = self.step(at.place, step)?;
        let mut steps = at.path;
        steps.push(step);
        self.read_projected_scalar(at.root, leaf, &steps, expression)
            .map(Reached::Value)
    }

    /// Split a collection path at its live view descriptor. Scalar reads and
    /// writes use the same descriptor prefix and static path inside the element.
    pub(super) fn element_view_projection(
        &mut self,
        root: PlaceId,
        steps: &[Step],
    ) -> Checked<Option<(Located, ValueId, usize)>> {
        for (position, step) in steps.iter().enumerate() {
            if let Step::Index {
                owner, selector, ..
            } = *step
                && matches!(
                    self.record_type(owner)?.shape,
                    StorageShape::ElementView { .. }
                        | StorageShape::ByteSequence(
                            terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
                                | terminal_psi::ByteSequenceCarrier::BoundedView { .. }
                        )
                )
            {
                let descriptor = &steps[..position];
                let mut place = self.exact_root(root)?;
                for step in descriptor {
                    place = self.step(place, *step)?;
                }
                return Ok(Some((
                    Located {
                        root,
                        place,
                        path: descriptor.to_vec(),
                        record: owner,
                        fresh: false,
                    },
                    selector,
                    position,
                )));
            }
        }
        Ok(None)
    }

    pub(super) fn read_projected_scalar(
        &mut self,
        root: PlaceId,
        leaf: ExactPlaceId,
        steps: &[Step],
        expression: &Expression,
    ) -> Checked<Value> {
        self.readable_contents(root, steps, expression.source)?;
        if let Some((view, index, position)) = self.element_view_projection(root, steps)? {
            let suffix = &steps[position + 1..];
            if let Some((rel, owner)) = suffix.iter().enumerate().find_map(|(offset, step)| {
                if let Step::Referent { owner } = *step {
                    Some((offset, owner))
                } else {
                    None
                }
            }) && self.record_type(owner)?.is_copyable()
            {
                let carrier_steps = &steps[..position + 1 + rel];
                self.measure_indexed_views(root, carrier_steps, expression.source)?;
                let operation = self.operation_identity(expression.source);
                let path = self.storage_path(
                    carrier_steps,
                    ExecutionSite::Operation(operation),
                    expression.source,
                )?;
                let value_type = ValueType::Record(
                    owner,
                    crate::body::Qualification::NONE,
                    crate::body::Regions::NONE,
                );
                let (copy, exact) = self.produce(
                    operation,
                    value_type,
                    OperationKind::StructuralLeafCopy { source: root, path },
                )?;
                self.write(
                    exact,
                    ProgramPoint::AfterOperation(operation),
                    Content::Overwritten,
                )?;
                let rest = &steps[position + 1 + rel..];
                let mut rest_leaf = exact;
                for step in rest {
                    rest_leaf = self.step(rest_leaf, *step)?;
                }
                return self.read_projected_scalar(copy, rest_leaf, rest, expression);
            }
            let scalar = expression
                .result
                .and_then(ValueType::scalar)
                .ok_or_else(|| self.internal("a scalar place has no scalar result"))?;
            let Step::Index { contract, .. } = steps[position] else {
                return Err(self.internal("an element view read lost its collection contract"));
            };
            // Demand the read element leaf's storage snapshot (mirroring
            // `read_primitive_leaf`) so demand-driven `name_contents` keeps
            // `StorageContent` available for element-view reads without eagerly
            // expanding unread sibling fields of the element record.
            self.name_contents(leaf, ValueType::plain(scalar))?;
            return self.read_element_view(
                &view,
                index,
                contract,
                suffix,
                scalar,
                expression.source,
            );
        }
        self.name_passed_clauses(root, steps)?;
        self.read_primitive_leaf(root, leaf, steps, expression)
    }

    /// Read permission comes from each reference or view crossed on the way to
    /// the contents. Check it before substituting a value known from a store.
    pub(super) fn readable_contents(
        &self,
        root: PlaceId,
        steps: &[Step],
        source: SourceOrigin,
    ) -> Checked<()> {
        self.require_path_access(root, steps, source, StructuralAccess::SharedBorrow)
    }

    pub(super) fn require_path_access(
        &self,
        root: PlaceId,
        steps: &[Step],
        source: SourceOrigin,
        requested: StructuralAccess,
    ) -> Checked<()> {
        let check = |access| require_access(self.id, source, access, requested);
        if let Some(access) = self.root_loan_access(root) {
            check(access)?;
        }
        for step in steps {
            let owner = match step {
                Step::Referent { owner } | Step::Index { owner, .. } => *owner,
                Step::Field { .. } | Step::Payload { .. } => continue,
            };
            match self.record_type(owner)?.shape {
                StorageShape::Reference { access, .. }
                | StorageShape::ElementView {
                    access: Some(access),
                    ..
                }
                | StorageShape::ByteSequence(
                    terminal_psi::ByteSequenceCarrier::BorrowedView {
                        access: Some(access),
                    }
                    | terminal_psi::ByteSequenceCarrier::BoundedView {
                        access: Some(access),
                        ..
                    },
                ) => check(access)?,
                StorageShape::Opaque
                | StorageShape::BorrowingOpaque { .. }
                | StorageShape::TypeParameter(_)
                | StorageShape::Record(_)
                | StorageShape::Sum(_)
                | StorageShape::ByteSequence(_)
                | StorageShape::ElementView { .. }
                | StorageShape::FixedArray { .. }
                | StorageShape::AtomicCell(..)
                | StorageShape::PrimitiveScalar { .. } => {}
            }
        }
        Ok(())
    }

    pub(super) fn read_primitive_leaf(
        &mut self,
        root: PlaceId,
        leaf: ExactPlaceId,
        steps: &[Step],
        expression: &Expression,
    ) -> Checked<Value> {
        let Some(ValueType::Scalar(carrier, qualification)) = expression.result else {
            return Err(self.internal("a scalar place has no scalar result"));
        };
        self.name_contents(leaf, ValueType::plain(carrier))?;
        let value = match self.incoming_read(
            root,
            leaf,
            steps,
            (carrier, qualification),
            expression.source,
        )? {
            Some(joined) => joined,
            None => self.primitive_read(root, steps, carrier, expression.source)?,
        };
        Ok(Value::Scalar(value))
    }

    pub(in crate::lower) fn primitive_read(
        &mut self,
        root: PlaceId,
        steps: &[Step],
        scalar_type: ScalarType,
        source: SourceOrigin,
    ) -> Checked<ValueId> {
        let operation = self.operation_identity(source);
        let path = self.storage_path(steps, ExecutionSite::Operation(operation), source)?;
        let Value::Scalar(value) = self.emit(
            operation,
            Some(scalar_type),
            OperationKind::PrimitiveScalarRead { source: root, path },
        )?
        else {
            return Err(self.internal("a primitive read has no scalar result"));
        };
        Ok(value)
    }

    pub(in crate::lower) fn read_referent(&mut self, expression: &Expression) -> Evaluation<Value> {
        let (root, steps, exact, _) = continuing!(self.capture_place(expression));
        self.read_projected_scalar(root, exact, &steps, expression)
            .map(Reached::Value)
    }

    pub(in crate::lower) fn read_field(
        &mut self,
        base: &Expression,
        field: usize,
        expression: &Expression,
    ) -> Evaluation<Value> {
        let at = continuing!(self.located(base));
        let step = Step::Field {
            owner: at.record,
            field,
        };
        let leaf = self.step(at.place, step)?;
        let mut steps = at.path;
        steps.push(step);
        if let Some(projection) = self
            .records
            .field_openings
            .get(self.id, expression.source)
            .cloned()
        {
            self.readable_contents(at.root, &steps, expression.source)?;
            if self.element_view_projection(at.root, &steps)?.is_some() {
                return Err(self.internal(
                    "a projected package in a dynamic element view has no checked value path",
                ));
            }
            let Some(ValueType::Scalar(carrier, _)) = expression.result else {
                return Err(
                    self.internal("a materialized package field is missing its scalar type")
                );
            };
            // The place keeps its declared schema even when later reads of
            // that same storage produce a different scoped callable type.
            let stored = self
                .record_type(at.record)?
                .fields()
                .get(field)
                .ok_or_else(|| self.internal("a projected field has no structural identity"))?;
            let field_id = stored.id;
            let stored_type = stored.value_type;
            self.name_passed_clauses(at.root, &steps)?;
            self.name_contents(leaf, stored_type)?;
            let operation = self.operation_identity(expression.source);
            let path = self.storage_path(
                &steps,
                ExecutionSite::Operation(operation),
                expression.source,
            )?;
            let Some((StructuralPathSegment::Field(_), subject_path)) = path.split_last() else {
                return Err(self.internal("a package field read has no final field projection"));
            };
            let subject = StructuralArgument {
                place: at.root,
                path: (subject_path.to_vec()).into(),
                access: StructuralAccess::SharedBorrow,
            };
            let result = self.emit(
                operation,
                Some(carrier),
                OperationKind::PrimitiveScalarRead {
                    source: at.root,
                    path,
                },
            )?;
            let descriptor = match (carrier, &result) {
                (ScalarType::Callable(_), Value::Scalar(value)) => Some(*value),
                _ => None,
            };
            self.package_projection_site(
                projection, subject, at.record, field_id, operation, descriptor,
            )?;
            return Ok(Reached::Value(result));
        }
        self.read_projected_scalar(at.root, leaf, &steps, expression)
            .map(Reached::Value)
    }

    pub(in crate::lower) fn read_index(
        &mut self,
        base: &Expression,
        index: &Expression,
        contract: &crate::body::CollectionContract,
        expression: &Expression,
    ) -> Evaluation<Value> {
        let at = continuing!(self.located(base));
        let (element, _, _) = self.array_element(at.record)?;
        let step = continuing!(self.index_step(at.record, element, at.place, index, contract));
        let leaf = self.step(at.place, step)?;
        let mut steps = at.path;
        steps.push(step);
        self.read_projected_scalar(at.root, leaf, &steps, expression)
            .map(Reached::Value)
    }

    pub(super) fn read_element_view(
        &mut self,
        at: &Located,
        index: ValueId,
        contract: usize,
        steps: &[Step],
        scalar_type: ScalarType,
        source: SourceOrigin,
    ) -> Checked<Value> {
        if steps.iter().any(|step| {
            !matches!(
                step,
                Step::Field { .. } | Step::Index { fixed: Some(_), .. }
            )
        }) {
            let mut error = refuse(
                self.id,
                Construct::Machine,
                Unserved::Expression("slice element read without a static scalar projection"),
            );
            error.source_span = source.span();
            return Err(error);
        }
        let (_, length) = self.collection_length_value(at, source)?;
        let operation = self.operation_identity(source);
        let site = ExecutionSite::Operation(operation);
        let descriptor = self.storage_path(&at.path, site, source)?;
        let path = self.storage_path(steps, site, source)?;
        let contract = self
            .pending_collection_contracts
            .get(contract)
            .cloned()
            .ok_or_else(|| self.internal("an element view read lost its collection contract"))?;
        let obligation = self
            .collection_requirement(
                contract,
                site,
                self.here()?,
                at.place,
                Some(length),
                vec![index],
                None,
                source,
            )?
            .ok_or_else(|| self.internal("element view read contract owes no bound requirement"))?;
        self.emit(
            operation,
            Some(scalar_type),
            OperationKind::ElementViewRead {
                source: StructuralArgument {
                    place: at.root,
                    path: (descriptor).into(),
                    access: StructuralAccess::SharedBorrow,
                },
                index,
                length,
                obligation,
                path,
            },
        )
    }

    /// A projected operation owes a bound for each runtime-sized view it crosses.
    /// Measure the outer descriptors first so each nested measurement has the
    /// bounds it needs for its own path. Fixed arrays carry their extent in the type.
    pub(super) fn measure_indexed_views(
        &mut self,
        root: PlaceId,
        steps: &[Step],
        source: SourceOrigin,
    ) -> Checked<()> {
        for (offset, step) in steps.iter().enumerate() {
            if let Step::Index {
                owner, fixed: None, ..
            } = *step
                && self
                    .record_type(owner)?
                    .shape
                    .descriptor_length_operation()
                    .is_some()
            {
                let prefix = &steps[..offset];
                let mut place = self.exact_root(root)?;
                for &step in prefix {
                    place = self.step(place, step)?;
                }
                let descriptor = Located {
                    root,
                    place,
                    path: prefix.to_vec(),
                    record: owner,
                    fresh: false,
                };
                self.collection_length_value(&descriptor, source)?;
            }
        }
        Ok(())
    }

    /// Observe the selected collection without taking custody of its contents.
    /// Moves the lowered storage path directly into the length operation when
    /// the caller does not need a separate `StructuralArgument` copy.
    fn collection_length_value(
        &mut self,
        at: &Located,
        source: SourceOrigin,
    ) -> Checked<(Option<semantic_vocabulary::StructuralFieldId>, ValueId)> {
        let read = self
            .record_type(at.record)?
            .shape
            .length_operation()
            .ok_or_else(|| self.internal("a length observation requires a readable collection"))?;
        self.name_contents(at.place, ValueType::record(at.record))?;
        let operation = self.operation_identity(source);
        let mut path = self.storage_path(&at.path, ExecutionSite::Operation(operation), source)?;
        let field = match at.path.last() {
            Some(step @ (Step::Field { .. } | Step::Payload { .. }))
                if self.is_stored_view(at.record)? =>
            {
                Some(self.declared(*step)?.id)
            }
            _ => None,
        };
        let kind = match field {
            Some(field) => {
                path.pop();
                OperationKind::StructuralByteSequenceFieldLength {
                    source: at.root,
                    path,
                    field,
                }
            }
            None => read(StructuralArgument {
                place: at.root,
                path: path.into(),
                access: StructuralAccess::SharedBorrow,
            }),
        };
        let count = ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                .expect("u64 is valid"),
        );
        let Value::Scalar(length) = self.emit(operation, Some(count), kind)? else {
            return Err(self.internal("a length observation produced no scalar"));
        };
        Ok((field, length))
    }

    /// Observe the selected collection without taking custody of its contents.
    /// Stored byte views retain their field operation. An inline array takes
    /// its count from the declaration reached by this exact projection.
    pub(super) fn collection_length_at(
        &mut self,
        at: &Located,
        source: SourceOrigin,
    ) -> Checked<(
        StructuralArgument,
        Option<semantic_vocabulary::StructuralFieldId>,
        ValueId,
    )> {
        let read = self
            .record_type(at.record)?
            .shape
            .length_operation()
            .ok_or_else(|| self.internal("a length observation requires a readable collection"))?;
        self.name_contents(at.place, ValueType::record(at.record))?;
        let operation = self.operation_identity(source);
        let mut path = self.storage_path(&at.path, ExecutionSite::Operation(operation), source)?;
        let field = match at.path.last() {
            Some(step @ (Step::Field { .. } | Step::Payload { .. }))
                if self.is_stored_view(at.record)? =>
            {
                Some(self.declared(*step)?.id)
            }
            _ => None,
        };
        let kind = match field {
            Some(field) => {
                path.pop();
                OperationKind::StructuralByteSequenceFieldLength {
                    source: at.root,
                    path: path.clone(),
                    field,
                }
            }
            None => read(StructuralArgument {
                place: at.root,
                path: (path.clone()).into(),
                access: StructuralAccess::SharedBorrow,
            }),
        };
        let count = ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                .expect("u64 is valid"),
        );
        let Value::Scalar(length) = self.emit(operation, Some(count), kind)? else {
            return Err(self.internal("a length observation produced no scalar"));
        };
        let source = StructuralArgument {
            place: at.root,
            path: path.into(),
            access: StructuralAccess::SharedBorrow,
        };
        Ok((source, field, length))
    }

    // A byte observation also reads each descriptor on the way to its
    // operand. Measure those after the selectors have been evaluated and
    // before forming the inner length's own runtime-index obligations.
    fn measure_byte_view_path(&mut self, at: &Located, source: SourceOrigin) -> Checked<()> {
        if !matches!(
            self.record_type(at.record)?.shape,
            StorageShape::ByteSequence(terminal_psi::ByteSequenceCarrier::BorrowedView {
                access: None
                    | Some(StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow),
            })
        ) {
            return Err(self.internal("a byte observation has no byte descriptor"));
        }
        self.measure_indexed_views(at.root, &at.path, source)
    }

    fn measured_byte_view_length(
        &mut self,
        at: &Located,
        source: SourceOrigin,
    ) -> Checked<(Option<semantic_vocabulary::StructuralFieldId>, ValueId)> {
        self.measure_byte_view_path(at, source)?;
        self.collection_length_value(at, source)
    }

    pub(super) fn measured_byte_view(
        &mut self,
        at: &Located,
        source: SourceOrigin,
    ) -> Checked<terminal_psi::control_flow::ByteSequenceOperand> {
        use terminal_psi::control_flow::ByteSequenceOperand;
        self.measure_byte_view_path(at, source)?;
        let (source, field, length) = self.collection_length_at(at, source)?;
        Ok(match field {
            Some(field) => ByteSequenceOperand::Field {
                source,
                field,
                length,
            },
            None => ByteSequenceOperand::Whole { source, length },
        })
    }

    /// Capture the view once, before evaluating any offset or replacement.
    /// The ordinary loan keeps both the exact backing and temporary lifetime.
    pub(super) fn byte_view_argument(
        &mut self,
        base: &Expression,
        expected: language_core::ReferenceAccess,
        has_later_argument: bool,
    ) -> Evaluation<(Located, Option<PlaceId>)> {
        let ExpressionKind::Borrow { access, place, .. } = &base.kind else {
            return Err(self.internal("a byte observation has no formed argument loan"));
        };
        if *access != expected {
            return Err(self.internal("a byte observation changed its argument access"));
        }
        let Some(ValueType::Record(record, _, _)) = place.result else {
            return Err(self.internal("a byte observation has no structural argument"));
        };
        let lent = continuing!(self.lend(place, *access, has_later_argument));
        let at = Located {
            root: lent.argument.0,
            place: lent.place,
            path: lent.argument.1,
            record,
            fresh: false,
        };
        Ok(Reached::Value((at, lent.temporary)))
    }

    pub(super) fn measured_byte_word_length(
        &mut self,
        at: &Located,
        source: SourceOrigin,
    ) -> Checked<ValueId> {
        let (field, length) = self.measured_byte_view_length(at, source)?;
        if field.is_some() {
            return Err(self.internal("byte word access requires a whole byte sequence view"));
        }
        Ok(length)
    }

    /// A primitive observes the ordinary argument loan once. Its descriptor
    /// capture and access remain the same as at a call; measuring the exact
    /// view neither grants another loan nor substitutes its whole backing.
    pub(in crate::lower) fn byte_sequence_predicate(
        &mut self,
        base: &Expression,
        predicate: semantic_vocabulary::ByteSequencePredicate,
        source: SourceOrigin,
    ) -> Evaluation<Value> {
        let (at, temporary) = continuing!(self.byte_view_argument(
            base,
            language_core::ReferenceAccess::Shared,
            false
        ));
        let operand = self.measured_byte_view(&at, source)?;
        let operation = self.operation_identity(source);
        let result = self.emit(
            operation,
            Some(ScalarType::BooleanBits(
                semantic_vocabulary::BooleanWidth::BYTE,
            )),
            OperationKind::ByteSequencePredicate { operand, predicate },
        )?;
        if let Some(home) = temporary {
            self.retire_homes(&[home], source)?;
        }
        Ok(Reached::Value(result))
    }

    pub(in crate::lower) fn storage_location(
        &mut self,
        query: terminal_psi::StorageLocationQuery,
        place: &Expression,
        first_element: Option<StructuralTypeId>,
        first_element_contract: Option<&crate::body::CollectionContract>,
        result: ScalarType,
        source: SourceOrigin,
    ) -> Evaluation<Value> {
        let (root, steps) = if let Some(element) = first_element {
            let at = continuing!(self.located(place));
            let zero = Expression {
                call_context: None,
                source,
                result: Some(ValueType::plain(result)),
                kind: ExpressionKind::Integer(IntegerValue::Unsigned(0)),
            };
            let contract = first_element_contract.ok_or_else(|| {
                self.internal("storage location first-element index lost its collection contract")
            })?;
            let first = continuing!(self.index_step(at.record, element, at.place, &zero, contract));
            let mut path = at.path;
            path.push(first);
            (at.root, path)
        } else {
            let (root, steps, _, _) = continuing!(self.capture_place(place));
            (root, steps)
        };
        // The bound belongs to the finished path, after evaluating its selectors.
        self.measure_indexed_views(root, &steps, source)?;
        let operation = self.operation_identity(source);
        let path = self.storage_path(&steps, ExecutionSite::Operation(operation), source)?;
        let argument = StructuralArgument {
            place: root,
            path: path.into(),
            access: StructuralAccess::SharedBorrow,
        };
        self.emit(
            operation,
            Some(result),
            match query {
                terminal_psi::StorageLocationQuery::Address => {
                    OperationKind::StorageAddress { source: argument }
                }
                terminal_psi::StorageLocationQuery::Alignment => {
                    OperationKind::StorageAlignment { source: argument }
                }
            },
        )
        .map(Reached::Value)
    }

    pub(in crate::lower) fn measure_collection(
        &mut self,
        base: &Expression,
        measure: crate::declaration_selection::CollectionMeasure,
        source: SourceOrigin,
    ) -> Evaluation<Value> {
        if measure != crate::declaration_selection::CollectionMeasure::Length {
            return Err(self.internal("a collection measure has no canonical operation"));
        }
        let mut at = continuing!(self.located(base));
        self.measure_indexed_views(at.root, &at.path, source)?;
        // A view stored in an element of another view, such as
        // `partitions[selected].records`, is measured through its captured
        // element, as a store through it is. Native code locates the
        // descriptor from that element; it cannot lay out the outer
        // view's open element sequence to project a field from it.
        if !at.fresh
            && self
                .element_view_projection(at.root, &at.path)?
                .is_some_and(|(_, _, position)| position + 1 < at.path.len())
        {
            let (root, path, place) = self.capture_view_element(
                at.root,
                at.path,
                at.place,
                StructuralAccess::SharedBorrow,
                source,
            )?;
            at = Located {
                root,
                place,
                path,
                record: at.record,
                fresh: false,
            };
        }
        let (_, length) = self.collection_length_value(&at, source)?;
        if at.fresh {
            self.retire_homes(&[at.root], source)?;
        }
        Ok(Reached::Value(Value::Scalar(length)))
    }

    /// Storage equality uses the reader's selected intrinsic meaning.
    pub(in crate::lower) fn structural_equal(
        &mut self,
        left: &Expression,
        right: &Expression,
        source: SourceOrigin,
    ) -> Evaluation<Value> {
        let Some(ValueType::Record(record, _, _)) = left.result else {
            return Err(self.internal("storage equality has no structural operand"));
        };
        let data = self.record_type(record)?;
        if data.cases().is_empty() {
            return self.byte_equal(left, right, source);
        }
        // A payload-free case constructor evaluates nothing. Retain the
        // ordinary single-membership lowering for this constant operand.
        if let ExpressionKind::Case { case, fields, .. } = &right.kind
            && fields.is_empty()
            && data.is_copyable()
            && data.cleanup.is_none()
        {
            return self.case_membership(
                left,
                *case,
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                source,
            );
        }
        self.enum_equal(left, right, source)
    }

    /// Save the left value before evaluating the right. Each saved Boolean
    /// observes one retained case identity, rather than a representation tag.
    /// The right dispatch returns the saved Boolean of its selected case:
    /// both operands are evaluated once, with linear work in the case roster
    /// and no pairwise expansion (data_and_literals.md, "Value equality").
    pub(super) fn enum_equal(
        &mut self,
        left: &Expression,
        right: &Expression,
        source: SourceOrigin,
    ) -> Evaluation<Value> {
        let left = continuing!(self.located(left));
        let cases = self.record_type(left.record)?.cases();
        let mut observed = Vec::with_capacity(cases.len());
        for case in cases {
            let Value::Scalar(value) = self.case_membership_at(
                &left,
                case.id,
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                source,
            )?
            else {
                return Err(self.internal("a case membership has no Boolean value"));
            };
            observed.push(value);
        }
        let right = continuing!(self.located(right));
        let mut temporaries = [left.root, right.root];
        let mut temp_len = 0usize;
        if left.fresh {
            temporaries[temp_len] = left.root;
            temp_len += 1;
        }
        if right.fresh {
            temporaries[temp_len] = right.root;
            temp_len += 1;
        }
        let temporaries = &temporaries[..temp_len];
        let roster = (0..cases.len()).collect::<Vec<_>>();
        let (blocks, _) = continuing!(self.select_at(right, &roster, None, source, None));
        let join = self.block(source);
        let result = self.value(
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            ValueOrigin::BlockParameter {
                block: join,
                position: 0,
            },
        );
        self.parameter(
            join,
            result,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        )?;
        for ((block, _), value) in blocks.into_iter().zip(observed) {
            self.enter(block);
            if !temporaries.is_empty() {
                self.retire_homes(temporaries, source)?;
            }
            self.jump_with_structural(join, vec![value], Vec::new(), source)?;
        }
        self.enter(join);
        Ok(Reached::Value(Value::Scalar(result)))
    }

    // A runtime-index obligation belongs to one execution site. Capture
    // the selected element on a shared edge before observing the pair:
    // both adjacent lengths and the equality can then refer to the same
    // descriptors without reusing a length operation's selector proof.
    fn byte_comparison_operand(&mut self, expression: &Expression) -> Evaluation<Located> {
        let mut at = continuing!(self.located(expression));
        (at.root, at.path, at.place) = self.capture_view_element(
            at.root,
            at.path,
            at.place,
            StructuralAccess::SharedBorrow,
            expression.source,
        )?;
        Ok(Reached::Value(at))
    }

    /// `left == right` on two borrowed byte views. Each operand is located
    /// in source order, then each is measured, then the two are compared:
    /// the comparison names each measurement as the length of its operand
    /// (byte_views.md, "The operand retains its own dominating length
    /// observation, readable access, and establishment").
    pub(super) fn byte_equal(
        &mut self,
        left: &Expression,
        right: &Expression,
        source: SourceOrigin,
    ) -> Evaluation<Value> {
        let left = continuing!(self.byte_comparison_operand(left));
        let right = continuing!(self.byte_comparison_operand(right));
        let left = self.measured_byte_view(&left, source)?;
        let right = self.measured_byte_view(&right, source)?;
        let operation = self.operation_identity(source);
        self.emit(
            operation,
            Some(ScalarType::BooleanBits(
                semantic_vocabulary::BooleanWidth::BYTE,
            )),
            OperationKind::ByteSequenceEqual { left, right },
        )
        .map(Reached::Value)
    }

    /// `view[index]` on a borrowed byte view. The view is measured and then
    /// read, in that order and with nothing between: the read names the
    /// measurement as its length and owes `index < length` against it
    /// (byte_views.md, `ByteSequenceRead`: "dominating length observation of
    /// the identical view; checked `index < length`"). The base is located
    /// before the index is evaluated, as source order has it.
    pub(in crate::lower) fn read_byte_element(
        &mut self,
        base: &Expression,
        index: &Expression,
        contract: &crate::body::CollectionContract,
        source: SourceOrigin,
    ) -> Evaluation<Value> {
        let at = continuing!(self.located(base));
        let selector = continuing!(self.scalar(index));
        let (field, length) = self.measured_byte_view_length(&at, source)?;
        let operation = self.operation_identity(source);
        let before = self.here()?;
        let obligation = self
            .collection_requirement(
                contract.clone(),
                ExecutionSite::Operation(operation),
                before,
                at.place,
                Some(length),
                vec![selector],
                None,
                source,
            )?
            .ok_or_else(|| self.internal("byte element read contract owes no bound requirement"))?;
        let read = match field {
            Some(field) => {
                // Runtime selectors keep their SSA values, but this read owns
                // its own path obligations independently of the measurement.
                let mut path =
                    self.storage_path(&at.path, ExecutionSite::Operation(operation), source)?;
                path.pop();
                OperationKind::StructuralByteSequenceFieldRead {
                    source: at.root,
                    path,
                    field,
                    index: selector,
                    length,
                    obligation,
                }
            }
            None => {
                // Runtime selectors keep their SSA values, but this read owns
                // its own path obligations independently of the measurement.
                let path =
                    self.storage_path(&at.path, ExecutionSite::Operation(operation), source)?;
                OperationKind::ByteSequenceRead {
                    source: StructuralArgument {
                        place: at.root,
                        path: path.into(),
                        access: StructuralAccess::SharedBorrow,
                    },
                    index: selector,
                    length,
                    obligation,
                }
            }
        };
        let byte = ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 8)
                .expect("u8 is valid"),
        );
        self.emit(operation, Some(byte), read).map(Reached::Value)
    }

    /// Lowers `load_u32_le(bytes, offset)` / `load_u64_le(bytes, offset)` to a
    /// preceding `ByteSequenceLength` measurement and a wide `ByteSequenceRead`
    /// guarded by `OperationSafety` (`embed(offset) + width <= embed(length)`).
    pub(in crate::lower) fn read_byte_word(
        &mut self,
        base: &Expression,
        index: &Expression,
        bits: u16,
        source: SourceOrigin,
    ) -> Evaluation<Value> {
        let (at, temporary) = continuing!(self.byte_view_argument(
            base,
            language_core::ReferenceAccess::Shared,
            true
        ));
        let selector = continuing!(self.scalar(index));
        let length = self.measured_byte_word_length(&at, source)?;
        let operation = self.operation_identity(source);
        let before = self.here()?;
        let obligation = self.obligation(
            ObligationKind::OperationSafety {
                site: ExecutionSite::Operation(operation),
            },
            before,
            source,
        );
        let path = self.storage_path(&at.path, ExecutionSite::Operation(operation), source)?;
        let read = OperationKind::ByteSequenceRead {
            source: StructuralArgument {
                place: at.root,
                path: path.into(),
                access: StructuralAccess::SharedBorrow,
            },
            index: selector,
            length,
            obligation,
        };
        let word = ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, bits)
                .expect("u32 or u64 is valid"),
        );
        let result = self.emit(operation, Some(word), read)?;
        if let Some(home) = temporary {
            self.retire_homes(&[home], source)?;
        }
        Ok(Reached::Value(result))
    }
}
