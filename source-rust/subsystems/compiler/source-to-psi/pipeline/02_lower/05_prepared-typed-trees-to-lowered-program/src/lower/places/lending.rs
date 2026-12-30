// Lowers structural copies, moves, affine local bindings, loan captures, and
// atomic accesses over places.

use super::*;

impl<'a> Lowering<'a> {
    // Statement boundaries split straight-line code into jump blocks. Only
    // diagnose an absent origin when an exact move dominates this crossing.
    fn moved_descriptor(&self, place: ExactPlaceId, root: PlaceId) -> bool {
        let Some(write) = self.writes.iter().rev().find(|write| write.place == place) else {
            return false;
        };
        let (Content::Vacated, ProgramPoint::AfterOperation(operation)) = (write.content, write.at)
        else {
            return false;
        };
        let Some(mut block) = self.current else {
            return false;
        };
        while let Some(draft) = self.blocks.get(block) {
            if let Some(row) = draft.operations.iter().find(|row| row.id == operation) {
                return matches!(&row.kind, OperationKind::MoveStructuralValue { source } if source.place == root && source.path.is_empty());
            }
            let mut incoming = self.tables.edges.iter().filter(
                |(_, edge)| matches!(edge.destination, Destination::Block(target) if target == block),
            );
            let Some((_, edge)) = incoming.next() else {
                break;
            };
            // Stop at merges or back-edges so we only diagnose a move that
            // strictly dominates this crossing.
            if incoming.next().is_some() || edge.source.get() >= block.get() {
                break;
            }
            block = edge.source;
        }
        false
    }

    /// Evaluates a record-typed expression to a root that holds its value
    /// and that nothing else names. A literal or call is its own fresh root;
    /// a slot or member path is copied only with declared copy permission.
    /// Owned transport vacates that region with `MoveStructuralValue`; an
    /// exclusive borrowed source uses `MoveStructuralField`, retaining its
    /// storage and restoration debt instead of consuming the incoming loan.
    pub(in crate::lower) fn record(&mut self, expression: &Expression) -> Evaluation<PlaceId> {
        // A block's value is its final value, formed after its statements.
        if let ExpressionKind::Block { statements, value } = &expression.kind {
            for statement in statements.iter() {
                continuing!(self.statement(statement));
            }
            let Some(value) = value else {
                return Err(self.internal("a structural block value has no final value"));
            };
            return self.record(value);
        }
        let root = continuing!(self.owned_record(expression));
        if self.empty_owned_value(root) {
            // Keep the actual owned Empty expression as the completion. It
            // cannot initialize a receiver, form a call argument or become a
            // sibling value, so every consumer sees the same ended path.
            self.return_record(root, expression.source)?;
            Ok(Reached::Ended(expression.source))
        } else {
            Ok(Reached::Value(root))
        }
    }

    pub(super) fn owned_record(&mut self, expression: &Expression) -> Evaluation<PlaceId> {
        let value_type = expression
            .result
            .ok_or_else(|| self.internal("a structural operand has no complete value type"))?;
        let at = continuing!(self.located(expression));
        if at.fresh && at.path.is_empty() {
            return Ok(Reached::Value(at.root));
        }
        self.copy_or_move_record(at, value_type, expression)
    }

    /// A by-value read of a field bound by a match or transition reads the saved
    /// subject. Directly named places keep their ordinary move and restoration rules.
    fn uses_dispatch_field(&self, mut expression: &Expression) -> bool {
        let mut projected = false;
        loop {
            match &expression.kind {
                ExpressionKind::Field { base, .. }
                | ExpressionKind::Payload { base, .. }
                | ExpressionKind::Index { base, .. } => {
                    projected = true;
                    expression = base;
                }
                ExpressionKind::SavedSubject(_) => return projected,
                ExpressionKind::Slot(slot) => {
                    return projected
                        && matches!(self.slots.get(*slot), Some(Some(Bound::Observed(_))));
                }
                _ => return false,
            }
        }
    }

    fn copy_or_move_record(
        &mut self,
        at: Located,
        value_type: ValueType,
        expression: &Expression,
    ) -> Evaluation<PlaceId> {
        let source = expression.source;
        self.readable_contents(at.root, &at.path, source)?;
        let moving = !self.record_type(at.record)?.is_copyable();
        let root_access = self.root_loan_access(at.root);
        let borrowed = root_access.is_some();
        let mut window = borrowed;
        let mut exclusive_path = !borrowed || root_access == Some(StructuralAccess::MutableBorrow);
        for step in &at.path {
            if let Step::Referent { owner } = step {
                window = true;
                exclusive_path &= matches!(
                    self.record_type(*owner)?.shape,
                    StorageShape::Reference {
                        access: StructuralAccess::MutableBorrow,
                        ..
                    }
                );
            }
        }
        let view = self.element_view_projection(at.root, &at.path)?;
        if let Some((descriptor, _, _)) = &view {
            window = true;
            exclusive_path &= match self.record_type(descriptor.record)?.shape {
                StorageShape::ElementView {
                    access: Some(StructuralAccess::MutableBorrow),
                    ..
                }
                | StorageShape::ByteSequence(
                    terminal_psi::ByteSequenceCarrier::BorrowedView {
                        access: Some(StructuralAccess::MutableBorrow),
                    }
                    | terminal_psi::ByteSequenceCarrier::BoundedView {
                        access: Some(StructuralAccess::MutableBorrow),
                        ..
                    },
                ) => true,
                StorageShape::ElementView { access: None, .. }
                | StorageShape::ByteSequence(
                    terminal_psi::ByteSequenceCarrier::BorrowedView { access: None }
                    | terminal_psi::ByteSequenceCarrier::BoundedView { access: None, .. },
                ) => root_access == Some(StructuralAccess::MutableBorrow),
                _ => false,
            };
        }
        // ownership.md, "Borrowed-storage invariant windows": "An owned move
        // out of a place reached through `@mutable` may temporarily leave that
        // place unestablished." The move below vacates exactly that place;
        // whether it holds a value again where the borrow returns to its
        // owner is the checker's judgment of the lowered machine, not a
        // claim made here. A shared formal lends no such window. The empty
        // path selects the whole referent's contents, retaining its loan and
        // storage just as a projected window does.
        if moving && window && self.uses_dispatch_field(expression) {
            return Err(crate::reject(
                self.id,
                source,
                "a by-value pattern binding from borrowed storage requires a copyable field",
            ));
        }
        if moving && window && !exclusive_path {
            return Err(crate::reject(
                self.id,
                source,
                "cannot move a non-copyable value out of non-mutable borrowed storage",
            ));
        }
        // A hidden field has one declared storage type. Each extraction
        // produces the type belonging to the opening of this package value.
        let projection = match (
            self.records.field_openings.get(self.id, source),
            at.path.last(),
        ) {
            (Some(projection), Some(Step::Field { owner, field })) => {
                let stored = self
                    .record_type(*owner)?
                    .fields()
                    .get(*field)
                    .ok_or_else(|| self.internal("a projected field has no structural identity"))?;
                Some((projection.clone(), *owner, stored.id, stored.value_type))
            }
            _ => None,
        };
        self.name_contents(
            at.place,
            projection.as_ref().map_or(value_type, |row| row.3),
        )?;
        // Whole records still select an element. Retain this descriptor's
        // current length immediately before the indexed copy or move.
        if view.is_some() {
            self.measure_indexed_views(at.root, &at.path, source)?;
        }
        let operation = self.operation_identity(source);
        let path = self.storage_path(&at.path, ExecutionSite::Operation(operation), source)?;
        if let Some((projection, owner, field, _)) = projection {
            let Some((StructuralPathSegment::Field(_), subject_path)) = path.split_last() else {
                return Err(
                    self.internal("a hidden field extraction has no final field projection")
                );
            };
            let subject = StructuralArgument {
                place: at.root,
                path: (subject_path.to_vec()).into(),
                access: StructuralAccess::SharedBorrow,
            };
            self.package_projection_site(projection, subject, owner, field, operation, None)?;
        }
        let (root, exact) = self.produce(
            operation,
            value_type,
            if moving && window {
                OperationKind::MoveStructuralField {
                    source: at.root,
                    path,
                    field: None,
                }
            } else if moving {
                OperationKind::MoveStructuralValue {
                    source: StructuralArgument {
                        place: at.root,
                        path: path.into(),
                        access: StructuralAccess::Owned,
                    },
                }
            } else {
                OperationKind::StructuralLeafCopy {
                    source: at.root,
                    path,
                }
            },
        )?;
        // The copy's source is the operation's own `source` and `path`; the
        // row says only that the fresh root has new contents.
        self.write(
            exact,
            ProgramPoint::AfterOperation(operation),
            Content::Overwritten,
        )?;
        if moving {
            self.owner_changes.push(OwnerChange::Consumed(at.root));
            self.write(
                at.place,
                ProgramPoint::AfterOperation(operation),
                Content::Vacated,
            )?;
            if at.path.is_empty() && !borrowed {
                self.retire_homes(&[], source)?;
            }
        }
        Ok(Reached::Value(root))
    }

    /// A named affine local has its own home: the initializer transfers into
    /// it rather than becoming another name for a call result or parameter.
    /// Capture all operands before the continuation can dispose the previous
    /// binding. Only a `let` binds a record local: a later whole assignment
    /// stores into this home (`store`), so live loans see the write.
    pub(in crate::lower) fn bind_record(&mut self, expression: &Expression) -> Evaluation<PlaceId> {
        let Some(value_type @ ValueType::Record(record, _, _)) = expression.result else {
            return Err(self.internal("a scalar initializer is used as a record"));
        };
        let value = continuing!(self.record(expression));
        // A mutable omission literal creates the local's fresh storage directly.
        // Moving it through another affine home would consume its unfinished value.
        if expression.mutable_omission() || self.record_type(record)?.is_copyable() {
            return Ok(Reached::Value(value));
        }
        self.retire_homes(&[], expression.source)?;
        let reserve = self.operation_identity(expression.source);
        let (home, exact) = self.produce(
            reserve,
            value_type,
            OperationKind::EstablishStructuralLocal {},
        )?;
        self.write(
            exact,
            ProgramPoint::AfterOperation(reserve),
            Content::Vacated,
        )?;
        let store = self.operation_identity(expression.source);
        self.emit(
            store,
            None,
            OperationKind::StoreStructuralField {
                streaming: false,
                disposition: StructuralStoreDisposition::Vacant,
                destination: home,
                path: Vec::new(),
                field: None,
                value: StructuralArgument::whole(value, StructuralAccess::Owned),
            },
        )?;
        self.write(
            exact,
            ProgramPoint::AfterOperation(store),
            Content::Overwritten,
        )?;
        self.retire_homes(&[value], expression.source)?;
        Ok(Reached::Value(home))
    }

    /// The place a loan lends, as the call passes it: the lent place's root
    /// and storage path with the loan's access, the place's interned row,
    /// and where its authority comes from. loans.md: "Loan formation
    /// captures a place, not a live selector expression."
    ///
    /// Case and field steps stay on the loan, so checking still requires
    /// the selected case to be active. A scalar lender already has the
    /// home established at its binding.
    pub(in crate::lower) fn lend(
        &mut self,
        place: &Expression,
        access: language_core::ReferenceAccess,
        has_later_argument: bool,
    ) -> Evaluation<Lent> {
        let value_type = place
            .result
            .ok_or_else(|| self.internal("a loan of a Unit value"))?;
        let lent_access = borrowed_access(access);
        if matches!(place.kind, ExpressionKind::OwnedTemporary { .. }) {
            // A returned reference or a folded call can keep borrowing
            // this backing. It belongs to ordinary owned-root cleanup.
            let captured = continuing!(self.capture_place(place));
            return self
                .captured_loan(place, lent_access, captured, None)
                .map(Reached::Value);
        }
        let shared_view = match value_type {
            ValueType::Record(record, _, _) => match &self.record_type(record)?.shape {
                StorageShape::ByteSequence(carrier) if carrier.is_shared_readable_view() => {
                    Some(record)
                }
                StorageShape::ElementView {
                    access: Some(StructuralAccess::SharedBorrow),
                    ..
                } => Some(record),
                _ => None,
            },
            _ => None,
        };
        let (root, steps, exact, actual, temporary) = if let Some(record) = shared_view
            && access == language_core::ReferenceAccess::Shared
        {
            // A view argument captures its descriptor now, before later
            // arguments can replace the source slot. The ordinary copy
            // retains the original backing and its exact source version;
            // the call borrows this value, not the carrier's old home.
            if !self.record_type(record)?.is_copyable() {
                return Err(declaration::foreign_identity(
                    self.id,
                    "shared-view descriptor without copy permission",
                ));
            }
            // The copy is the same view, in the same domains
            // (`@[u8] in Path` lent to a formal of that type).
            let root = continuing!(self.record(place));
            (
                root,
                Vec::new(),
                self.exact_root(root)?,
                value_type,
                Some(root),
            )
        } else if matches!(value_type, ValueType::Record(..)) {
            // Structural values already have a canonical location. Borrow
            // that location without copying affine permission; a fresh
            // operation result is temporary for this call.
            let at = continuing!(self.located(place));
            let temporary = at.fresh.then_some(at.root);
            (at.root, at.path, at.place, value_type, temporary)
        } else {
            let (root, steps, exact, actual) = continuing!(self.capture_place(place));
            (root, steps, exact, actual, None)
        };
        // An address used after another operand or restored after an exclusive
        // call needs its own captured home. An immediate shared observation
        // can use the evaluated path at the call itself.
        let (root, steps, exact) = if has_later_argument || access.is_exclusive() {
            self.capture_view_element(root, steps, exact, lent_access, place.source)?
        } else {
            (root, steps, exact)
        };
        self.captured_loan(place, lent_access, (root, steps, exact, actual), temporary)
            .map(Reached::Value)
    }

    pub(super) fn captured_loan(
        &mut self,
        place: &Expression,
        lent_access: StructuralAccess,
        (root, steps, exact, actual): (PlaceId, Vec<Step>, ExactPlaceId, ValueType),
        temporary: Option<PlaceId>,
    ) -> Checked<Lent> {
        self.require_path_access(root, &steps, place.source, lent_access)?;
        // A reference or view captures its single operand at formation. Keep
        // the measured descriptor and selector together for its bounds check.
        // A staged call operand already holds its captured address in a root.
        self.measure_indexed_views(root, &steps, place.source)?;
        let value_type = place
            .result
            .ok_or_else(|| self.internal("a loan of a Unit value"))?;
        if actual.erased() != value_type.erased() {
            return Err(self.internal("a loan has another type than its captured place"));
        }
        self.name_contents(exact, value_type)?;
        if lent_access != StructuralAccess::SharedBorrow {
            self.touch_selected(exact)?;
        }
        let lender = if self.root_loan_access(root).is_some() {
            Lender::Incoming
        } else {
            Lender::Owner
        };
        Ok(Lent {
            argument: (root, steps, lent_access),
            place: exact,
            lender,
            temporary,
        })
    }

    pub(in crate::lower) fn atomic_access(
        &mut self,
        access: &crate::body::AtomicAccess,
        result: Option<ValueType>,
        source: SourceOrigin,
    ) -> Evaluation<Value> {
        let (root, steps, exact, _) = continuing!(self.capture_place(&access.place));
        let (root, steps, exact) = if access.operands.is_empty() {
            (root, steps, exact)
        } else {
            self.capture_view_element(root, steps, exact, StructuralAccess::SharedBorrow, source)?
        };
        let mut values = Vec::with_capacity(access.operands.len());
        for operand in access.operands.iter() {
            values.push(continuing!(self.scalar(operand)));
        }
        // A dynamic index is proved at the actual atomic access after the
        // arguments have been evaluated. Their operations can change the site.
        let operation = self.operation_identity(source);
        let path = self.storage_path(
            &steps,
            terminal_check_tables::obligations::ExecutionSite::Operation(operation),
            source,
        )?;
        let event = access.event.try_map(|position| {
            values.get(position).copied().ok_or_else(|| {
                self.internal("atomic event operand is outside its evaluation roster")
            })
        })?;
        let kind = OperationKind::AtomicAccess {
            place: root,
            path,
            event,
            resident_obligation: None,
        };
        if let (
            Some(ValueType::Record(record, _, _)),
            terminal_psi::AtomicAccessEvent::CompareExchange {
                expected,
                replacement,
                ..
            },
            language_core::atomic::AtomicExpressionResultCustody::Exchange(identity),
        ) = (result, event, access.result)
        {
            let scalar = self
                .tables
                .values
                .get(expected)
                .ok_or_else(|| self.internal("missing compared word"))?
                .scalar_type;
            let Value::Scalar(prior) = self.emit(operation, Some(scalar), kind)? else {
                return Err(self.internal("a decisive exchange did not produce its observation"));
            };
            // The observation is a resident: it has the compared word's
            // complete type, domains included.
            let resident = self.declared_qualification(expected)?;
            self.qualify(prior, resident)?;
            self.write(
                exact,
                ProgramPoint::AfterOperation(operation),
                Content::Overwritten,
            )?;
            let Value::Scalar(exchanged) = self.strict(
                crate::body::Strict::Equal,
                scalar,
                prior,
                expected,
                Some(ScalarType::BooleanBits(
                    semantic_vocabulary::BooleanWidth::BYTE,
                )),
                source,
            )?
            else {
                return Err(self.internal("a compared word did not produce a Boolean"));
            };
            // The decisive primitive returns its actual observation. Construct
            // the two specified result cases without another load of the cell.
            let [mismatch, success] = identity.cases() else {
                return Err(self.internal("a decisive exchange must have two cases"));
            };
            let payload = |case: &language_core::atomic::AtomicCompareExchangeOutcomeCaseSchema| {
                use language_core::atomic::AtomicCompareExchangeOutcomePayload::*;
                case.payload.map(|field| match field {
                    Proposed => replacement,
                    Observed | Displaced => prior,
                })
            };
            return self.select_cases(
                exchanged,
                record,
                (1, payload(success).as_slice()),
                (0, payload(mismatch).as_slice()),
                source,
            );
        }
        let value = match result {
            Some(ty @ ValueType::Record(..)) => {
                let (root, stored) = self.produce(operation, ty, kind)?;
                self.unknown_contents(stored, operation)?;
                self.name_contents(stored, ty)?;
                Value::Record(root)
            }
            Some(ValueType::Scalar(scalar, _)) => self.emit(operation, Some(scalar), kind)?,
            None => self.emit(operation, None, kind)?,
            Some(ValueType::Rigid(_)) => {
                return Err(self.internal("atomic event has a rigid result"));
            }
        };
        if event.modifies_resident() {
            self.write(
                exact,
                ProgramPoint::AfterOperation(operation),
                Content::Overwritten,
            )?;
        }
        if let (
            terminal_psi::AtomicAccessEvent::ReadModifyWrite {
                operation: update,
                operand,
                ..
            },
            Value::Scalar(prior),
            Some(ValueType::Scalar(scalar, resident)),
        ) = (event, &value, result)
            && let Some(installs) = &access.installs
        {
            let prior = *prior;
            self.atomic_resident_update(
                update, prior, operand, scalar, resident, installs, source,
            )?;
        }
        Ok(Reached::Value(value))
    }

    /// A read-modify-write installs `prior op operand` without naming it.
    /// The resident must stay in the cell's domains for every prior the
    /// cell can hold (concurrency.md, "Atomic operations"), so the installed
    /// value is computed from the observed prior, whose only facts are its
    /// domains, and established into them as any qualified value is.
    fn atomic_resident_update(
        &mut self,
        update: terminal_psi::AtomicReadModifyWrite,
        prior: semantic_vocabulary::ValueId,
        operand: semantic_vocabulary::ValueId,
        scalar: ScalarType,
        resident: crate::body::Qualification,
        installs: &crate::body::ResidentEstablishment,
        source: SourceOrigin,
    ) -> Checked<()> {
        use terminal_psi::AtomicReadModifyWrite as Update;
        let (left, right) = (prior, operand);
        let kind = match update {
            Update::FetchAdd => OperationKind::WrappingIntegerAdd { left, right },
            Update::FetchSub => OperationKind::WrappingIntegerSubtract { left, right },
            Update::FetchAnd => OperationKind::IntegerBitwiseAnd { left, right },
            Update::FetchOr => OperationKind::IntegerBitwiseOr { left, right },
            Update::FetchXor => OperationKind::IntegerBitwiseXor { left, right },
        };
        let operation = self.operation_identity(source);
        let Value::Scalar(installed) = self.emit(operation, Some(scalar), kind)? else {
            return Err(self.internal("an atomic update did not compute its resident"));
        };
        self.qualify(installed, crate::body::Qualification::NONE)?;
        let established = self.establish_predicates(
            installed,
            scalar,
            resident,
            &installs.clauses,
            &installs.const_values,
            installs.stated.as_ref(),
            source,
        )?;
        self.qualify(established, resident)
    }

    /// An immediate loan can use the exact backing of a fresh descriptor.
    /// A mutable source can lend just its write access without changing
    /// exclusivity. Keep stored descriptors, windows and mutable-to-shared
    /// reborrows on their own loan chain.
    pub(super) fn capture_loan_backing(
        &mut self,
        expression: &Expression,
        access: language_core::ReferenceAccess,
    ) -> Evaluation<(PlaceId, Vec<Step>, ExactPlaceId, ValueType)> {
        use language_core::ReferenceAccess::{Mutable, Shared, WriteOnly};

        if let ExpressionKind::Referent(descriptor) = &expression.kind
            && let ExpressionKind::Borrow {
                access: inner_access,
                place,
                window: None,
                ..
            } = &descriptor.kind
            && matches!(
                (*inner_access, access),
                (Shared, Shared) | (Mutable, Mutable | WriteOnly)
            )
            && let Some(ValueType::Record(reference, qualification, _)) = descriptor.result
            && let StorageShape::Reference {
                referent,
                access: declared_access,
            } = self.record_type(reference)?.shape
            && declared_access == borrowed_access(*inner_access)
            && place.result.map(ValueType::erased)
                == Some(self.storage_value_type(referent, qualification)?.erased())
            && expression.result.map(ValueType::erased) == place.result.map(ValueType::erased)
        {
            return self.capture_place(place);
        }
        self.capture_place(expression)
    }

    /// Capture an existing place using the same expression and declared
    /// storage types for a loan or assignment. Only index operands evaluate;
    /// a saved subject already holds its captured selectors.
    pub(super) fn capture_place(
        &mut self,
        expression: &Expression,
    ) -> Evaluation<(PlaceId, Vec<Step>, ExactPlaceId, ValueType)> {
        self.capture_place_as(expression, None)
    }

    pub(super) fn capture_place_as(
        &mut self,
        expression: &Expression,
        opened_field: Option<ValueType>,
    ) -> Evaluation<(PlaceId, Vec<Step>, ExactPlaceId, ValueType)> {
        let captured = match &expression.kind {
            ExpressionKind::OwnedTemporary {
                value, scalar_home, ..
            } => {
                let actual = value
                    .result
                    .ok_or_else(|| self.internal("a borrowed temporary has no carrier"))?;
                if let Some(home) = scalar_home {
                    let scalar = continuing!(self.scalar(value));
                    let root = self.establish_home(
                        scalar,
                        *home,
                        actual.qualification(),
                        expression.source,
                    )?;
                    self.statement_temporaries.push(root);
                    (root, Vec::new(), self.exact_root(root)?, actual)
                } else {
                    let at = continuing!(self.located(value));
                    if !at.fresh || !at.path.is_empty() {
                        return Err(
                            self.internal("a borrowed temporary did not produce its own storage")
                        );
                    }
                    self.statement_temporaries.push(at.root);
                    (at.root, at.path, at.place, actual)
                }
            }
            ExpressionKind::Slot(slot) => {
                let value_type = self.slot_type(*slot)?;
                let bound = *self.slot_mut(*slot)?;
                if let Some(Bound::Observed(index)) = bound {
                    let at = &self.observed[index];
                    return Ok(Reached::Value((
                        at.root(),
                        at.path().to_vec(),
                        at.place(),
                        value_type,
                    )));
                }
                let root = match bound {
                    Some(Bound::Home(root) | Bound::Record(root)) => root,
                    _ => return Err(self.internal("a captured slot holds no storage")),
                };
                (root, Vec::new(), self.exact_root(root)?, value_type)
            }
            ExpressionKind::Referent(descriptor) => {
                let Some(ValueType::Record(_, qualification, _)) = descriptor.result else {
                    return Err(self.internal("a reference crossing has no descriptor value"));
                };
                let mut at = continuing!(self.located(descriptor));
                let StorageShape::Reference { referent, .. } = self.record_type(at.record)?.shape
                else {
                    return Err(self.internal("a reference crossing lost its descriptor type"));
                };
                if at.path.is_empty() && self.moved_descriptor(at.place, at.root) {
                    return Err(crate::reject(
                        self.id,
                        expression.source,
                        "owned storage is used after its value was transferred or consumed",
                    ));
                }
                let step = Step::Referent { owner: at.record };
                at.place = self.step(at.place, step)?;
                at.path.push(step);
                let actual = expression
                    .result
                    .ok_or_else(|| self.internal("a referent has no value type"))?;
                if actual.erased() != self.storage_value_type(referent, qualification)?.erased() {
                    return Err(self.internal("a reference crossing changed its referent type"));
                }
                (at.root, at.path, at.place, actual)
            }
            ExpressionKind::Field { base, field } => {
                let (root, mut steps, parent, ValueType::Record(owner, _, _)) =
                    continuing!(self.capture_place(base))
                else {
                    return Err(self.internal("a field place crosses scalar storage"));
                };
                let step = Step::Field {
                    owner,
                    field: *field,
                };
                let value_type = opened_field.unwrap_or(self.declared(step)?.value_type);
                let exact = self.step(parent, step)?;
                steps.push(step);
                (root, steps, exact, value_type)
            }
            ExpressionKind::ByteElement {
                base,
                index,
                element,
                contract,
            } => {
                let (root, mut steps, parent, ValueType::Record(owner, _, _)) =
                    continuing!(self.capture_place(base))
                else {
                    return Err(self.internal("an indexed byte crosses scalar storage"));
                };
                if !matches!(
                    self.record_type(owner)?.shape,
                    StorageShape::ByteSequence(_)
                ) {
                    return Err(self.internal("an indexed byte has no byte storage"));
                }
                let value_type = self.storage_value_type(*element, Qualification::NONE)?;
                if !matches!(value_type, ValueType::Scalar(ScalarType::Integer(integer), Qualification::NONE)
                    if integer.sign() == semantic_vocabulary::IntegerSign::Unsigned && integer.bits() == Some(8) && !integer.is_address())
                {
                    return Err(self.internal("an indexed byte changed its actual scalar carrier"));
                }
                let step = continuing!(self.index_step(owner, *element, parent, index, contract));
                let exact = self.step(parent, step)?;
                steps.push(step);
                (root, steps, exact, value_type)
            }
            ExpressionKind::Index {
                base,
                index,
                contract,
            } => {
                let (root, mut steps, parent, ValueType::Record(owner, _, _)) =
                    continuing!(self.capture_place(base))
                else {
                    return Err(self.internal("an indexed place crosses scalar storage"));
                };
                let (element, qualification, _) = self.array_element(owner)?;
                let value_type = self.storage_value_type(element, qualification)?;
                let step = continuing!(self.index_step(owner, element, parent, index, contract));
                let exact = self.step(parent, step)?;
                steps.push(step);
                (root, steps, exact, value_type)
            }
            ExpressionKind::Payload { base, case, field } => {
                let (root, mut steps, parent, ValueType::Record(owner, _, _)) =
                    continuing!(self.capture_place(base))
                else {
                    return Err(self.internal("a payload place crosses scalar storage"));
                };
                let step = Step::Payload {
                    owner,
                    case: *case,
                    field: *field,
                };
                let value_type = self.declared(step)?.value_type;
                let exact = self.step(parent, step)?;
                steps.push(step);
                (root, steps, exact, value_type)
            }
            ExpressionKind::SavedSubject(_) => {
                let at = continuing!(self.located(expression));
                if at.fresh {
                    return Err(self.internal("a capture names newly produced storage"));
                }
                (at.root, at.path, at.place, ValueType::record(at.record))
            }
            _ => return Err(self.internal("a destination does not name existing storage")),
        };
        if expression
            .result
            .is_some_and(|declared| declared.erased() != captured.3.erased())
        {
            return Err(self.internal("a captured place has another declared type"));
        }
        Ok(Reached::Value(captured))
    }
}
