// Lowers local storage declarations, zeroed and vacant establishments,
// structural and byte-sequence stores, home retirement, and destination captures.

use super::*;

impl<'a> Lowering<'a> {
    /// `let x: T;`. The operations are the ones the current pipeline emits,
    /// so the module runs: a data home is `EstablishZeroedStructural` and a
    /// scalar home is `EstablishPrimitiveLocal` of a zero constant
    /// (structural_access.md: "`EstablishPrimitiveLocal` consumes an exactly
    /// typed SSA initializer and establishes the referent").
    ///
    /// A data local is logged as holding the zero value: one row for the
    /// root's new contents, then on each scalar leaf of the zero value a
    /// constant zero of the leaf's type. The zero value of a sum is its
    /// first declared case with a zeroed payload (data_and_literals.md:
    /// "The ordinary zero representation of a sum selects the first declared
    /// case and a recursively zeroed payload."), so only that case's payload
    /// leaves get a row. The current pipeline emits no constant for a data
    /// home; the constants here are what gives each leaf's content a value
    /// identity the module contains, as its own scalar home's constant does.
    /// The establishment owes every `requires` clause of the type and of
    /// each data-typed place of the zero value; whether they hold decides
    /// whether the storage is an established value (`terminal-psi-to-terminal-psi`).
    ///
    /// A scalar local is zero-constructed the same way
    /// (`local-without-initializer`): its home is logged as holding the
    /// zero constant it is established with. dependent_values.md: "If zero
    /// satisfies the default domain, the value is zero-constructible.
    /// Otherwise the type is gated: construction or checked qualification
    /// must establish the domain before observation." Every scalar type
    /// this route reads admits zero, including both IEEE float formats. A constrained
    /// scalar type is refused by the reader, so a scalar home owes no
    /// domain clause and is never gated.
    /// The zero value of `record` in a new root: the storage of `let x: T;`.
    /// The existing operation establishes the whole zero value. The checker
    /// derives queried scalar contents from this root; domain obligations
    /// still inspect the actual zero through the ordinary storage judgment.
    pub(super) fn establish_zeroed(
        &mut self,
        value_type: ValueType,
        source: SourceOrigin,
    ) -> Checked<(PlaceId, ExactPlaceId)> {
        let ValueType::Record(record, _, _) = value_type else {
            return Err(self.internal("zero construction has no complete structural carrier"));
        };
        self.admit_zeroed(record)?;
        let operation = self.operation_identity(source);

        let (root, exact) = self.produce(
            operation,
            value_type,
            OperationKind::EstablishZeroedStructural {},
        )?;
        let at = ProgramPoint::AfterOperation(operation);
        self.write(exact, at, Content::Overwritten)?;
        Ok((root, exact))
    }

    /// The home of `mutable x: T;` for a linear `T`. Zero is not a
    /// linear value: a linear value exists only once something establishes
    /// it, and uninitialized storage has no inferred zero or initialization
    /// (state_contracts.md). The home starts vacant, as a moved-from home
    /// does, so the first whole assignment fills it rather than replacing a
    /// value that would then have to be discarded, and a read before that
    /// assignment is refused as a use of unavailable storage.
    fn establish_vacant(
        &mut self,
        value_type: ValueType,
        source: SourceOrigin,
    ) -> Checked<PlaceId> {
        let reserve = self.operation_identity(source);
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
        Ok(home)
    }

    pub(in crate::lower) fn declare_local(
        &mut self,
        slot: usize,
        identity: Option<&str>,
        source: SourceOrigin,
    ) -> Checked<()> {
        let bound = match self.slot_type(slot)? {
            value_type @ ValueType::Record(record, _, _)
                if self.record_type(record)?.multiplicity
                    == terminal_psi::StructuralMultiplicity::Linear =>
            {
                Bound::Record(self.establish_vacant(value_type, source)?)
            }
            value_type @ ValueType::Record(..) => {
                Bound::Record(self.establish_zeroed(value_type, source)?.0)
            }
            ValueType::Scalar(scalar_type, qualification) => {
                let home = self
                    .records
                    .primitive(self.slot_type(slot)?, identity, self.id)?;
                let value = self.zero(scalar_type, source)?;
                // A builtin scalar admits the zero it is established with.
                Bound::Home(self.establish_home(value, home, qualification, source)?)
            }
        };
        *self.slot_mut(slot)? = Some(bound);
        Ok(())
    }

    /// A fresh read of a scalar local's home. structural_access.md:
    /// "`PrimitiveScalarRead` produces a fresh scalar observation of an
    /// established local ... A read is not equality with the initializer or
    /// a previous read: intervening stores and calls can change storage."
    pub(in crate::lower) fn read_home(
        &mut self,
        home: PlaceId,
        expression: &Expression,
    ) -> Checked<Value> {
        // A borrowed scalar formal's place holds the caller's value at entry.
        self.readable_contents(home, &[], expression.source)?;
        let place = self.exact_root(home)?;
        self.read_primitive_leaf(home, place, &[], expression)
    }

    /// `slot.path = value;`: the value, then one store into exactly the
    /// place the path selects, and one row saying what that place now holds.
    /// Sibling places get no row, so they keep their contents; no earlier
    /// row is edited, so what was known about the old value stays known.
    ///
    /// A scalar field is `StructuralScalarFieldStore`, whose path is the
    /// carrier and whose field is the leaf (structural_access.md: "An empty
    /// carrier path denotes a common field directly on the root"); a plain
    /// field has no declared range, so it carries no obligation ("unbounded
    /// fields must not carry one"). A record field is the ordinary
    /// structural replacement, `StoreStructuralField`, of a root that holds
    /// the already constructed value ("A whole record assignment constructs
    /// its operands before replacing the destination through the ordinary
    /// structural replacement operation ... Root, field, and indexed
    /// destinations do not change construction semantics or decompose the
    /// assignment into member stores"). A stored byte view is a byte field,
    /// replaced by `StructuralByteViewFieldStore` from the root that holds
    /// the source descriptor ("No length, capacity or bytes are retained:
    /// the slot takes the source's backing and extent"). A homed scalar
    /// local is `WriteOnlyPrimitiveStore` with an empty path.
    pub(in crate::lower) fn store(
        &mut self,
        destination: &Expression,
        value: &Expression,
        source: SourceOrigin,
    ) -> Evaluation<()> {
        self.store_with_streaming(destination, value, source, false)
    }

    pub(in crate::lower) fn store_with_streaming(
        &mut self,
        destination: &Expression,
        value: &Expression,
        source: SourceOrigin,
        streaming: bool,
    ) -> Evaluation<()> {
        // A byte of a view held directly by a binding keeps its descriptor
        // through any right-hand side, which can only lend the view. A view
        // held in a field can be replaced there by a call on the right-hand
        // side, so that byte is captured through the element path below like
        // any other view element.
        if let ExpressionKind::ByteElement {
            base,
            index,
            contract,
            ..
        } = &destination.kind
            && !(matches!(base.kind, ExpressionKind::Field { .. })
                && matches!(
                    value.kind,
                    ExpressionKind::Call { .. }
                        | ExpressionKind::Block { .. }
                        | ExpressionKind::Match { .. }
                ))
        {
            return self.store_byte_element(base, index, contract, value, source);
        }
        // Capturing visits the destination before the right-hand side and
        // retains each selector's exact SSA value in the existing Step roster.
        let projected = self
            .records
            .field_openings
            .get(self.id, destination.source)
            .cloned();
        let opened_type = projected.as_ref().and(destination.result);
        let (root, steps, place, expected) =
            continuing!(self.capture_place_as(destination, opened_type));
        self.require_path_access(root, &steps, source, StructuralAccess::WriteOnlyBorrow)?;
        let (root, steps, place) = self.capture_stored_referent(root, steps, place, source)?;
        // Direct scalar element writes on an exclusive scalar ElementView (`slice[i] = val`)
        // lower directly to `OperationKind::ElementViewWrite` without splitting a new basic
        // block + structural parameter + Loan via `capture_view_element` / `forward_borrow`
        // (mirroring `store_byte_element` and `read_element_view`). Nested field/array writes
        // into record elements (`rows[i].field = val`) keep the element-capture path so
        // field-granular loan tracking and default-requirement checks stay intact.
        if !streaming
            && projected.is_none()
            && let ValueType::Scalar(carrier, qualification) = expected
            && !matches!(carrier, ScalarType::Callable(_))
            && qualification.domains.is_empty()
            && let [
                Step::Index {
                    owner,
                    selector,
                    fixed: None,
                    collection_place,
                    contract,
                    ..
                },
            ] = steps.as_slice()
            && match self.record_type(*owner)?.shape {
                StorageShape::ElementView {
                    access: Some(StructuralAccess::MutableBorrow),
                    ..
                } => true,
                StorageShape::ElementView { access: None, .. } => {
                    self.root_loan_access(root) == Some(StructuralAccess::MutableBorrow)
                }
                _ => false,
            }
            && self.root_store_memberships(root).is_some_and(
                |(root_type, quals, proj_quals, add_quals)| {
                    quals.is_empty()
                        && proj_quals.is_empty()
                        && add_quals.is_empty()
                        && self.record_type(root_type).is_ok_and(|record| {
                            record.requires.is_empty()
                                && (self.root_loan_access(root).is_some()
                                    || record.multiplicity
                                        == terminal_psi::StructuralMultiplicity::Affine)
                        })
                },
            )
            && !self.primitive_store_has_restriction(root, &steps, &[], expected)?
        {
            if value.result.map(ValueType::erased) != Some(expected.erased()) {
                return Err(self.internal("a replacement has another type than its destination"));
            }
            let owner = *owner;
            let selector = *selector;
            let collection_place = *collection_place;
            let contract_index = *contract;
            self.require_path_access(root, &steps, source, StructuralAccess::MutableBorrow)?;
            self.name_passed_clauses(root, &steps)?;
            self.name_contents(collection_place, ValueType::record(owner))?;
            let stored = continuing!(self.scalar(value));
            let count = ScalarType::Integer(
                semantic_vocabulary::IntegerType::new(
                    semantic_vocabulary::IntegerSign::Unsigned,
                    64,
                )
                .expect("u64 is valid"),
            );
            let measurement = self.operation_identity(source);
            let Value::Scalar(length) = self.emit(
                measurement,
                Some(count),
                OperationKind::ElementViewLength {
                    source: StructuralArgument {
                        place: root,
                        path: terminal_psi::ThinList::new(),
                        access: StructuralAccess::SharedBorrow,
                    },
                },
            )?
            else {
                return Err(self.internal("an element view extent produced no scalar"));
            };
            let operation = self.operation_identity(source);
            let site = ExecutionSite::Operation(operation);
            let before = self.here()?;
            let element_path = Vec::new();
            let contract = self
                .pending_collection_contracts
                .get(contract_index)
                .cloned()
                .ok_or_else(|| {
                    self.internal("an element view write lost its collection contract")
                })?;
            let obligation = self
                .collection_requirement(
                    contract,
                    site,
                    before,
                    collection_place,
                    Some(length),
                    vec![selector],
                    None,
                    source,
                )?
                .ok_or_else(|| {
                    self.internal("element view write contract owes no bound requirement")
                })?;
            self.emit(
                operation,
                None,
                OperationKind::ElementViewWrite {
                    destination: StructuralArgument {
                        place: root,
                        path: terminal_psi::ThinList::new(),
                        access: StructuralAccess::MutableBorrow,
                    },
                    path: element_path,
                    index: selector,
                    value: stored,
                    length,
                    obligation,
                },
            )?;
            return Ok(Reached::Value(()));
        }
        // An incoming exclusive slice keeps its descriptor for the entire loan.
        // Retain the evaluated selector on the store itself: forwarding the
        // element as a new mutable loan would require it to be occupied even
        // when this store repairs a hole left by MoveStructuralField.
        // Omitted fields require an immediate constructor-to-store transfer.
        // Capture that element first so its bounds are checked on the edge,
        // leaving no length measurement between construction and replacement.
        let direct_element = !value.mutable_omission()
            && matches!(expected, ValueType::Record(..))
            && self.root_loan_access(root) == Some(StructuralAccess::MutableBorrow)
            && matches!(steps.as_slice(), [Step::Index { owner, fixed: None, .. }]
                if matches!(self.record_type(*owner)?.shape, StorageShape::ElementView { .. }));
        let (root, steps, place) = if direct_element {
            self.require_path_access(root, &steps, source, StructuralAccess::MutableBorrow)?;
            (root, steps, place)
        } else {
            self.capture_view_element(root, steps, place, StructuralAccess::MutableBorrow, source)?
        };
        self.name_passed_clauses(root, &steps)?;
        if value.result.map(ValueType::erased) != Some(expected.erased()) {
            return Err(self.internal("a replacement has another type than its destination"));
        }
        match expected {
            ValueType::Scalar(..) => {
                let stored = continuing!(self.scalar(value));
                let operation = self.operation_identity(source);

                let kind =
                    if let Some((step @ (Step::Field { .. } | Step::Payload { .. }), parent)) =
                        steps.split_last()
                    {
                        let field = self.declared(*step)?.id;
                        let mut storage =
                            self.storage_path(parent, ExecutionSite::Operation(operation), source)?;
                        if let Step::Payload { owner, case, .. } = step {
                            storage
                                .push(StructuralPathSegment::Case(self.case_of(*owner, *case)?.id));
                        }
                        if let (Step::Field { owner, .. }, Some(projection)) = (step, projected) {
                            let subject = StructuralArgument {
                                place: root,
                                path: (storage.clone()).into(),
                                access: StructuralAccess::SharedBorrow,
                            };
                            self.package_store_site(projection, subject, *owner, field, operation)?;
                        }
                        OperationKind::StructuralScalarFieldStore {
                            destination: root,
                            path: storage,
                            field,
                            value: stored,
                            range_obligation: None,
                        }
                    } else {
                        let storage =
                            self.storage_path(&steps, ExecutionSite::Operation(operation), source)?;
                        let range_obligation = if self
                            .primitive_store_has_restriction(root, &steps, &storage, expected)?
                        {
                            Some(self.safety(operation, source)?)
                        } else {
                            None
                        };
                        OperationKind::WriteOnlyPrimitiveStore {
                            destination: root,
                            path: storage,
                            value: stored,
                            range_obligation,
                        }
                    };
                self.emit(operation, None, kind)?;
                self.write(
                    place,
                    ProgramPoint::AfterOperation(operation),
                    Content::Value(stored),
                )
                .map(Reached::Value)
            }
            ValueType::Record(stored, _, _) => {
                let constructed = continuing!(self.record(value));
                if direct_element {
                    self.measure_indexed_views(root, &steps, source)?;
                }
                let operation = self.operation_identity(source);

                let mut storage =
                    self.storage_path(&steps, ExecutionSite::Operation(operation), source)?;
                let view_field = match steps.last() {
                    Some(step @ (Step::Field { .. } | Step::Payload { .. }))
                        if self.is_stored_view(stored)? =>
                    {
                        Some(self.declared(*step)?.id)
                    }
                    _ => None,
                };
                if let Some(projection) = projected {
                    let (
                        Some(Step::Field { owner, field }),
                        Some((StructuralPathSegment::Field(_), parent)),
                    ) = (steps.last(), storage.split_last())
                    else {
                        return Err(
                            self.internal("a dependent field store has no destination field")
                        );
                    };
                    let field = self
                        .record_type(*owner)?
                        .fields()
                        .get(*field)
                        .ok_or_else(|| self.internal("a dependent field store has no declaration"))?
                        .id;
                    let subject = StructuralArgument {
                        place: root,
                        path: (parent.to_vec()).into(),
                        access: StructuralAccess::SharedBorrow,
                    };
                    self.package_store_site(projection, subject, *owner, field, operation)?;
                }
                let kind = match view_field {
                    Some(field) => {
                        // The carrier is the path without the field itself.
                        storage.pop();
                        OperationKind::StructuralByteViewFieldStore {
                            destination: root,
                            path: storage,
                            field: Some(field),
                            source: constructed,
                            predicate_obligation: None,
                        }
                    }
                    None => OperationKind::StoreStructuralField {
                        streaming,
                        disposition: StructuralStoreDisposition::ReplaceDiscardable,
                        destination: root,
                        path: storage,
                        field: None,
                        value: StructuralArgument::whole(constructed, StructuralAccess::Owned),
                    },
                };
                // Only the literal written directly into this destination transfers its
                // initial debt. Assigning another local consumes that local as a value.
                if value.mutable_omission() {
                    let Some((StructuralPlaceKind::OperationResult { producer, .. }, _)) =
                        self.roots.get(constructed)
                    else {
                        return Err(self.internal("mutable literal has no constructor operation"));
                    };
                    self.tables
                        .mutable_omission_stores
                        .push((*producer, operation));
                }
                self.emit(operation, None, kind)?;
                self.write(
                    place,
                    ProgramPoint::AfterOperation(operation),
                    Content::Overwritten,
                )
                .map(Reached::Value)
            }
        }
    }

    /// Capture an indexed backing element before later operands execute. Its
    /// borrowed block parameter retains the requested access, not a copy of the
    /// descriptor slot. Bounds belong to that edge, so a later descriptor or
    /// selector replacement cannot redirect the captured store or loan.
    pub(super) fn capture_view_element(
        &mut self,
        root: PlaceId,
        steps: Vec<Step>,
        exact: ExactPlaceId,
        access: StructuralAccess,
        source: SourceOrigin,
    ) -> Checked<(PlaceId, Vec<Step>, ExactPlaceId)> {
        let Some((view, _, position)) = self.element_view_projection(root, &steps)? else {
            return Ok((root, steps, exact));
        };
        // Forwarding replaces this prefix with a new root. Check each
        // crossed reference before its original access disappears.
        self.require_path_access(root, &steps[..=position], source, access)?;
        let Step::Index {
            element: record, ..
        } = steps[position]
        else {
            return Err(self.internal("a captured element has no retained storage type"));
        };
        let qualification = match self.record_type(view.record)?.shape {
            StorageShape::ByteSequence(_) => Qualification::NONE,
            _ => self.array_element(view.record)?.1,
        };
        let block = self.block(source);
        let site = ExecutionSite::Block(self.current()?);
        // The length observation and the selected edge use the identical
        // descriptor prefix and evaluated selector, with no intervening effect.
        self.collection_length_at(&view, source)?;
        let path = self.storage_path(&steps[..=position], site, source)?;
        let memberships = self.memberships(record, qualification)?;
        let (captured, mut exact) = self.forward_borrow(
            block,
            StructuralArgument {
                place: root,
                path: path.into(),
                access,
            },
            record,
            memberships,
            source,
        )?;
        // The rest of the path now starts at the captured element, so a
        // later index names its collection beneath that element.
        let mut suffix = steps[position + 1..].to_vec();
        for step in &mut suffix {
            if let Step::Index {
                collection_place, ..
            } = step
            {
                *collection_place = exact;
            }
            exact = self.step(exact, *step)?;
        }
        // The captured element can hold another view that the rest of the
        // path indexes, as `partitions[selected].records[position]` does.
        // An inner view needs its own captured descriptor, so capture its
        // element the same way, from the element just captured.
        self.capture_view_element(captured, suffix, exact, access, source)
    }

    /// Capture the referent of a reference held in storage before later
    /// operands execute, as `bundle.raw[0]` captures what `bundle.raw` names.
    /// Rebinding that reference while the right-hand side evaluates does not
    /// redirect the store (expressions.md: "Mutating a selector or reference
    /// binding while evaluating the right-hand side does not redirect the
    /// store"). A reference at the root is the binding itself and stays.
    fn capture_stored_referent(
        &mut self,
        root: PlaceId,
        steps: Vec<Step>,
        exact: ExactPlaceId,
        source: SourceOrigin,
    ) -> Checked<(PlaceId, Vec<Step>, ExactPlaceId)> {
        let Some(position) = steps
            .iter()
            .position(|step| matches!(step, Step::Referent { .. }))
            .filter(|position| *position > 0)
        else {
            return Ok((root, steps, exact));
        };
        let Step::Referent { owner } = steps[position] else {
            return Err(self.internal("a captured referent lost its reference step"));
        };
        let StorageShape::Reference { referent, access } = self.record_type(owner)?.shape else {
            return Err(self.internal("a captured referent has no reference type"));
        };
        let block = self.block(source);
        let site = ExecutionSite::Block(self.current()?);
        let path = self.storage_path(&steps[..=position], site, source)?;
        // The reference is stored in the preceding field, payload or element.
        // Its declared domains apply to the referent we pass across the edge.
        let qualification = match steps[position - 1] {
            Step::Index { owner, .. } => self.array_element(owner)?.1,
            field => self.declared(field)?.value_type.qualification(),
        };
        let memberships = self.memberships(referent, qualification)?;
        let (captured, mut exact) = self.forward_borrow(
            block,
            StructuralArgument {
                place: root,
                path: path.into(),
                access,
            },
            referent,
            memberships,
            source,
        )?;
        let mut suffix = steps[position + 1..].to_vec();
        for step in &mut suffix {
            if let Step::Index {
                collection_place, ..
            } = step
            {
                *collection_place = exact;
            }
            exact = self.step(exact, *step)?;
        }
        self.capture_stored_referent(captured, suffix, exact, source)
    }

    /// The jump reborrows the same storage with the permission of the actual
    /// operand. The destination cannot claim ownership of a borrowed root.
    pub(super) fn forward_borrow(
        &mut self,
        block: BlockId,
        argument: StructuralArgument,
        record: StructuralTypeId,
        (qualifications, projected_qualifications): Memberships,
        source: SourceOrigin,
    ) -> Checked<(PlaceId, ExactPlaceId)> {
        let access = argument.access;
        let (captured, exact) = self.root(
            StructuralPlaceKind::BlockParameter { block, position: 0 },
            record,
        )?;
        let missing = self.internal("a destination block is absent");
        self.blocks
            .get_mut(block)
            .ok_or(missing)?
            .structural_parameters
            .push(terminal_psi::StructuralParameterDeclaration {
                place: captured,
                position: 0,
                structural_type: record,
                multiplicity: StructuralMultiplicity::Unrestricted,
                access,
                qualifications: qualifications.into(),
                projected_qualifications: projected_qualifications.into(),
                additional_input_qualifications: terminal_psi::ThinList::new(),
            });
        self.jump_with_structural(block, Vec::new(), vec![argument], source)?;
        self.enter(block);
        self.borrowed_roots.push((captured, access));
        Ok((captured, exact))
    }

    /// Capture the destination before evaluating its index and replacement.
    /// The view lends backing storage; writing a byte never replaces its descriptor.
    pub(super) fn store_byte_element(
        &mut self,
        base: &Expression,
        index: &Expression,
        contract: &crate::body::CollectionContract,
        value: &Expression,
        source: SourceOrigin,
    ) -> Evaluation<()> {
        let (root, path, exact, actual) = continuing!(self.capture_place(base));
        self.require_path_access(root, &path, source, StructuralAccess::WriteOnlyBorrow)?;
        let ValueType::Record(record, _, _) = actual else {
            return Err(self.internal("a byte store has no descriptor type"));
        };
        match self.record_type(record)?.shape {
            StorageShape::ByteSequence(terminal_psi::ByteSequenceCarrier::BorrowedView {
                access: Some(granted),
            }) => {
                super::reads::require_access(
                    self.id,
                    source,
                    granted,
                    StructuralAccess::WriteOnlyBorrow,
                )?;
                if granted != StructuralAccess::MutableBorrow {
                    return Err(self.internal("a byte store lost mutable descriptor access"));
                }
            }
            StorageShape::ByteSequence(terminal_psi::ByteSequenceCarrier::BorrowedView {
                access: None,
            }) => {
                if !path.is_empty() {
                    return Err(self.internal("a byte store lost mutable descriptor access"));
                }
                let granted = self
                    .root_loan_access(root)
                    .ok_or_else(|| self.internal("a byte store lost mutable descriptor access"))?;
                super::reads::require_access(
                    self.id,
                    source,
                    granted,
                    StructuralAccess::WriteOnlyBorrow,
                )?;
            }
            _ => {
                return Err(self.internal("a byte store lost mutable descriptor access"));
            }
        }
        self.name_contents(exact, actual)?;
        let selector = continuing!(self.scalar(index));
        let replacement = continuing!(self.scalar(value));
        let count = ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                .expect("u64 is valid"),
        );
        let measurement = self.operation_identity(source);
        let measured_path =
            self.storage_path(&path, ExecutionSite::Operation(measurement), source)?;
        let Value::Scalar(length) = self.emit(
            measurement,
            Some(count),
            OperationKind::ByteSequenceLength {
                source: StructuralArgument {
                    place: root,
                    path: (measured_path).into(),
                    access: StructuralAccess::SharedBorrow,
                },
            },
        )?
        else {
            return Err(self.internal("a byte extent produced no scalar"));
        };
        let operation = self.operation_identity(source);
        let before = self.here()?;
        let write_path = self.storage_path(&path, ExecutionSite::Operation(operation), source)?;
        let obligation = self
            .collection_requirement(
                contract.clone(),
                ExecutionSite::Operation(operation),
                before,
                exact,
                Some(length),
                vec![selector],
                None,
                source,
            )?
            .ok_or_else(|| self.internal("byte store contract owes no bound requirement"))?;
        self.emit(
            operation,
            None,
            OperationKind::ByteSequenceWrite {
                destination: StructuralArgument {
                    place: root,
                    path: (write_path).into(),
                    access: StructuralAccess::MutableBorrow,
                },
                index: selector,
                value: replacement,
                length,
                obligation,
            },
        )?;
        // The payload changed; the descriptor and its extent did not. There
        // is no structural descriptor-store row to publish for this operation.
        Ok(Reached::Value(()))
    }

    /// Lowers `store_u32_le(bytes, offset, value)` / `store_u64_le(bytes, offset, value)`
    /// to a preceding `ByteSequenceLength` measurement and a wide `ByteSequenceWrite`
    /// guarded by `OperationSafety` (`embed(offset) + width <= embed(length)`).
    pub(in crate::lower) fn write_byte_word(
        &mut self,
        base: &Expression,
        index: &Expression,
        value: &Expression,
        _bits: u16,
        source: SourceOrigin,
    ) -> Evaluation<Value> {
        let (at, temporary) = continuing!(self.byte_view_argument(
            base,
            language_core::ReferenceAccess::Mutable,
            true
        ));
        let selector = continuing!(self.scalar(index));
        let replacement = continuing!(self.scalar(value));
        let length = self.measured_byte_word_length(&at, source)?;
        let operation = self.operation_identity(source);
        let before = self.here()?;
        let write_path =
            self.storage_path(&at.path, ExecutionSite::Operation(operation), source)?;
        let obligation = self.obligation(
            ObligationKind::OperationSafety {
                site: ExecutionSite::Operation(operation),
            },
            before,
            source,
        );
        self.emit(
            operation,
            None,
            OperationKind::ByteSequenceWrite {
                destination: StructuralArgument {
                    place: at.root,
                    path: (write_path).into(),
                    access: StructuralAccess::MutableBorrow,
                },
                index: selector,
                value: replacement,
                length,
                obligation,
            },
        )?;
        if let Some(home) = temporary {
            self.retire_homes(&[home], source)?;
        }
        Ok(Reached::Value(Value::Unit))
    }

    /// A constant zero of a scalar type.
    pub(in crate::lower) fn zero(
        &mut self,
        scalar_type: ScalarType,
        source: SourceOrigin,
    ) -> Checked<ValueId> {
        let kind = match scalar_type {
            ScalarType::BooleanBits(_) => OperationKind::BooleanConstant { value: false },
            ScalarType::Integer(integer) => OperationKind::IntegerConstant {
                value: IntegerValue::for_sign(integer.sign(), 0)
                    .map_err(|_| self.internal("zero is not an integer value"))?,
            },
            ScalarType::IeeeFloat(format) => OperationKind::IeeeFloatConstant {
                // Both IEEE formats represent positive zero with all bits clear.
                // Keep the leaf's permanent format, just as literal lowering does.
                value: match format {
                    semantic_vocabulary::IeeeFloatFormat::Binary32 => {
                        semantic_vocabulary::IeeeFloatValue::Binary32(0)
                    }
                    semantic_vocabulary::IeeeFloatFormat::Binary64 => {
                        semantic_vocabulary::IeeeFloatValue::Binary64(0)
                    }
                },
            },
            ScalarType::UnsizedBoolean => {
                return Err(crate::reject(
                    self.id,
                    source,
                    "unsized `bool` has no zero storage representation",
                ));
            }
            ScalarType::Callable(_) => {
                return Err(crate::reject(
                    self.id,
                    source,
                    "a callable has no zero representation",
                ));
            }
        };
        let operation = self.operation_identity(source);
        match self.emit(operation, Some(scalar_type), kind)? {
            Value::Scalar(value) => Ok(value),
            Value::Record(_) | Value::Unit => Err(self.internal("a constant produced no value")),
        }
    }

    /// Preserve zero-construction eligibility without emitting a value and
    /// write for every array element. The existing whole-root operation owns
    /// runtime zeroing; declared predicates still owe their ordinary questions.
    pub(super) fn admit_zeroed(&self, record: StructuralTypeId) -> Checked<()> {
        self.record_type(record)?;
        match self
            .records
            .zero_eligibility
            .get(record)
            .expect("declared carrier has an eligibility decision")
        {
            Ok(()) => Ok(()),
            Err(ZeroEligibilityError::Invalid(detail)) => Err(self.internal(detail)),
            Err(ZeroEligibilityError::Callable) => Err(crate::reject(
                self.id,
                SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                "a callable has no zero representation",
            )),
        }
    }

    /// Retains a normal continuation after record argument staging. Copy
    /// temporaries still need explicit retirement; the ownership plan replaces
    /// affine actions, omitting a second retirement when whole transport has
    /// already consumed the source home. ownership.md:
    /// "A dying temporary's normal continuation owns its remaining cleanup.
    /// ... a continuing body uses an explicit continuation edge." and "The
    /// checked dying-owner partition publishes `RetireHome` after its
    /// complete ordered region actions, including an empty complement".
    pub(in crate::lower) fn retire_homes(
        &mut self,
        homes: &[PlaceId],
        source: SourceOrigin,
    ) -> Checked<()> {
        let continuation = self.block(SourceOrigin::Unpositioned(Unpositioned::ArgumentRetirement));
        let edge = self.edge(Destination::Block(continuation), source)?;
        self.terminate(Terminator::Jump {
            edge,
            target: continuation,
            arguments: terminal_psi::ThinList::new(),
            erased_arguments: terminal_psi::ThinList::new(),
            erased_proof_arguments: terminal_psi::ThinList::new(),
            structural_arguments: terminal_psi::ThinList::new(),
            cleanup_actions: homes
                .iter()
                .copied()
                .map(TerminalAffineCleanupAction::RetireHome)
                .collect(),
        })?;
        self.enter(continuation);
        Ok(())
    }

    /// Whether a `WriteOnlyPrimitiveStore` at `(root, storage)` requires a
    /// receiving range obligation, matching `terminal_semantics::primitive_store_restriction`
    /// (covering scalar refinements and enclosing fixed byte-array predicates).
    fn primitive_store_has_restriction(
        &self,
        root: PlaceId,
        steps: &[Step],
        storage: &[StructuralPathSegment],
        expected: ValueType,
    ) -> Checked<bool> {
        if !self.structural_types.is_empty()
            && let Some((
                destination_type,
                qualifications,
                projected_qualifications,
                additional_input,
            )) = self.root_store_memberships(root)
            && let Some(restriction) = (match self.structural_type_index {
                Some(type_index) => terminal_semantics::primitive_store_restriction(
                    type_index,
                    self.qualifications.structural.iter(),
                    destination_type,
                    qualifications,
                    projected_qualifications,
                    additional_input,
                    storage,
                ),
                None => terminal_semantics::primitive_store_restriction(
                    self.structural_types.iter(),
                    self.qualifications.structural.iter(),
                    destination_type,
                    qualifications,
                    projected_qualifications,
                    additional_input,
                    storage,
                ),
            })
        {
            return Ok(restriction.is_some());
        }
        let ValueType::Scalar(_, qualification) = expected else {
            return Ok(false);
        };
        if qualification.domains.is_empty() {
            return Ok(false);
        }
        let mut carrier = self
            .roots
            .get(root)
            .ok_or_else(|| self.internal("a primitive store has no declared root"))?
            .1;
        for step in steps {
            let Step::Referent { owner } = *step else {
                return Ok(false);
            };
            let StorageShape::Reference { referent, .. } = self.record_type(owner)?.shape else {
                return Ok(false);
            };
            carrier = referent;
        }
        if !matches!(
            self.records.primitive_value_type(carrier),
            Some(known) if known.qualification().is_none()
        ) {
            return Ok(false);
        }
        for domain in qualification.domains.members() {
            let Some(id) = self.qualifications.structural_domain_id(domain, carrier) else {
                continue;
            };
            let Some(declaration) = self
                .qualifications
                .structural
                .iter()
                .find(|row| row.id == id)
            else {
                continue;
            };
            let Some(closure) =
                declaration.required_domain_closure(&self.qualifications.structural)
            else {
                continue;
            };
            if closure.iter().any(|row| {
                row.predicate.as_ref().is_some_and(|predicate| {
                    predicate.proposition != semantic_vocabulary::Proposition::Truth
                })
            }) {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn root_store_memberships(
        &self,
        root: PlaceId,
    ) -> Option<(
        StructuralTypeId,
        &[semantic_vocabulary::StructuralDomainId],
        &[terminal_psi::StructuralPathQualification],
        &[terminal_psi::StructuralPathQualification],
    )> {
        let (kind, _) = *self.roots.get(root)?;
        match kind {
            StructuralPlaceKind::Parameter { position } => {
                let parameter = self
                    .machine_structural_parameters
                    .get(usize::try_from(position).ok()?)?;
                Some((
                    parameter.structural_type,
                    parameter.qualifications.as_slice(),
                    parameter.projected_qualifications.as_slice(),
                    parameter.additional_input_qualifications.as_slice(),
                ))
            }
            StructuralPlaceKind::BlockParameter { block, position } => {
                let parameter = self
                    .blocks
                    .get(block)?
                    .structural_parameters
                    .get(usize::try_from(position).ok()?)?;
                Some((
                    parameter.structural_type,
                    parameter.qualifications.as_slice(),
                    parameter.projected_qualifications.as_slice(),
                    parameter.additional_input_qualifications.as_slice(),
                ))
            }
            StructuralPlaceKind::OperationResult { producer, .. } => {
                let (block, index) = (*self.operation_locations.get(producer)?)?;
                let result = self
                    .blocks
                    .get(block)?
                    .operations
                    .get(index)?
                    .result
                    .structural()?;
                Some((
                    result.structural_type,
                    result.qualifications.as_slice(),
                    result.projected_qualifications.as_slice(),
                    result.additional_input_qualifications.as_slice(),
                ))
            }
            StructuralPlaceKind::Result
            | StructuralPlaceKind::ByteSequenceLiteral { .. }
            | StructuralPlaceKind::ProviderAttachment { .. }
            | StructuralPlaceKind::TrivialAffineLocal { .. } => None,
        }
    }
}
