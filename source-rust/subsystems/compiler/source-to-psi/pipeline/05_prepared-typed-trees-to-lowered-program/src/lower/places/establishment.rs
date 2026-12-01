use super::*;

impl<'a> Lowering<'a> {
    /// A home for an SSA scalar holding `value`: one `EstablishPrimitiveLocal`
    /// and the row that says the home holds that value.
    pub(in crate::lower) fn establish_home(
        &mut self,
        value: ValueId,
        home: StructuralTypeId,
        qualification: crate::body::Qualification,
        source: SourceOrigin,
    ) -> Checked<PlaceId> {
        let operation = self.operation_identity(source);
        let carried = if self
            .records
            .primitive_value_type(home)
            .is_some_and(|known| !known.qualification().is_none())
        {
            crate::body::Qualification::NONE
        } else {
            crate::body::Qualification {
                domains: qualification.domains,
                policy: None,
            }
        };
        let (root, exact) = self.produce(
            operation,
            ValueType::Record(home, carried, crate::body::Regions::NONE),
            OperationKind::EstablishPrimitiveLocal {
                value,
                range_obligation: None,
            },
        )?;
        self.write(
            exact,
            ProgramPoint::AfterOperation(operation),
            Content::Value(value),
        )?;
        Ok(root)
    }

    /// `R { a: x, b: y }`: the operands in authored order, then one
    /// `EstablishRecord` whose roster is in declaration order
    /// (structural_access.md: "a complete roster of declaration-identified
    /// field operands"), then one write per field of the fresh root.
    pub(super) fn establish(
        &mut self,
        record: StructuralTypeId,
        fields: &[(usize, Expression)],
        erased: &[(semantic_vocabulary::StructuralFieldId, Expression)],
        package_witnesses: &[StructuralTypeId],
        source: SourceOrigin,
    ) -> Evaluation<(PlaceId, ExactPlaceId)> {
        let declared = self.record_type(record)?.fields();
        let mut operands: Vec<Option<Operand>> = vec![None; declared.len()];
        for (position, operand) in fields {
            let field = declared
                .get(*position)
                .ok_or_else(|| self.internal("a literal names a field past its record"))?;
            let evaluated = match field.value_type {
                ValueType::Rigid(_) => return Err(self.internal("a field of a rigid type")),
                ValueType::Scalar(..) => Operand::Scalar(continuing!(self.scalar(operand))),
                ValueType::Record(_, _, _) => Operand::Record(continuing!(self.record(operand))),
            };
            if operands[*position].replace(evaluated).is_some() {
                return Err(self.internal("a literal names a field twice"));
            }
        }
        let mut roster = Vec::with_capacity(declared.len());
        let mut initializers = Vec::with_capacity(declared.len());
        for (field, operand) in declared.iter().zip(operands) {
            let operand = operand.ok_or_else(|| self.internal("a literal misses a field"))?;
            roster.push((field, operand));
            initializers.push(RecordFieldInitializer {
                field: field.id,
                value: match operand {
                    // A plain scalar field has no declared range, so it
                    // carries no obligation (structural_access.md:
                    // "unbounded fields must not carry one").
                    Operand::Scalar(value) => RecordFieldValue::Scalar {
                        value,
                        range_obligation: None,
                    },
                    Operand::Record(root) => RecordFieldValue::Structural(
                        StructuralArgument::whole(root, StructuralAccess::Owned),
                    ),
                },
            });
        }
        if self.record_type(record)?.authored_layout {
            if !package_witnesses.is_empty() {
                return Err(
                    self.internal("package construction requires an ordinary record layout")
                );
            }
            return self.establish_laid_out(record, roster, source);
        }
        let operation = self.operation_identity(source);
        if !package_witnesses.is_empty() {
            self.packages.sites.push(terminal_psi::TerminalPackageSite {
                machine: self.id,
                operation,
                event: terminal_psi::TerminalPackageEvent::Construct {
                    witnesses: package_witnesses.to_vec(),
                },
            });
        }
        let mut captured_erased = Vec::with_capacity(erased.len());
        for (field, expression) in erased {
            let witness = self.witness(expression)?;
            let term = witness.term(&self.erased_applications);
            captured_erased.push((*field, term.clone()));
            self.tables
                .erased_field_terms
                .push(terminal_check_tables::ErasedFieldTerm {
                    operation,
                    field: *field,
                    term,
                });
        }

        let (root, exact) = self.produce(
            operation,
            ValueType::record(record),
            OperationKind::EstablishRecord {
                fields: initializers,
            },
        )?;
        for (field, term) in captured_erased {
            self.place_value_indices.insert((root, field), term);
        }
        let at = ProgramPoint::AfterOperation(operation);
        for (field, operand) in roster {
            let leaf = self.project(exact, Segment::Field(field.id))?;
            match operand {
                Operand::Scalar(value) => self.write(leaf, at, Content::Value(value))?,
                // The operand root is named by the establishment's own
                // roster; the row says only that the field has new contents.
                Operand::Record(_) => self.write(leaf, at, Content::Overwritten)?,
            }
        }
        Ok(Reached::Value((root, exact)))
    }

    /// A literal of `LayoutStorage<T, Policy>` storage. A byte view of
    /// that storage observes every byte of the selected plan, padding
    /// included, and padding has no zero promise of its own (layouts/plans.md,
    /// "Padding has no universal zero/sign-extension promise"). The literal
    /// is therefore the zero value followed by one store per field, the same
    /// operations as `let x: T;` and its field assignments: each byte then
    /// has contents, and each store owes the record's clauses as an
    /// assignment does.
    pub(super) fn establish_laid_out(
        &mut self,
        record: StructuralTypeId,
        roster: Vec<(&RecordField, Operand)>,
        source: SourceOrigin,
    ) -> Evaluation<(PlaceId, ExactPlaceId)> {
        let (root, exact) = self.establish_zeroed(ValueType::record(record), source)?;
        let fields = roster
            .into_iter()
            .map(|(field, operand)| (field.id, operand))
            .collect::<Vec<_>>();
        for (position, (field, operand)) in fields.into_iter().enumerate() {
            let operation = self.operation_identity(source);

            let leaf = self.project(exact, Segment::Field(field))?;
            let at = ProgramPoint::AfterOperation(operation);
            match operand {
                Operand::Scalar(value) => {
                    let path =
                        self.storage_path(&[], ExecutionSite::Operation(operation), source)?;
                    self.emit(
                        operation,
                        None,
                        OperationKind::StructuralScalarFieldStore {
                            destination: root,
                            path,
                            field,
                            value,
                            range_obligation: None,
                        },
                    )?;
                    self.write(leaf, at, Content::Value(value))?;
                }
                Operand::Record(child) => {
                    let path = self.storage_path(
                        &[Step::Field {
                            owner: record,
                            field: position,
                        }],
                        ExecutionSite::Operation(operation),
                        source,
                    )?;
                    self.emit(
                        operation,
                        None,
                        OperationKind::StoreStructuralField {
                            disposition: StructuralStoreDisposition::ReplaceDiscardable,
                            destination: root,
                            path,
                            field: None,
                            value: StructuralArgument::whole(child, StructuralAccess::Owned),
                        },
                    )?;
                    self.write(leaf, at, Content::Overwritten)?;
                }
            }
        }
        Ok(Reached::Value((root, exact)))
    }

    pub(super) fn establish_array(
        &mut self,
        array: StructuralTypeId,
        elements: &[Expression],
        source: SourceOrigin,
    ) -> Evaluation<(PlaceId, ExactPlaceId)> {
        let (element_type, qualification, length) = self.array_element(array)?;
        if let CollectionExtent::Fixed(length) = length
            && u64::try_from(elements.len()).ok() != Some(length)
        {
            return Err(self.internal("an array literal has another extent than its type"));
        }
        let value_type = self.storage_value_type(element_type, qualification)?;
        let mut operands = Vec::with_capacity(elements.len());
        for element in elements {
            if element.result.map(ValueType::erased) != Some(value_type.erased()) {
                return Err(self.internal("an array literal element has another type"));
            }
            operands.push(match value_type {
                ValueType::Scalar(..) => {
                    let value = continuing!(self.scalar(element));
                    if length == CollectionExtent::StoredLength {
                        let identity = self.record_type(element_type)?.identity.as_str();
                        let home = self
                            .records
                            .primitive(value_type, Some(identity), self.id)?;
                        Operand::Record(self.establish_home(
                            value,
                            home,
                            value_type.qualification(),
                            source,
                        )?)
                    } else {
                        Operand::Scalar(value)
                    }
                }
                ValueType::Record(_, _, _) => Operand::Record(continuing!(self.record(element))),
                ValueType::Rigid(_) => return Err(self.internal("a rigid array element")),
            });
        }
        let kind =
            match value_type {
                _ if length == CollectionExtent::StoredLength => {
                    OperationKind::EstablishStructuralArray {
                        elements: operands
                            .iter()
                            .map(|operand| match operand {
                                Operand::Record(root) => {
                                    Ok(StructuralArgument::whole(*root, StructuralAccess::Owned))
                                }
                                _ => Err(self
                                    .internal("a sequence element lost its exact structural home")),
                            })
                            .collect::<Checked<_>>()?,
                    }
                }
                ValueType::Scalar(..) => OperationKind::EstablishScalarArray {
                    elements: operands
                        .iter()
                        .map(|operand| match operand {
                            Operand::Scalar(value) => Ok(*value),
                            _ => Err(self.internal("a non-scalar array element")),
                        })
                        .collect::<Checked<_>>()?,
                },
                ValueType::Record(_, _, _) => OperationKind::EstablishStructuralArray {
                    elements: operands
                        .iter()
                        .map(|operand| match operand {
                            Operand::Record(root) => {
                                Ok(StructuralArgument::whole(*root, StructuralAccess::Owned))
                            }
                            _ => Err(self.internal("a non-structural array element")),
                        })
                        .collect::<Checked<_>>()?,
                },
                ValueType::Rigid(_) => return Err(self.internal("a rigid array element")),
            };
        let operation = self.operation_identity(source);
        let (root, exact) = self.produce(operation, ValueType::record(array), kind)?;
        self.write(
            exact,
            ProgramPoint::AfterOperation(operation),
            Content::Overwritten,
        )?;
        // A stored-length collection establishes its descriptor, and an array
        // with a symbolic or target-dependent extent has no fixed-index child
        // places before closure. The element operands remain on the
        // constructor operation.
        if matches!(
            length,
            CollectionExtent::StoredLength
                | CollectionExtent::Parameter { .. }
                | CollectionExtent::Application(_)
        ) {
            return Ok(Reached::Value((root, exact)));
        }
        for (index, operand) in operands.into_iter().enumerate() {
            let index = u64::try_from(index)
                .map_err(|_| self.internal("an array element index exceeds u64"))?;
            let leaf = self.project(exact, Segment::FixedIndex(index))?;
            self.write(
                leaf,
                ProgramPoint::AfterOperation(operation),
                match operand {
                    Operand::Scalar(value) => Content::Value(value),
                    Operand::Record(_) => Content::Overwritten,
                },
            )?;
        }
        Ok(Reached::Value((root, exact)))
    }

    /// `S::C { p: x }`: the payload operands in authored order, then one
    /// establishment of the sum as that case (expressions.md: "Record or
    /// case literal | Authored field-expression order."). The operation is
    /// the one the current pipeline emits: `EstablishScalarCase` with no
    /// field for a case without payload, `EstablishStructuralCase` with the
    /// payload roster in declaration order otherwise. A plain payload field
    /// has no declared range, so it carries no obligation.
    ///
    /// The root gets one row for its new contents, then one per payload
    /// field. Which case it now holds is the operation's `result_case`.
    pub(super) fn establish_case(
        &mut self,
        record: StructuralTypeId,
        case: usize,
        fields: &[(usize, Expression)],
        erased: &[(semantic_vocabulary::StructuralFieldId, Expression)],
        source: SourceOrigin,
    ) -> Evaluation<(PlaceId, ExactPlaceId)> {
        let selected = self.case_of(record, case)?;
        let declared = &selected.fields;
        let mut operands: Vec<Option<Operand>> = vec![None; declared.len()];
        for (position, operand) in fields {
            let field = declared
                .get(*position)
                .ok_or_else(|| self.internal("a literal names a field past its case"))?;
            let evaluated = match field.value_type {
                ValueType::Rigid(_) => return Err(self.internal("a field of a rigid type")),
                ValueType::Scalar(..) => Operand::Scalar(continuing!(self.scalar(operand))),
                ValueType::Record(_, _, _) => Operand::Record(continuing!(self.record(operand))),
            };
            if operands[*position].replace(evaluated).is_some() {
                return Err(self.internal("a literal names a field twice"));
            }
        }
        let established =
            self.establish_evaluated_case(record, selected, operands, erased, source)?;
        Ok(Reached::Value(established))
    }

    /// Build a closed case from already evaluated scalars. A machine primitive
    /// can therefore return ordinary data without evaluating its inputs twice.
    pub(in crate::lower) fn scalar_case(
        &mut self,
        record: StructuralTypeId,
        case: usize,
        fields: &[ValueId],
        source: SourceOrigin,
    ) -> Checked<Value> {
        let selected = self.case_of(record, case)?;
        if fields.len() != selected.fields.len() {
            return Err(self.internal("wrong field count for a computed case"));
        }
        let operands = fields.iter().map(|id| Some(Operand::Scalar(*id))).collect();
        let (place, _) = self.establish_evaluated_case(record, selected, operands, &[], source)?;
        Ok(Value::Record(place))
    }

    pub(super) fn establish_evaluated_case(
        &mut self,
        record: StructuralTypeId,
        selected: &'a crate::body::CaseType,
        operands: Vec<Option<Operand>>,
        erased: &[(semantic_vocabulary::StructuralFieldId, Expression)],
        source: SourceOrigin,
    ) -> Checked<(PlaceId, ExactPlaceId)> {
        let declared = &selected.fields;
        let mut roster = Vec::with_capacity(declared.len());
        let mut initializers = Vec::with_capacity(declared.len());
        for (field, operand) in declared.iter().zip(operands) {
            let operand = operand.ok_or_else(|| self.internal("a literal misses a field"))?;
            roster.push((field, operand));
            initializers.push(RecordFieldInitializer {
                field: field.id,
                value: match operand {
                    Operand::Scalar(value) => RecordFieldValue::Scalar {
                        value,
                        range_obligation: None,
                    },
                    Operand::Record(root) => RecordFieldValue::Structural(
                        StructuralArgument::whole(root, StructuralAccess::Owned),
                    ),
                },
            });
        }
        let kind = if initializers.is_empty() {
            OperationKind::EstablishScalarCase {
                result_case: selected.id,
                fields: Vec::new(),
            }
        } else {
            OperationKind::EstablishStructuralCase {
                result_case: selected.id,
                fields: initializers,
            }
        };
        let operation = self.operation_identity(source);
        for (field, expression) in erased {
            let witness = self.witness(expression)?;
            let term = witness.term(&self.erased_applications);
            self.tables
                .erased_field_terms
                .push(terminal_check_tables::ErasedFieldTerm {
                    operation,
                    field: *field,
                    term,
                });
        }
        let (root, exact) = self.produce(operation, ValueType::record(record), kind)?;
        let at = ProgramPoint::AfterOperation(operation);
        self.write(exact, at, Content::Overwritten)?;
        if !roster.is_empty() {
            let payload = self.project(exact, Segment::Case(selected.id))?;
            for (field, operand) in roster {
                let leaf = self.project(payload, Segment::Field(field.id))?;
                match operand {
                    Operand::Scalar(value) => self.write(leaf, at, Content::Value(value))?,
                    Operand::Record(_) => self.write(leaf, at, Content::Overwritten)?,
                }
            }
        }
        Ok((root, exact))
    }

    /// `subject in S::C`: one `StructuralCaseMembership` on the sum the
    /// subject names, in place. structural_access.md: "An empty path
    /// observes the whole root. Relevant record fields ... select the
    /// original backing without copying or borrowing a child."
    pub(in crate::lower) fn case_membership(
        &mut self,
        subject: &Expression,
        case: usize,
        source: SourceOrigin,
    ) -> Evaluation<Value> {
        let at = continuing!(self.located(subject));
        let case = self.case_of(at.record, case)?.id;
        let value = self.case_membership_at(&at, case, source)?;
        if at.fresh {
            self.retire_homes(&[at.root], source)?;
        }
        Ok(Reached::Value(value))
    }

    pub(super) fn case_membership_at(
        &mut self,
        at: &Located,
        case: StructuralCaseId,
        source: SourceOrigin,
    ) -> Checked<Value> {
        self.name_contents(at.place, ValueType::record(at.record))?;
        self.measure_indexed_views(at.root, &at.path, source)?;
        let operation = self.operation_identity(source);
        let path = self.storage_path(&at.path, ExecutionSite::Operation(operation), source)?;
        self.emit(
            operation,
            Some(ScalarType::Boolean),
            OperationKind::StructuralCaseMembership {
                source: at.root,
                path,
                case,
            },
        )
    }

    /// Ends the open block in the `StructuralCase` that observes the sum
    /// `subject` names, and returns the block of each arm in `arms` order
    /// and of the wildcard arm. control_flow.md: "The complete declared case
    /// roster determines its successors independently of case count".
    ///
    /// The roster is built from the declaration's case table, one edge per
    /// declared case in declaration order: to the arm that names the case,
    /// else to the wildcard arm. A case with neither is a compile error of
    /// the program (patterns.md: "Every dispatch must cover the admitted
    /// subject. Missing runtime coverage is a compile error, not an
    /// implicit trap or fallthrough."), reported as `Unestablished` at the
    /// block.
    ///
    /// `wildcard` is the source of the `_` arm, when there is one. A `_` arm
    /// after arms that name every declared case is an authored branch no
    /// arrival takes. state_contracts.md, "Unreachable branches": "This is
    /// an advisory diagnostic, not an inherent language error", and patterns
    /// use "first-match order", so no tag edge enters that arm and no block
    /// is returned for it. `case_decisions` accounts for failed field tests
    /// before recording an unused authored wildcard; private selections do
    /// not produce source advisories. A wildcard reached by an unnamed tag
    /// receives a block like every other arm.
    ///
    /// Each scalar payload field of an arm's case is one parameter of the
    /// arm's block, in declaration order.
    pub(in crate::lower) fn select(
        &mut self,
        subject: &Expression,
        arms: &[usize],
        wildcard: Option<SourceOrigin>,
        source: SourceOrigin,
        capture: Option<arena::Handle<crate::source_state::expression::CompletedValueCapture>>,
    ) -> Evaluation<CaseSelection> {
        let at = continuing!(self.located(subject));
        self.select_at(at, arms, wildcard, source, capture)
    }

    pub(in crate::lower) fn capture_match_place(
        &mut self,
        operand: &crate::body::MatchOperand,
    ) -> Evaluation<Option<PlaceId>> {
        let at = continuing!(self.located(&operand.value));
        let temporary = at.fresh.then_some(at.root);
        let place = at.place;
        self.selected.push(Chosen {
            capture: Some((operand.capture, at)),
            place,
            case: None,
            parameters: Vec::new(),
        });
        Ok(Reached::Value(temporary))
    }

    pub(super) fn select_at(
        &mut self,
        at: Located,
        arms: &[usize],
        wildcard: Option<SourceOrigin>,
        source: SourceOrigin,
        capture: Option<arena::Handle<crate::source_state::expression::CompletedValueCapture>>,
    ) -> Evaluation<CaseSelection> {
        let data = self.record_type(at.record)?;
        if data.cases().is_empty() {
            // A record has one shape, so its dispatch decides nothing and
            // has no case terminator. The one arm that takes every value
            // runs in its own block, with the subject saved for the reads
            // its pattern's bindings became.
            if !arms.is_empty() || wildcard.is_none() {
                return Err(self.internal("a dispatch on storage that is no sum"));
            }
            let block = self.block(source);
            self.jump(block, Vec::new(), source)?;
            return Ok(Reached::Value((
                Vec::new(),
                Some((
                    block,
                    Chosen {
                        capture: capture.map(|id| (id, at.clone())),
                        place: at.place,
                        case: None,
                        parameters: Vec::new(),
                    },
                )),
            )));
        }
        self.measure_indexed_views(at.root, &at.path, source)?;
        let path = self.storage_path(&at.path, ExecutionSite::Block(self.current()?), source)?;
        self.name_contents(at.place, ValueType::record(at.record))?;
        let mut blocks = Vec::with_capacity(arms.len());
        let mut payloads = Vec::with_capacity(arms.len());
        for case in arms {
            let selected = self.case_of(at.record, *case)?;
            let block = self.block(source);
            let mut parameters = Vec::with_capacity(selected.fields.len());
            let mut payload_fields = Vec::new();
            for field in &selected.fields {
                parameters.push(match field.value_type {
                    ValueType::Rigid(_) => return Err(self.internal("a field of a rigid type")),
                    ValueType::Scalar(scalar_type, _) => {
                        let value = self.value(
                            scalar_type,
                            ValueOrigin::BlockParameter {
                                block,
                                position: self.position(payload_fields.len())?,
                            },
                        );
                        self.parameter(block, value, scalar_type)?;
                        self.qualify(value, field.value_type.qualification())?;
                        payload_fields.push(field.id);
                        Some(value)
                    }
                    ValueType::Record(_, _, _) => None,
                });
            }
            blocks.push((
                block,
                Chosen {
                    capture: capture.map(|id| (id, at.clone())),
                    place: at.place,
                    case: Some(*case),
                    parameters,
                },
            ));
            payloads.push(payload_fields);
        }
        let mut rest: Option<(BlockId, Chosen)> = None;
        let mut excluded = Vec::new();
        // Case positions index the declared roster. Prepare the first arm
        // once rather than search all arms for each declared case.
        let mut arm_positions = vec![None; data.cases().len()];
        for (arm, case) in arms.iter().enumerate() {
            let Some(position) = arm_positions.get_mut(*case) else {
                return Err(self.internal("a dispatch arm is outside its sum's case roster"));
            };
            position.get_or_insert(arm);
        }
        let mut edges = Vec::with_capacity(data.cases().len());
        for (position, case) in data.cases().iter().enumerate() {
            let (target, payload_fields) = match arm_positions[position] {
                Some(arm) => (blocks[arm].0, payloads[arm].clone()),
                None if wildcard.is_some() => {
                    let block = match &rest {
                        Some((block, _)) => *block,
                        None => {
                            let block = self.block(source);
                            rest = Some((
                                block,
                                Chosen {
                                    capture: capture.map(|id| (id, at.clone())),
                                    place: at.place,
                                    case: None,
                                    parameters: Vec::new(),
                                },
                            ));
                            block
                        }
                    };
                    (block, Vec::new())
                }
                None if self.records.inhabitation.case_status(at.record, position)
                    == terminal_semantics::inhabitation::Status::ProvedEmpty =>
                {
                    // The complete case roster remains executable control.
                    // Its impossible alternative observes the real payload
                    // namespace; it neither fabricates a value nor acquires
                    // ownership of a payload reached through a loan.
                    let block = self.block(source);
                    let mut payload = path.clone();
                    payload.push(StructuralPathSegment::Case(case.id));
                    excluded.push((block, payload));
                    (block, Vec::new())
                }
                None => {
                    return Err(Refusal {
                        reason: RefusalReason::Unestablished,
                        site: terminal_check_tables::RefusalSite::Machine(
                            self.id,
                            self.current.map_or(Construct::Machine, Construct::Block),
                        ),
                        source_span: None,
                        detail: String::from("a dispatch selects no arm for a declared case"),
                        obligation: None,
                    });
                }
            };
            let edge = self.edge(Destination::Block(target), source)?;
            edges.push(StructuralCaseSuccessorEdge {
                edge,
                target,
                case: case.id,
                payload_fields,
                structural_arguments: Vec::new(),
                cleanup_actions: Vec::new(),
            });
        }
        self.terminate(Terminator::StructuralCase {
            source: at.root,
            path,
            cases: edges,
        })?;
        for (block, path) in excluded {
            self.enter(block);
            let edge = self.edge(Destination::NoNormal, source)?;
            self.terminate(Terminator::EliminateEmpty {
                edge,
                source: at.root,
                path,
            })?;
        }
        Ok(Reached::Value((blocks, rest)))
    }
}
