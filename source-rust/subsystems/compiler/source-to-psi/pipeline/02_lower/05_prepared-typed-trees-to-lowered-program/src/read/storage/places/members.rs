use super::*;

pub(super) fn foreign(id: MachineId, what: impl Into<String>) -> terminal_check_tables::Refusal {
    terminal_check_tables::Refusal {
        reason: terminal_check_tables::RefusalReason::ForeignIdentity,
        site: terminal_check_tables::RefusalSite::Machine(id, Construct::Machine),
        source_span: None,
        detail: what.into(),
        obligation: None,
    }
}

pub(super) fn reject_unpositioned(
    id: MachineId,
    what: impl Into<String>,
) -> terminal_check_tables::Refusal {
    crate::reject(
        id,
        SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
        what,
    )
}

impl Program<'_> {
    /// A selected consumer is an ordinary discovered callee. Drain new types
    /// once, after signatures have their identities, including types that a
    /// selected consumer's own signature discovers.
    pub(crate) fn finish_cleanup_selections(&mut self) -> Checked<()> {
        while let Some((record, executable)) = self.pending_cleanup.pop() {
            let diagnostic = self.next_identity()?;
            let definition = self.required_machine(diagnostic, executable, "selected cleanup")?;
            if !self.is_generic_check_form() && crate::is_generic_template(self.typed, definition) {
                return Err(reject_unpositioned(
                    diagnostic,
                    "selected cleanup needs a closed ordinary application",
                ));
            }
            let machine = self.machine(executable)?;
            // Signatures are complete here, including consumers discovered
            // while reading other carriers. Reject a bad authored signature
            // before it becomes a trusted nominal cleanup in Terminal Psi.
            if !self.row_is_read(machine) {
                return Err(foreign(machine, "selected cleanup signature is incomplete"));
            }
            let signature = self.machine_signature(machine)?;
            if !matches!(signature.parameters.as_slice(),
                [ValueType::Record(owner, ..)] if *owner == record)
                || !signature.borrowed.is_empty()
                || !signature.erased.is_empty()
                || signature.result.is_some()
            {
                return Err(crate::reject(
                    machine,
                    crate::SourceOrigin::of(
                        self.typed
                            .symbols
                            .symbol_provenance_source_span(executable)
                            .unwrap_or_default(),
                    ),
                    "a cleanup machine must take exactly one owned value of the selected type and return Unit",
                ));
            }
            let declaration = self
                .records
                .get_mut(record)
                .ok_or_else(|| foreign(diagnostic, "cleanup carrier identity"))?;
            declaration.cleanup = Some(crate::body::RecordCleanup {
                declaration_identity: declaration.identity.clone(),
                machine,
            });
        }
        Ok(())
    }

    /// The fields and cases of a data declaration, each with its symbols,
    /// in declaration order. Fields and cases are read first and identities
    /// minted after, so a nested data type resolves, and takes its
    /// identities, before its owner and each type's fields are consecutive.
    pub(super) fn declared_members(
        &mut self,
        id: MachineId,
        members: arena::RootRows<'_, DataMember>,
    ) -> Checked<Members> {
        let typed = self.typed;
        let mut fields = Vec::new();
        let mut field_symbols = Vec::new();
        let mut cases = Vec::new();
        let mut case_symbols = Vec::new();
        let mut erased = Vec::new();
        let mut field_position = 0;
        for member in members {
            match member {
                DataMember::Field(field) if is_erased(field) => {
                    erased.push(self.declared_erased(id, field, None, field_position)?);
                    field_position += 1;
                }
                DataMember::Field(field) => {
                    fields.push(self.declared_field(id, field)?);
                    field_symbols.push(field.symbol);
                    field_position += 1;
                }
                DataMember::Variant(variant) => {
                    if !variant.symbol.is_valid() {
                        return Err(foreign(id, "case without a symbol"));
                    }
                    let identity = variant.member_identity().spelling();
                    if identity.is_empty() {
                        return Err(foreign(id, "case without a declaration identity"));
                    }
                    let payload_fields = typed.data_payload_fields(variant);
                    let mut payload = Vec::with_capacity(payload_fields.len());
                    let mut payload_symbols = Vec::with_capacity(payload_fields.len());
                    for (position, field) in payload_fields.iter().enumerate() {
                        if is_erased(field) {
                            erased.push(self.declared_erased(
                                id,
                                field,
                                Some(cases.len()),
                                position,
                            )?);
                            continue;
                        }
                        payload.push(self.declared_field(id, field)?);
                        payload_symbols.push(field.symbol);
                    }
                    cases.push((identity, payload));
                    case_symbols.push((variant.symbol, payload_symbols));
                }
            }
        }
        Ok((fields, field_symbols, cases, case_symbols, erased))
    }

    /// One `[erased]` field or payload field. Its type is read as an erased
    /// binding's is (`erased_local`): a plain scalar, whose term the literal
    /// supplies, or plain data, whose term the literal names or leaves to
    /// the type's only constructor (`erased_data_term`). Anything else is
    /// refused by name.
    pub(super) fn declared_erased(
        &mut self,
        id: MachineId,
        field: &DataField,
        case: Option<usize>,
        position: usize,
    ) -> Checked<DeclaredErased> {
        if !field.symbol.is_valid() {
            return Err(foreign(id, "field without a symbol"));
        }
        // Evidence of indexed data has no layout and no term here: a
        // literal's evidence and every use of it are checked where the
        // mathematical signature reads evidence (`families::evidence_uses`).
        // Only a record's own field is read there.
        let mathematical_evidence = field.mathematical_type.is_some();
        let evidence = !mathematical_evidence && self.names_indexed_data(field.type_reference);
        if (evidence || mathematical_evidence) && case.is_some() {
            return Err(reject_unpositioned(
                id,
                "data with an erased payload field of data indexed by values",
            ));
        }
        let value_type = if evidence || mathematical_evidence {
            crate::read::families::evidence_witness()
        } else {
            self.value_type(id, field.type_reference)?
        };
        // An erased field has no layout, so data is as good a type for one
        // as a scalar: Terminal Psi keeps its type identity alone. A
        // qualified type would owe a membership proof no term here states.
        if !matches!(
            value_type,
            ValueType::Scalar(_, Qualification::NONE)
                | ValueType::Record(_, Qualification::NONE, crate::body::Regions::NONE)
        ) {
            return Err(reject_unpositioned(
                id,
                "data with an erased field of a qualified, borrowed or generic type",
            ));
        }
        let identity = field.member_identity().spelling();
        if identity.is_empty() {
            return Err(foreign(id, "field without a declaration identity"));
        }
        let type_identity = if mathematical_evidence {
            format!("mathematical-evidence::{}", identity)
        } else {
            self.typed
                .type_identity_text(self.typed.normalized_type_identity(field.type_reference))
                .filter(|identity| !identity.is_empty())
                .ok_or_else(|| foreign(id, "erased field without a type identity"))?
        };
        Ok(DeclaredErased {
            identity,
            type_identity,
            value_type,
            evidence,
            mathematical_type: field.mathematical_type,
            case,
            position,
            symbol: field.symbol,
        })
    }

    /// One declared field or payload field: its text identity for Terminal
    /// Psi's declaration and its type.
    pub(super) fn declared_field(
        &mut self,
        id: MachineId,
        field: &DataField,
    ) -> Checked<(String, ValueType)> {
        if !field.symbol.is_valid() {
            return Err(foreign(id, "field without a symbol"));
        }
        // A field that names lifetime-parameterised data without its
        // lifetime arguments, directly or behind a reference, is refused
        // where its regions are asked for (`regions::Elision::Members`).
        let value_type = self.value_type(id, field.type_reference)?;
        // A field needs storage even when its surrounding signature is
        // logical. Its exact source binder supplies the unknown carrier.
        let value_type = if let ValueType::Rigid(rigid) = value_type {
            let supplied = self
                .source_scope
                .supplied_type_reference(self.typed, field.type_reference)
                .map_err(|reason| foreign(id, reason))?;
            self.parameter_storage(id, rigid, supplied.reference)?
        } else {
            value_type
        };
        let identity = field.member_identity().spelling();
        if identity.is_empty() {
            return Err(foreign(id, "field without a declaration identity"));
        }
        Ok((identity, value_type))
    }

    /*
        The value each `const` or value parameter of an applied declaration
        stands for. `data Index<const Limit: u32> requires value < Limit`
        applied as `Index<5>` owes `value < 5`: its `requires` names the
        template's `Limit`, and the application supplies the argument
        (generics.md, "Value binders and const requirements": "Constructing
        an instance owes the coupling"). A type parameter binds no value.
        An argument may be a binder this reading holds rigid, `Index<N>` in
        `machine f<const N: u32>`; it stands for that machine's input, which
        is returned as the owner of the values.
    */
    pub(super) fn application_values(
        &self,
        id: MachineId,
        declaration: SymbolHandle,
        application: Option<&crate::source_state::SourceTypeApplication>,
        erased_fields: &[crate::body::ErasedField],
        erased_symbols: &[SymbolHandle],
    ) -> Checked<(
        Vec<(SymbolHandle, semantic_vocabulary::ScalarTerm)>,
        Option<MachineId>,
    )> {
        use crate::source_state::data::TypeParameterKind;
        use crate::source_state::types::TypeReferenceNode;
        let Some(application) = application else {
            return Ok((Vec::new(), None));
        };
        let template = self
            .typed
            .unique_data_definition_by_symbol(declaration)
            .ok_or_else(|| foreign(id, "applied data lost its template"))?;
        let mut bound = Vec::new();
        let mut owner = None;
        for parameter in self.typed.data_type_parameters(template) {
            let (TypeParameterKind::Const { type_reference }
            | TypeParameterKind::Value { type_reference }) = parameter.kind
            else {
                continue;
            };
            if let Some(erased) =
                erased_fields
                    .iter()
                    .zip(erased_symbols)
                    .find_map(|(field, symbol)| {
                        (field.value_index && *symbol == parameter.symbol).then_some(field)
                    })
            {
                if !template.requires_facts.is_empty() {
                    let root = crate::body::self_place()
                        .ok_or_else(|| foreign(id, "self place identity"))?;
                    let scalar_type = erased.value_type.scalar().ok_or_else(|| {
                        reject_unpositioned(id, "value index without a scalar carrier")
                    })?;
                    let path = vec![semantic_vocabulary::CanonicalStructuralPathSegment::Field(
                        erased.id,
                    )];
                    let term = match scalar_type {
                        ScalarType::Integer(scalar_type) => {
                            semantic_vocabulary::ScalarTerm::IntegerField {
                                version: semantic_vocabulary::ContentPlaceVersion::Current,
                                root,
                                path,
                                scalar_type,
                            }
                        }
                        ScalarType::Boolean => semantic_vocabulary::ScalarTerm::BooleanField {
                            version: semantic_vocabulary::ContentPlaceVersion::Current,
                            root,
                            path,
                        },
                        _ => {
                            return Err(reject_unpositioned(
                                id,
                                "value index has an unsupported scalar carrier",
                            ));
                        }
                    };
                    bound.push((parameter.symbol, term));
                }
                continue;
            }
            let Some((_, argument)) = application
                .substitutions
                .iter()
                .find(|(binder, _)| *binder == parameter.symbol)
            else {
                return Err(foreign(
                    id,
                    "applied data without an argument for its value parameter",
                ));
            };
            if let TypeReferenceNode::Named { symbol, .. } =
                self.typed.type_reference_table.type_reference(*argument)
                && self
                    .const_scope
                    .iter()
                    .any(|input| input.symbol == *symbol && input.owner == id)
            {
                owner = Some(id);
            }
            // Only authored data clauses consume these scalar terms. A record
            // with no such clauses still keeps its checked index and its owner.
            if !template.requires_facts.is_empty() {
                let scalar_type = self.scalar_type(id, type_reference)?;
                let term = match self.bound_scalar_value(id, scalar_type, *argument, true) {
                    Ok(term) => term,
                    Err(original_err) => {
                        let supplied = application
                            .scope
                            .supplied_type_reference(self.typed, *argument)
                            .map_err(|_| original_err)?;
                        self.bound_scalar_value(id, scalar_type, supplied.reference, true)?
                    }
                };
                bound.push((parameter.symbol, term));
            }
        }
        Ok((bound, owner))
    }

    /// Fresh and retained records admit the same types. The source application
    /// has already checked constant and machine arguments against their binders.
    pub(super) fn admit_record_argument_types(
        &mut self,
        id: MachineId,
        declaration: SymbolHandle,
        application: &crate::source_state::SourceTypeApplication,
    ) -> Checked<()> {
        let typed = self.typed;
        let template = typed
            .unique_data_definition_by_symbol(declaration)
            .ok_or_else(|| foreign(id, "applied data lost its template"))?;
        for (parameter, (_, argument)) in typed
            .data_type_parameters(template)
            .iter()
            .zip(&application.substitutions)
        {
            if matches!(
                parameter.kind,
                crate::source_state::data::TypeParameterKind::Type
            ) {
                self.value_type(id, *argument)?;
            }
        }
        Ok(())
    }

    pub(in crate::read) fn source(
        &self,
        id: MachineId,
        record: StructuralTypeId,
    ) -> Checked<&RecordSource> {
        terminal_check_tables::row(&self.record_sources, record, id, Construct::Machine)
    }

    pub(in crate::read) fn data_type(
        &self,
        id: MachineId,
        record: StructuralTypeId,
    ) -> Checked<&RecordType> {
        terminal_check_tables::row(&self.records, record, id, Construct::Machine)
    }

    /// The position in `RecordType::erased` of the erased field `symbol`
    /// names in `record`, if it names one.
    pub(in crate::read) fn erased_member(
        &self,
        id: MachineId,
        record: StructuralTypeId,
        symbol: SymbolHandle,
    ) -> Checked<Option<usize>> {
        if !symbol.is_valid() {
            return Ok(None);
        }
        Ok(self
            .source(id, record)?
            .erased
            .iter()
            .position(|erased| *erased == symbol))
    }

    /// What the field symbol of a member names in `record`: a field, or a
    /// payload field of one of its cases. Each field symbol is one
    /// declaration, so at most one answer exists. An erased field has no
    /// storage to name: the readers that can use one ask `erased_member`
    /// first, and every other read of one is refused here.
    pub(in crate::read) fn member_of(
        &self,
        id: MachineId,
        record: Opened,
        symbol: SymbolHandle,
    ) -> Checked<Member> {
        let source = self.source(id, record.record())?;
        if symbol.is_valid() && source.erased.contains(&symbol) {
            return Err(reject_unpositioned(id, "read of an erased field of data"));
        }
        if let Some(field) = source.fields.iter().position(|field| *field == symbol) {
            return Ok(Member::Field(field));
        }
        for (case, (_, payload)) in source.cases.iter().enumerate() {
            if let Some(field) = payload.iter().position(|field| *field == symbol) {
                return Ok(Member::Payload { case, field });
            }
        }
        Err(reject_unpositioned(
            id,
            "member is not a field of its receiver's data type",
        ))
    }

    /// Intrinsic equality compares tags only on a payload-free sum: no
    /// record fields and no case payloads (data_and_literals.md, "Primitive
    /// and payload-free-sum equality is intrinsic"; conformances.md,
    /// "payload-bearing sums require an explicit named conformance"). Psi
    /// 03 replaces every `==` it can type on any other data with its selected
    /// `Equatable` call, so one still here was never selected: refuse it
    /// rather than silently read the tag alone.
    pub(in crate::read) fn require_intrinsic_tag_equality(
        &self,
        id: MachineId,
        record: Opened,
    ) -> Checked<()> {
        let source = self.source(id, record.record())?;
        if source.fields.is_empty()
            && !source.cases.is_empty()
            && source.cases.iter().all(|(_, payload)| payload.is_empty())
        {
            return Ok(());
        }
        Err(reject_unpositioned(
            id,
            "`==` on data with no selected Equatable comparison",
        ))
    }

    /// The position of the case `symbol` names among `record`'s cases.
    /// structural_access.md: "Its case identity must belong to the exact
    /// selected sum type; matching case spellings in another type supply no
    /// authority." The answer comes from the case symbol alone.
    pub(in crate::read) fn case_position(
        &self,
        id: MachineId,
        record: Opened,
        symbol: SymbolHandle,
    ) -> Checked<usize> {
        self.source(id, record.record())?
            .cases
            .iter()
            .position(|(case, _)| *case == symbol)
            .ok_or_else(|| reject_unpositioned(id, "case of another type than its subject's"))
    }

    /// A field's type as a value of `record` at `regions` sees it: the
    /// row's declared type with the declaration's own lifetimes replaced by
    /// the value's (`regions::field_regions`).
    pub(in crate::read) fn field_type(
        &mut self,
        id: MachineId,
        record: Opened,
        regions: crate::body::Regions,
        field: usize,
    ) -> Checked<ValueType> {
        let record = record.record();
        let declared = self.declared_field_type(id, record, field)?;
        let substitution = self.field_regions(id, record, regions)?;
        if substitution.is_empty() {
            return Ok(declared);
        }
        Ok(self.substitute(declared, &substitution))
    }

    pub(super) fn declared_field_type(
        &self,
        id: MachineId,
        record: StructuralTypeId,
        field: usize,
    ) -> Checked<ValueType> {
        self.data_type(id, record)?
            .fields()
            .get(field)
            .map(|field| field.value_type)
            .ok_or_else(|| foreign(id, "field position past the record's declaration"))
    }

    pub(in crate::read) fn payload_type(
        &mut self,
        id: MachineId,
        record: Opened,
        regions: crate::body::Regions,
        case: usize,
        field: usize,
    ) -> Checked<ValueType> {
        let record = record.record();
        let declared = self.declared_payload_type(id, record, case, field)?;
        let substitution = self.field_regions(id, record, regions)?;
        if substitution.is_empty() {
            return Ok(declared);
        }
        Ok(self.substitute(declared, &substitution))
    }

    pub(super) fn declared_payload_type(
        &self,
        id: MachineId,
        record: StructuralTypeId,
        case: usize,
        field: usize,
    ) -> Checked<ValueType> {
        self.data_type(id, record)?
            .cases()
            .get(case)
            .and_then(|case| case.fields.get(field))
            .map(|field| field.value_type)
            .ok_or_else(|| foreign(id, "payload position past the case's declaration"))
    }
}
