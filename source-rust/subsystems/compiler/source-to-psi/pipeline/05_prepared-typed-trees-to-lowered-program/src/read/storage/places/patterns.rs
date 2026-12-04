use super::*;

impl Program<'_> {
    /// `let { a, b as _ } = subject;`: the marker local of a record pattern.
    /// It binds no field and ends an owned noncopy wrapper. The bound fields are the
    /// ordinary locals that follow it, each a field read of the subject; the
    /// marker only says which fields the author named, and the pattern is
    /// served when those are every field of the subject's record.
    /// `wiki/spec/language/patterns.md`: "A pattern that can fail rejects; a
    /// binding introduces no hidden branch, trap, fallback or runtime
    /// assertion." Coverage is read from the roster's field symbols and the
    /// record's own; no spelling is compared.
    pub(in crate::read) fn record_pattern(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        local: &crate::source_state::statement::TableLocalData,
    ) -> Checked<Option<crate::body::Statement>> {
        let refused = |what| refuse_at(id, what);
        if !local.pattern_subject.is_valid() {
            return Err(refused(Unserved::Spelling(
                "record pattern without a resolved subject",
            )));
        }
        let subject = self.expression(id, slots, local.initial_value, None)?;
        let mut place = &subject;
        while let ExpressionKind::Field { base, .. } = &place.kind {
            place = base;
        }
        if !matches!(place.kind, ExpressionKind::Slot(_)) {
            return Err(refused(Unserved::Statement(
                "record pattern over a value that is not a place",
            )));
        }
        let Some(record) = self.opened(id, subject.result, Access::Read)? else {
            return Err(refused(Unserved::Typing(
                "record pattern over a value that is not a record",
            )));
        };
        let types = &self.typed.type_reference_table;
        if local.type_reference.is_valid() && !types.contains_type_reference(local.type_reference) {
            return Err(refused(Unserved::Typing(
                "record pattern with a missing type reference",
            )));
        }
        let declaration_symbol = terminal_check_tables::row(
            &self.record_sources,
            record.record(),
            id,
            Construct::Machine,
        )?
        .declaration;
        let nominal = self
            .typed
            .unique_data_definition_by_symbol(declaration_symbol)
            .is_some_and(|definition| definition.cleanup_selection.is_some());
        let owned = match place.kind {
            ExpressionKind::Slot(slot) => {
                slots.get(slot).is_some_and(|slot| slot.borrowed.is_none())
            }
            _ => false,
        };
        let noncopy = !self.data_type(id, record.record())?.is_copyable();
        if declaration_symbol != local.pattern_subject {
            if let Ok(case) = self.case_position(id, record, local.pattern_subject) {
                let roster = self
                    .typed
                    .expression_table
                    .match_fields(local.pattern_fields);
                let payload = self.source(id, record.record())?.cases[case].1.len();
                let mut seen = vec![false; payload];
                let erased: Vec<usize> = self
                    .data_type(id, record.record())?
                    .erased
                    .iter()
                    .enumerate()
                    .filter(|(_, erased)| erased.case == Some(case))
                    .map(|(position, _)| position)
                    .collect();
                let mut erased_seen = vec![false; erased.len()];
                for field in roster {
                    if field.component != language_core::PatternComponent::Fields {
                        return Err(refused(Unserved::Typing("pattern that binds its case")));
                    }
                    if !field.field_symbol.is_valid() {
                        return Err(refused(Unserved::Spelling(
                            "pattern field without a symbol",
                        )));
                    }
                    if let Some(position) =
                        self.erased_member(id, record.record(), field.field_symbol)?
                        && let Some(slot) =
                            erased.iter().position(|candidate| *candidate == position)
                        && matches!(field.action, MatchFieldAction::Waive)
                    {
                        if std::mem::replace(&mut erased_seen[slot], true) {
                            return Err(crate::reject(
                                id,
                                subject.source,
                                format!(
                                    "this pattern names the payload field `{}` twice: a case \
                                     pattern names each payload field once",
                                    field.member.as_str()
                                ),
                            ));
                        }
                        continue;
                    }
                    let position = match self.member_of(id, record, field.field_symbol)? {
                        Member::Payload { case: owner, field } if owner == case => field,
                        Member::Payload { .. } | Member::Field(_) => {
                            return Err(refused(Unserved::Typing(
                                "pattern names a field of another case",
                            )));
                        }
                    };
                    if std::mem::replace(&mut seen[position], true) {
                        return Err(crate::reject(
                            id,
                            subject.source,
                            format!(
                                "this pattern names the payload field `{}` twice: a case pattern \
                                 names each payload field once",
                                field.member.as_str()
                            ),
                        ));
                    }
                }
                if seen.contains(&false) || erased_seen.contains(&false) {
                    return Err(crate::reject(
                        id,
                        subject.source,
                        "this case pattern misses a payload field: name every payload field or \
                         end the pattern with `..`",
                    ));
                }
                self.check_borrowed_pattern_bindings(
                    id,
                    slots,
                    record,
                    Some(case),
                    roster,
                    &subject,
                    subject.source,
                )?;
                return Ok(Some(crate::body::Statement::ProveCase {
                    subject,
                    case,
                    decompose: owned && (nominal || noncopy),
                }));
            }
            return Err(refused(Unserved::Typing(
                "record pattern resolved against another record",
            )));
        }
        if !local.type_is_inferred
            && local.type_reference.is_valid()
            && let TypeReferenceNode::Generic { .. } = types.type_reference(local.type_reference)
        {
            self.check_pattern_carrier(id, local.type_reference, record, subject.source)?;
        }
        let source = terminal_check_tables::row(
            &self.record_sources,
            record.record(),
            id,
            Construct::Machine,
        )?;
        if !source.cases.is_empty() {
            return Err(refused(Unserved::Typing("record pattern over a sum")));
        }
        let roster = self
            .typed
            .expression_table
            .match_fields(local.pattern_fields);
        // Typing has replaced a `..` by one waived row for each field it
        // covers, so a `let` pattern's roster names every field.
        let declaration = self.data_type(id, record.record())?;
        record_roster_coverage(id, &source.record_members(declaration), roster, false)?;
        self.check_borrowed_pattern_bindings(
            id,
            slots,
            record,
            None,
            roster,
            &subject,
            subject.source,
        )?;
        if owned && (nominal || noncopy) {
            // The consuming event retains the exact qualified operand. Its
            // independent content remains an obligation of the custody checker.
            Ok(Some(crate::body::Statement::Decompose { subject }))
        } else {
            Ok(None)
        }
    }

    /// An explicitly applied head selects its own carrier and lifetime arguments.
    /// The subject may carry additional domains or be read through a borrow.
    pub(super) fn check_pattern_carrier(
        &mut self,
        id: MachineId,
        application: crate::source_state::types::TypeReferenceHandle,
        record: Opened,
        at: SourceOrigin,
    ) -> Checked<()> {
        if application.is_valid() {
            let head = self.local_type(id, application)?;
            let carrier = Some(record.carrier());
            if !self.same_type(carrier, head) {
                let destination = if self.data_type(id, record.record())?.cases().is_empty() {
                    crate::read::rejections::Destination::RecordPattern
                } else {
                    crate::read::rejections::Destination::CasePattern
                };
                return Err(self.mistyped(
                    id,
                    at,
                    destination,
                    Some(head),
                    carrier,
                    "pattern type arguments",
                ));
            }
        }
        Ok(())
    }

    /// Check the arm's field coverage and read its optional predicate. The
    /// resolved predicate tests projected fields in order, followed by the
    /// authored guard. Both forms of dispatch evaluate it on their saved subject.
    pub(in crate::read) fn record_arm(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        record: Opened,
        pattern: &TableDestructurePattern,
        subject: &Expression,
        at: SourceOrigin,
    ) -> Checked<Option<Expression>> {
        let unserved = |what| refuse_at(id, Unserved::Transition(what));
        self.check_pattern_carrier(id, pattern.application_type, record, at)?;
        if !pattern.proof_selectors.is_empty() {
            return Err(unserved("pattern with proof selectors"));
        }
        let source = self.source(id, record.record())?;
        if pattern.head.is_valid() {
            let named = match self.typed.expression_table.expression(pattern.head) {
                ExpressionNode::Name(path) if !path.static_application.is_valid() => path.symbol,
                _ => return Err(unserved("record pattern head that is not a name")),
            };
            // Name resolution builds the same membership test as `value in D`.
            // Its checked carrier and predicate decide this arm even when the
            // domain declaration and the subject record have different names.
            if named != source.declaration && !self.names_domain(pattern) {
                return Err(crate::reject(
                    id,
                    at,
                    format!(
                        "this pattern names `{}`, which is not the record its subject holds: a \
                         record pattern names its subject's own type",
                        self.typed.expression_table.display_name(pattern.head)
                    ),
                ));
            }
        }
        let roster = self.typed.expression_table.match_fields(pattern.fields);
        if roster
            .iter()
            .any(|row| row.component != language_core::PatternComponent::Fields)
        {
            return Err(unserved("pattern that binds its case"));
        }
        let declaration = self.data_type(id, record.record())?;
        record_roster_coverage(
            id,
            &source.record_members(declaration),
            roster,
            pattern.has_rest,
        )?;
        self.check_borrowed_pattern_bindings(id, slots, record, None, roster, subject, at)?;
        if !self.has_pattern_predicate(pattern) {
            return Ok(None);
        }
        let condition = self.expression(
            id,
            slots,
            pattern.condition,
            Some(ValueType::plain(ScalarType::Boolean)),
        )?;
        if condition.result != Some(ValueType::plain(ScalarType::Boolean)) {
            return Err(refuse_at(
                id,
                Unserved::Typing("record pattern condition is not bool"),
            ));
        }
        Ok(Some(condition))
    }

    fn is_reference_type(&self, id: MachineId, value_type: ValueType) -> Checked<bool> {
        let ValueType::Record(record, _, _) = value_type else {
            return Ok(false);
        };
        Ok(matches!(
            self.data_type(id, record)?.shape,
            StorageShape::Reference { .. }
        ))
    }

    /// True when `subject` reaches borrowed storage: its root slot is borrowed,
    /// its own type is a reference, or any projection step along the path
    /// dereferences a reference or indexes a borrowed view.
    fn subject_is_borrowed(
        &self,
        id: MachineId,
        slots: &[Slot],
        subject: &Expression,
    ) -> Checked<bool> {
        let mut borrowed = subject
            .result
            .map(|ty| self.is_reference_type(id, ty))
            .transpose()?
            .unwrap_or(false);
        let mut captures = crate::read::storage_path::Captures::new(id, &self.captures);
        let root = crate::read::storage_path::walk(
            subject,
            |capture| captures.resolve(capture),
            |step, base| {
                if matches!(step.kind, ExpressionKind::Referent(_)) {
                    borrowed = true;
                } else if matches!(
                    step.kind,
                    ExpressionKind::Index { .. } | ExpressionKind::ByteElement { .. }
                ) && let Some(base_type) = base.result
                    && self.is_borrowed_view(base_type)
                {
                    borrowed = true;
                }
                Ok(())
            },
        )?;
        if let ExpressionKind::Slot(slot) = root.kind
            && slots.get(slot).is_some_and(|slot| slot.borrowed.is_some())
        {
            borrowed = true;
        }
        if !borrowed
            && let Some(root_type) = root.result
            && self.is_reference_type(id, root_type)?
        {
            borrowed = true;
        }
        Ok(borrowed)
    }

    /// True when a field of `field_type` may be bound by value from borrowed
    /// storage: scalars, copyable records, and borrowed reference/view fields.
    fn borrowed_pattern_field_bindable(
        &self,
        id: MachineId,
        field_type: ValueType,
    ) -> Checked<bool> {
        let ValueType::Record(record, _, _) = field_type else {
            return Ok(true);
        };
        let data = self.data_type(id, record)?;
        if data.is_copyable() {
            return Ok(true);
        }
        Ok(matches!(
            data.shape,
            StorageShape::Reference { .. }
                | StorageShape::ElementView { .. }
                | StorageShape::ByteSequence(
                    terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
                        | terminal_psi::ByteSequenceCarrier::BoundedView { .. }
                )
        ))
    }

    /// `wiki/spec/language/patterns.md`: "Binding a field by value from
    /// borrowed storage requires ordinary copy eligibility; non-copy fields
    /// need an authorized explicit borrow or waiver, never an implicit move.
    /// Binding a borrowed field preserves the source borrow and backing
    /// lifetime instead of copying its carrier."
    pub(super) fn check_borrowed_pattern_bindings(
        &self,
        id: MachineId,
        slots: &[Slot],
        record: Opened,
        case: Option<usize>,
        roster: &[crate::source_state::expression::TableMatchField],
        subject: &Expression,
        at: SourceOrigin,
    ) -> Checked<()> {
        if !self.subject_is_borrowed(id, slots, subject)? {
            return Ok(());
        }
        let data = self.data_type(id, record.record())?;
        for field in roster {
            if !matches!(field.action, MatchFieldAction::Bind(_)) {
                continue;
            }
            let field_type = match (case, self.member_of(id, record, field.field_symbol)?) {
                (
                    Some(expected),
                    Member::Payload {
                        case: owner,
                        field: position,
                    },
                ) if owner == expected => data
                    .cases()
                    .get(owner)
                    .and_then(|variant| variant.fields.get(position))
                    .map(|row| row.value_type),
                (None, Member::Field(position)) => {
                    data.fields().get(position).map(|row| row.value_type)
                }
                _ => None,
            };
            let Some(field_type) = field_type else {
                continue;
            };
            if !self.borrowed_pattern_field_bindable(id, field_type)? {
                return Err(crate::reject(
                    id,
                    at,
                    format!(
                        "cannot bind non-copy field `{}` by value from borrowed storage: binding \
                         from borrowed storage requires copy eligibility, never an implicit move",
                        field.member.as_str()
                    ),
                ));
            }
        }
        Ok(())
    }

    /// A member the typed trees hold only as a spelling. It is an error
    /// where the receiver is a record whose declaration has no field of
    /// that name: expressions.md, "Dot access remains data-field projection;
    /// it does not select or invoke a machine", and state_contracts.md,
    /// "Syntax, name resolution, types and declaration validity are checked
    /// as usual". Every other such member (of a sum, of a value this route
    /// does not read) stays a refusal.
    pub(super) fn unselected_member(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        member: &TableMemberExpression,
        source: SourceOrigin,
    ) -> terminal_check_tables::Refusal {
        let refused = refuse_at(id, Unserved::Spelling("member without a field symbol"));
        let name = member.member.as_str();
        if name.is_empty() || member.case_variant.is_some() {
            return refused;
        }
        let Ok(base) = self.expression(id, slots, member.receiver, None) else {
            return refused;
        };
        let held = match base.result {
            Some(value) => match self.reference_referent(id, value) {
                Ok(Some((referent, _))) => Some(referent),
                Ok(None) => Some(value),
                Err(_) => None,
            },
            None => None,
        };
        let Some(ValueType::Record(record, _, _)) = held else {
            return refused;
        };
        let Some(data) = self
            .record_sources
            .get(record)
            .and_then(|row| self.data_declaration(row.declaration))
        else {
            return refused;
        };
        let mut fields = 0;
        for declared in self.typed.data_members(data) {
            match declared {
                DataMember::Field(field) if field.name.as_str() == name => return refused,
                DataMember::Field(_) => fields += 1,
                // A member of a sum may name a payload field of a case.
                DataMember::Variant(_) => return refused,
            }
        }
        if fields == 0 {
            return refused;
        }
        // The typed trees give the member no span of its own in an
        // assignment's target; the receiver is the nearest authored place.
        let at = match source {
            SourceOrigin::Unpositioned(_) => base.source,
            authored => authored,
        };
        crate::reject(
            id,
            at,
            format!(
                "data `{}` has no field `{name}`: dot access is data-field projection, and \
                 the name after the dot must be a field its declaration has",
                data.name.as_str()
            ),
        )
    }

    /// `receiver.member`: a field of the record, or a payload field of a
    /// case of the sum, that the receiver names. Which of the two is read
    /// from the member's field symbol; a member the typed trees hold only as
    /// a spelling is refused. A directly authored payload member (`s.at`)
    /// carries its payload field's symbol when exactly one case declares
    /// that field, as stage 03 records it; whether the sum holds that case
    /// where it is read is judged on the lowered form.
    pub(in crate::read) fn member(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        expression: crate::source_state::expression::ExpressionHandle,
        member: &TableMemberExpression,
        source: SourceOrigin,
        access: Access,
    ) -> Checked<Expression> {
        let source = if self.typed.package_projection(expression).is_some() {
            self.authored_node(
                id,
                crate::source_state::SourceNode::Expression(expression),
                self.typed.expression_table.source_span(expression),
            )?
        } else {
            source
        };
        if let crate::source_state::expression::MemberSelection::CollectionMeasure(measure) =
            member.selection
        {
            return self.collection_measure(id, slots, member.receiver, measure, source);
        }
        if !member.selection.field_symbol().is_valid() {
            return Err(self.unselected_member(id, slots, member, source));
        }
        // A read of `items[i].field` copies only the field, so the indexed
        // element is read as a projection base rather than as a whole value.
        let base = match self.node(id, member.receiver)? {
            crate::source_state::expression::ExpressionNode::Indexed(indexed)
                if access == Access::Read =>
            {
                let element = self.indexed(
                    id,
                    slots,
                    indexed,
                    member.receiver,
                    None,
                    access,
                    crate::read::arrays::ElementRead::Projected,
                )?;
                self.complete_formed_operator(id, member.receiver, &element)?;
                element
            }
            _ => self.place(id, slots, member.receiver, None, access)?,
        };
        let Some(record) = self.opened_place(id, &base, access)? else {
            return Err(refuse_at(
                id,
                Unserved::Typing("member of a value that is not a record"),
            ));
        };
        // An erased field holds no executable value (contracts.md,
        // "Explicit erased bindings": it "cannot determine runtime data or
        // control"), so a runtime read of one is refused as a read of any
        // erased binding is.
        if self
            .erased_member(id, record.record(), member.selection.field_symbol())?
            .is_some()
        {
            return Err(crate::reject(
                id,
                source,
                "runtime use of an erased binding",
            ));
        }
        let regions = base
            .result
            .map_or(crate::body::Regions::NONE, ValueType::regions);
        self.check_inaccessible_access_view_field(
            id,
            record.record(),
            member.selection.field_symbol(),
            source,
        )?;
        let base = Box::new(base);
        Ok(
            match self.member_of(id, record, member.selection.field_symbol())? {
                Member::Field(field) => Expression {
                    call_context: None,
                    result: Some(
                        match self.opened_field_type(
                            id,
                            member.selection.field_symbol(),
                            record.record(),
                            regions,
                            source,
                        )? {
                            Some(opened) => opened,
                            None => self.field_type(id, record, regions, field)?,
                        },
                    ),
                    kind: ExpressionKind::Field { base, field },
                    source,
                },
                Member::Payload { case, field } => Expression {
                    call_context: None,
                    result: Some(self.payload_type(id, record, regions, case, field)?),
                    kind: ExpressionKind::Payload { base, case, field },
                    source,
                },
            },
        )
    }

    /// Read authored record or selected-case fields in their written order.
    /// A final `..` supplies checked zero values for missing runtime fields;
    /// without it the literal must supply every runtime field.
    pub(in crate::read) fn record_literal(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        expression: ExpressionHandle,
        literal: &TableStructLiteral,
        source: SourceOrigin,
        mutable_destination: bool,
    ) -> Checked<Expression> {
        let expected = self.expected.take();
        let unserved = |what| refuse_at(id, Unserved::Expression(what));
        let typing = |what| refuse_at(id, Unserved::Typing(what));
        let spelling = |what| refuse_at(id, Unserved::Spelling(what));
        // A case literal names its case by symbol; one the typed trees hold
        // only as a name is a spelling.
        let case_symbol = match (literal.case_symbol, &literal.case_name) {
            (Some(symbol), _) if symbol.is_valid() => Some(symbol),
            (Some(_), _) | (None, Some(_)) => {
                return Err(spelling("case literal without a case symbol"));
            }
            (None, None) => None,
        };
        if !literal.type_symbol.is_valid() {
            return Err(spelling("record literal without a type symbol"));
        }
        let declaration = self
            .data_declaration(literal.type_symbol)
            .ok_or_else(|| unserved("literal of a type that is not a data declaration"))?;
        let package =
            crate::read::packages::check_construction(self.typed, id, declaration, literal)?;
        let mut package_witnesses = Vec::new();
        if let Some(evidence) = literal.package.as_deref() {
            for &ty in &evidence.witnesses {
                let value = self.value_type(id, ty)?;
                package_witnesses.push(self.storage_type(id, ty, value)?);
            }
        }
        let (result, record) = self.record_literal_type(id, expression, literal, expected)?;
        let regions = result.regions();
        // The literal constructs this carrier, so it names its fields and
        // cases without asking any domain (`authority::Opened::constructing`).
        let constructed = Opened::constructing(record);
        let case = match case_symbol {
            Some(symbol) => Some(self.case_position(id, constructed, symbol)?),
            None => None,
        };
        let substitution = self.field_regions(id, record, regions)?;
        let data = self.data_type(id, record)?;
        let declared_fields = match case {
            Some(case) => data
                .cases()
                .get(case)
                .ok_or_else(|| typing("case position past the sum's declaration"))?
                .fields
                .as_slice(),
            None if data.cases().is_empty() => data.fields(),
            None => return Err(typing("literal of a sum without a case")),
        };
        let names: Vec<String> = declared_fields
            .iter()
            .map(|field| field.identity.clone())
            .collect();
        let declared: Vec<ValueType> = declared_fields
            .iter()
            .map(|field| field.value_type)
            .collect();
        let erased: Vec<usize> = data
            .erased
            .iter()
            .enumerate()
            .filter(|(_, erased)| erased.case == case && !erased.value_index)
            .map(|(position, _)| position)
            .collect();
        let declared: Vec<ValueType> = declared
            .into_iter()
            .map(|field| self.substitute(field, &substitution))
            .collect();
        let authored = self.typed.expression_table.struct_fields(literal.fields);
        let mut sibling_operations: Vec<(SymbolHandle, SymbolHandle)> = Vec::new();
        for field in authored {
            if !field.field_symbol.is_valid() {
                continue;
            }
            let selected = match self.typed.expression_table.expression(field.value) {
                ExpressionNode::MachineValue(value) if value.selected.symbol.is_valid() => {
                    Some(value.selected.symbol)
                }
                ExpressionNode::Name(path)
                    if path.symbol.is_valid()
                        && self.typed.machine_by_symbol(path.symbol).is_some() =>
                {
                    Some(path.symbol)
                }
                _ => None,
            };
            if let Some(selected) = selected {
                sibling_operations.push((field.field_symbol, selected));
            }
        }
        let mut seen = vec![false; declared.len()];
        let mut erased_seen = vec![false; erased.len()];
        let mut fields = Vec::with_capacity(declared.len());
        let mut erased_terms = Vec::with_capacity(erased.len());
        for field in authored {
            if !field.field_symbol.is_valid() {
                return Err(spelling("record literal field without a symbol"));
            }
            // contracts.md, "Explicit erased bindings": "Construction
            // supplies the erased term". The literal's term for an erased
            // field is read as an erased local's initializer is, and is no
            // runtime operand: the record has no storage for it.
            if let Some(position) = self.erased_member(id, record, field.field_symbol)? {
                let slot = erased
                    .iter()
                    .position(|candidate| *candidate == position)
                    .ok_or_else(|| typing("case literal names a field of another case"))?;
                if std::mem::replace(&mut erased_seen[slot], true) {
                    return Err(typing("record literal names a field twice"));
                }
                let (math_type, field_name) = {
                    let erased_field = &self.data_type(id, record)?.erased[position];
                    (
                        erased_field.mathematical_type,
                        erased_field.identity.clone(),
                    )
                };
                if let Some(math_type) = math_type {
                    self.read_evidence_field_citation(
                        id,
                        &field_name,
                        math_type,
                        field.value,
                        &sibling_operations,
                    )?;
                    continue;
                }
                if let Some(erased_term) =
                    self.erased_field_term(id, slots, record, position, field.value)?
                {
                    erased_terms.push(erased_term);
                }
                continue;
            }
            let position = match case {
                None => self.field_position(
                    id,
                    record,
                    field.field_symbol,
                    Unserved::Typing("record literal names a field of another type"),
                )?,
                Some(case) => match self.member_of(id, constructed, field.field_symbol)? {
                    Member::Payload { case: owner, field } if owner == case => field,
                    Member::Payload { .. } | Member::Field(_) => {
                        return Err(typing("case literal names a field of another case"));
                    }
                },
            };
            if std::mem::replace(&mut seen[position], true) {
                return Err(typing("record literal names a field twice"));
            }
            let storage_type = declared[position];
            let field_type = if let Some(package) = &package {
                let concrete = package
                    .get(&field.field_symbol)
                    .ok_or_else(|| typing("package literal lacks its concrete field type"))?;
                let concrete = self.value_type(id, *concrete)?;
                self.substitute(concrete, &substitution)
            } else {
                storage_type
            };
            let dependent = self.mathematical && self.depends_on_type_field(field_type);
            let operand =
                self.expression(id, slots, field.value, (!dependent).then_some(field_type))?;
            let operand = if !dependent && !self.agrees(operand.result, Some(field_type)) {
                match self.transport_record_expression(id, operand, field_type) {
                    Ok(transported) => transported,
                    Err(operand) => {
                        return Err(self.mistyped(
                            id,
                            operand.source,
                            crate::read::rejections::Destination::Field,
                            Some(field_type),
                            operand.result,
                            "record literal field type",
                        ));
                    }
                }
            } else {
                operand
            };
            if field_type != storage_type
                && !self.agrees(operand.result, Some(storage_type))
                && !self.package_field_storage_agrees(
                    literal.type_symbol,
                    &package_witnesses,
                    storage_type,
                    field_type,
                )
            {
                return Err(unserved(
                    "package field has no checked uniform representation",
                ));
            }
            fields.push((position, operand));
        }
        // No zero value stands in for an erased term: "there is no general
        // implicit inhabitance or default-value search".
        // `data_and_literals.md`, "Explicit field omission": a literal without
        // `..` supplies every ordinary runtime field, so an omission without
        // the marker is a rejection of the program, not an unjudged form.
        let missing = |present: &[bool]| {
            present
                .iter()
                .zip(&names)
                .filter(|(present, _)| !**present)
                .map(|(_, name)| format!("`{name}`"))
                .collect::<Vec<_>>()
                .join(", ")
        };
        // An omitted erased field whose type has one reachable nullary
        // constructor is supplied by it, with or without `..`
        // (data_and_literals.md: "That rule does not require or derive
        // from `..`").
        for (slot, position) in erased.iter().enumerate() {
            if !erased_seen[slot] && self.erased_field_determined(id, record, *position)? {
                erased_seen[slot] = true;
            }
        }
        if erased_seen.contains(&false) {
            return Err(if literal.zero_omitted_fields {
                unserved("record literal that leaves an erased field to `..`")
            } else {
                crate::reject(
                    id,
                    source,
                    "this literal omits an erased field: a literal supplies every field, no \
                     zero value stands in for an erased term, and only a type with exactly one \
                     constructor, taking no fields, supplies its own",
                )
            });
        }
        let has_omissions = seen.contains(&false);
        let mutable_omission =
            (mutable_destination && literal.zero_omitted_fields && has_omissions)
                .then_some(fields.len());
        if has_omissions {
            if !literal.zero_omitted_fields {
                return Err(crate::reject(
                    id,
                    source,
                    format!(
                        "this literal omits {}: a literal without `..` supplies every runtime \
                         field, so supply them or end the literal with `..` to request zero \
                         values",
                        missing(&seen)
                    ),
                ));
            }
            // Evaluate authored fields first. A mutable literal leaves a slot
            // without an operand only when the declared type has no zero value.
            for (position, (present, field_type)) in seen.iter().zip(&declared).enumerate() {
                if !present {
                    if mutable_omission.is_some()
                        && !self.has_zero_representation(id, *field_type)?
                    {
                        continue;
                    }
                    let zero = self.field_zero(
                        id,
                        *field_type,
                        Some(&names[position]),
                        source,
                        mutable_omission.is_some(),
                    )?;
                    fields.push((position, zero));
                }
            }
        }
        if !self.record_value_indices(id, record)?.is_empty() {
            let application = [
                literal.application_type,
                self.typed
                    .expression_table
                    .constructed_value_type_reference(expression),
                self.typed
                    .expression_const_declaration(expression)
                    .map_err(spelling)?
                    .map_or_else(
                        crate::source_state::types::TypeReferenceHandle::invalid,
                        |constant| constant.declared_type,
                    ),
            ]
            .into_iter()
            .find(|reference| reference.is_valid())
            .ok_or_else(|| {
                unserved("value-indexed record literal without its complete application")
            })?;
            erased_terms.extend(self.value_index_expressions(
                id,
                slots,
                record,
                application,
                source,
            )?);
        }
        Ok(Expression {
            call_context: None,
            kind: match case {
                None => ExpressionKind::Record {
                    mutable_omission,
                    package_witnesses,
                    fields,
                    erased: erased_terms,
                },
                Some(case) => ExpressionKind::Case {
                    mutable_omission,
                    case,
                    fields,
                    erased: erased_terms,
                },
            },
            result: Some(result),
            source,
        })
    }
}
