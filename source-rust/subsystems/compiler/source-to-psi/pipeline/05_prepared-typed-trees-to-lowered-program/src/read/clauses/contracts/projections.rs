use super::*;

impl Program<'_> {
    /// The storage a clause's expression names. In a data clause: `self`, a
    /// field named bare, or a member path beneath either. In an admitted
    /// machine clause: a formal, whose root is its place, or a member path
    /// beneath one. `None` for an expression that names no storage.
    /// Every step is resolved from a symbol; a name or member the typed
    /// trees hold only as a spelling is refused.
    pub(in crate::read) fn projected(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        expression: ExpressionHandle,
    ) -> Checked<Option<(PlaceId, Vec<CanonicalStructuralPathSegment>, ValueType)>> {
        let Some((root, path, ty)) = self.read_projection(id, scope, expression, None)? else {
            return Ok(None);
        };
        let path = static_read_path(&path).ok_or_else(|| {
            refuse_at(
                id,
                Unserved::Contract("dynamic selection used as a static structural subject"),
            )
        })?;
        Ok(Some((root, path, ty)))
    }

    /// Select the reference's referent or the slice's first element before
    /// observing its alignment, just as an executable location query does.
    pub(in crate::read) fn alignment_observation(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        operand: ExpressionHandle,
    ) -> Checked<(PlaceId, Vec<ScalarReadProjection>)> {
        let invalid = || {
            refuse_at(
                id,
                Unserved::Contract("location alignment requires accessible storage in this clause"),
            )
        };
        let (root, mut path, value_type) = self
            .read_projection(
                id,
                scope,
                operand,
                Some(terminal_psi::StorageLocationQuery::Alignment),
            )?
            .ok_or_else(invalid)?;
        if let ValueType::Record(record, _, _) = value_type {
            if let Some((_, access)) = self.reference_referent(id, value_type)? {
                if access == terminal_psi::StructuralAccess::WriteOnlyBorrow {
                    return Err(invalid());
                }
                path.push(ScalarReadProjection::Referent);
            } else if self.alignment_view_element(id, record)?.is_some() {
                path.push(CanonicalStructuralPathSegment::FixedIndex(0).into());
            }
        }
        path.push(ScalarReadProjection::Alignment);
        Ok((root, path))
    }

    /// A location query can name a lent scalar directly. Reading its contents
    /// requires an explicit dereference. Both uses resolve the same storage path.
    pub(in crate::read) fn read_projection(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        expression: ExpressionHandle,
        location_query: Option<terminal_psi::StorageLocationQuery>,
    ) -> Checked<Option<(PlaceId, Vec<ScalarReadProjection>, ValueType)>> {
        if scope.subject.is_none()
            && !scope.formal_fields
            && !matches!(scope.result, ResultTerm::Structural(..))
        {
            return Ok(None);
        }
        let spelling = |what| refuse_at(id, Unserved::Spelling(what));
        if !expression.is_valid() {
            return Ok(None);
        }
        let (root, base, record, regions, symbol) = match self
            .typed
            .expression_table
            .expression(expression)
        {
            ExpressionNode::Name(path) => {
                if path.static_application.is_valid() {
                    return Err(refuse_at(
                        id,
                        Unserved::Contract("applied name used as a plain storage subject"),
                    ));
                }
                if path.reserved_result_of.is_valid() {
                    self.require_result_owner(id, scope, path.reserved_result_of)?;
                    return Ok(match scope.result {
                        ResultTerm::Structural(root, value_type) => {
                            Some((root, Vec::new(), value_type))
                        }
                        _ => None,
                    });
                }
                if !path.symbol.is_valid() {
                    return Err(spelling("clause name without a symbol"));
                }
                // A parameter of a named proposition being read is the
                // argument written for it where it was applied, so its
                // fields are that argument's.
                if let Some(actual) = self.proposition_argument(path.symbol) {
                    return self.read_projection(id, scope, actual, location_query);
                }
                if let Some((place, value_type)) = self.universal_binder(path.symbol) {
                    return Ok(Some((place, Vec::new(), value_type)));
                }
                // A named constant is a value, not storage: the clause reads
                // it as a scalar term (`LEVEL in Small`).
                if self.typed.named_const_declaration(path).is_some() {
                    return Ok(None);
                }
                let Some(subject) = scope.subject else {
                    // A scope that reads no formal storage names none here,
                    // as the early return above says, whether or not its
                    // result is structural.
                    if !scope.formal_fields {
                        return Ok(None);
                    }
                    // A record formal is its root place: lowering mints the
                    // record formals' places first, so the `k`-th record
                    // formal is place `k + 1` (`Signature::parameters`).
                    let slot = self.slot_of(id, scope.slots, path)?;
                    if scope.slots[slot].erased {
                        return Err(refuse_at(
                            id,
                            Unserved::Contract("erased input used as structural storage"),
                        ));
                    }
                    // The formal itself can be a membership subject. Keep its
                    // qualifications when authorizing a read of its storage.
                    let formal = &scope.slots[slot];
                    let value_type = formal.value_type;
                    if location_query.is_some() && formal.borrowed.is_some() {
                        if formal.borrowed == Some(language_core::ReferenceAccess::WriteOnly) {
                            return Err(refuse_at(
                                id,
                                Unserved::Contract("location alignment requires a readable borrow"),
                            ));
                        }
                        self.authorized(id, value_type, Access::Read)?;
                    } else if self.opened(id, Some(value_type), Access::Read)?.is_none() {
                        return Ok(None);
                    }
                    let root = formal_place(id, scope.slots, slot)?;
                    return Ok(Some((root, Vec::new(), value_type)));
                };
                if subject.symbol.is_valid() && path.symbol == subject.symbol {
                    return Ok(Some((
                        subject.root,
                        subject.path.iter().copied().map(Into::into).collect(),
                        subject.value_type,
                    )));
                }
                // A field named bare is that field of `self`, read inside
                // `self`'s value as a member of it is.
                if !subject.bare_fields {
                    return Ok(None);
                }
                let Some(record) = self.opened(id, Some(subject.value_type), Access::Read)? else {
                    return Ok(None);
                };
                let regions = match subject.value_type {
                    ValueType::Record(_, _, regions) => regions,
                    _ => crate::body::Regions::NONE,
                };
                (
                    subject.root,
                    subject.path.iter().copied().map(Into::into).collect(),
                    record,
                    regions,
                    path.symbol,
                )
            }
            ExpressionNode::Member(member) => {
                if !member.selection.field_symbol().is_valid() {
                    return Err(spelling("clause member without a field symbol"));
                }
                let not_data = || {
                    refuse_at(
                        id,
                        Unserved::Contract("member of something that is not data"),
                    )
                };
                let Some((root, mut base, receiver)) =
                    self.read_projection(id, scope, member.receiver, location_query)?
                else {
                    // A call can return a record value without giving the clause a storage place.
                    return Ok(None);
                };
                let Some(record) = self.opened(id, Some(receiver), Access::Read)? else {
                    return Err(not_data());
                };
                let regions = match receiver {
                    ValueType::Record(_, _, regions) => regions,
                    _ => crate::body::Regions::NONE,
                };
                let (record, regions) =
                    self.through_shared_referent(id, &mut base, record, regions)?;
                (root, base, record, regions, member.selection.field_symbol())
            }
            ExpressionNode::Indexed(indexed) => {
                let unavailable = |what| refuse_at(id, Unserved::Contract(what));
                let Some((root, mut path, receiver)) =
                    self.read_projection(id, scope, indexed.collection, location_query)?
                else {
                    // A closed array value has no storage place; its element
                    // is read as a value, as a called record's field is.
                    if matches!(
                        self.typed.expression_table.expression(indexed.collection),
                        ExpressionNode::ArrayLiteral(_)
                    ) {
                        return Ok(None);
                    }
                    return Err(unavailable("index of something that is not storage"));
                };
                let Some(array) = self.opened(id, Some(receiver), Access::Read)? else {
                    return Err(unavailable("index of something that is not an array"));
                };
                let regions = match receiver {
                    ValueType::Record(_, _, regions) => regions,
                    _ => crate::body::Regions::NONE,
                };
                let (array, _) = self.through_shared_referent(id, &mut path, array, regions)?;
                let (value_type, extent) = if self.is_readable_byte_view(id, array.record())? {
                    let element = self.byte_view_element_type(id, array.record())?;
                    (
                        self.value_type(id, element)?,
                        terminal_semantics::CollectionExtent::StoredLength,
                    )
                } else {
                    let (element, qualification, extent) = self.array_element(id, array)?;
                    (self.storage_value_type(id, element, qualification)?, extent)
                };
                let count = ScalarType::Integer(
                    semantic_vocabulary::IntegerType::new(
                        semantic_vocabulary::IntegerSign::Unsigned,
                        64,
                    )
                    .expect("u64 is a carrier"),
                );
                let folded = self
                    .typed
                    .closed_integer_expression_value_in(indexed.index, scope.owner);
                let selector = match (extent, folded) {
                    (terminal_semantics::CollectionExtent::Fixed(length), Some(selected)) => {
                        if matches!(
                            self.typed.expression_table.expression(indexed.index),
                            ExpressionNode::Binary(_)
                        ) {
                            self.clause_term(
                                id,
                                scope,
                                indexed.index,
                                ClauseUse::Scalar(Some(count)),
                            )?
                            .scalar(id)?;
                        }
                        let position = selected.to_u64().filter(|position| *position < length).ok_or_else(|| reject(
                            id,
                            SourceOrigin::of(self.typed.expression_table.source_span(indexed.index)),
                            format!("contract array index {selected} is outside its fixed extent {length}"),
                        ))?;
                        CanonicalStructuralPathSegment::FixedIndex(position).into()
                    }
                    (
                        terminal_semantics::CollectionExtent::Fixed(_)
                        | terminal_semantics::CollectionExtent::Parameter { .. }
                        | terminal_semantics::CollectionExtent::Application(_)
                        | terminal_semantics::CollectionExtent::StoredLength,
                        _,
                    ) => {
                        let (index, _) = self
                            .clause_term(id, scope, indexed.index, ClauseUse::Scalar(Some(count)))?
                            .scalar(id)?;
                        ScalarReadProjection::Index(Box::new(index))
                    }
                    _ => {
                        return Err(unavailable(
                            "contract index needs the actual collection extent",
                        ));
                    }
                };
                // A contract's checked index is the same primitive collection
                // operation as a body read. Retain its actual collection type
                // before publishing the source selection; bounds alone cannot
                // resolve a competing declared operator.
                let operands = self.collection_index_operand_types(id, array.record());
                self.complete_contract_operator(id, scope, expression, operands)?;
                // Keep the checked index in the same typed path as fields
                // and cases. Storage substitution must follow this exact leaf.
                path.push(selector);
                return Ok(Some((root, path, value_type)));
            }
            // `$held.slot` follows a shared reference stored in a field or
            // element across its explicit `Referent` crossing. The read
            // depends on the selected referent and its contents version,
            // not on the carrier alone (fact_validity.md, "Borrowed read
            // dependencies").
            ExpressionNode::Unary(unary)
                if unary.operator == UnaryOperator::Dereference
                    && matches!(
                        self.typed.expression_table.expression(unary.operand),
                        ExpressionNode::Member(_) | ExpressionNode::Indexed(_)
                    ) =>
            {
                let unavailable = |what| refuse_at(id, Unserved::Contract(what));
                let Some((root, mut path, carrier)) =
                    self.read_projection(id, scope, unary.operand, location_query)?
                else {
                    return Err(unavailable(
                        "dereference of other than a borrowed formal in a clause",
                    ));
                };
                let ValueType::Record(carrier, _, _) = carrier else {
                    return Err(unavailable(
                        "dereference of a value that is not a stored reference",
                    ));
                };
                let referent = match self.data_type(id, carrier)?.shape {
                    StorageShape::Reference {
                        referent,
                        access: terminal_psi::StructuralAccess::SharedBorrow,
                    } => referent,
                    StorageShape::Reference { .. } => {
                        return Err(unavailable("clause through an exclusive stored reference"));
                    }
                    _ => {
                        return Err(unavailable(
                            "dereference of a value that is not a stored reference",
                        ));
                    }
                };
                path.push(ScalarReadProjection::Referent);
                let value_type = self.storage_value_type(id, referent, Qualification::NONE)?;
                if !matches!(value_type, ValueType::Scalar(..)) {
                    return Err(unavailable("stored reference to data dereferenced whole"));
                }
                return Ok(Some((root, path, value_type)));
            }
            ExpressionNode::SavedSubject(saved) => {
                return self.contract_match_projection(id, scope, saved);
            }
            ExpressionNode::TypeExpression(_)
            | ExpressionNode::Match(_)
            | ExpressionNode::Block(_)
            | ExpressionNode::ArrayLiteral(_)
            | ExpressionNode::Atomic(_)
            | ExpressionNode::Binary(_)
            | ExpressionNode::Boolean(_)
            | ExpressionNode::Cast(_)
            | ExpressionNode::Call(_)
            | ExpressionNode::Float(_)
            | ExpressionNode::UndeterminedNaN(_)
            | ExpressionNode::Integer(_)
            | ExpressionNode::MachineValue(_)
            | ExpressionNode::Borrow(_)
            | ExpressionNode::Range(_)
            | ExpressionNode::String(_)
            | ExpressionNode::StructLiteral(_)
            | ExpressionNode::Unary(_)
            | ExpressionNode::ZeroValue(_) => return Ok(None),
        };
        let mut path = base;
        let data = self.data_type(id, record.record())?;
        let value_type = if let Some(position) = self.erased_member(id, record.record(), symbol)? {
            let erased = data
                .erased
                .get(position)
                .ok_or_else(|| refuse_at(id, Unserved::Typing("erased field position")))?;
            if erased.evidence || erased.value_type.scalar().is_none() {
                return Err(refuse_at(
                    id,
                    Unserved::Expression("read of an erased field of data"),
                ));
            }
            if let Some(case) = erased.case {
                path.push(CanonicalStructuralPathSegment::Case(data.cases()[case].id).into());
            }
            path.push(CanonicalStructuralPathSegment::Field(erased.id).into());
            let declared = erased.value_type;
            let substitution = self.field_regions(id, record.record(), regions)?;
            self.substitute(declared, &substitution)
        } else {
            match self.member_of(id, record, symbol)? {
                Member::Field(field) => {
                    path.push(
                        CanonicalStructuralPathSegment::Field(data.fields()[field].id).into(),
                    );
                    self.field_type(id, record, regions, field)?
                }
                Member::Payload { case, field } => {
                    let owner = &data.cases()[case];
                    path.push(CanonicalStructuralPathSegment::Case(owner.id).into());
                    path.push(CanonicalStructuralPathSegment::Field(owner.fields[field].id).into());
                    self.payload_type(id, record, regions, case, field)?
                }
            }
        };
        // An atomic cell is concurrently mutable storage, not a scalar a
        // predicate can name (data_and_literals.md; concurrency.md, "Atomic
        // operations"). Its standing bounds belong on its resident type.
        if location_query.is_none()
            && let ValueType::Record(cell, _, _) = value_type
            && matches!(
                self.data_type(id, cell)?.shape,
                StorageShape::AtomicCell(..)
            )
        {
            return Err(crate::reject(
                id,
                crate::SourceOrigin::of(self.typed.expression_table.source_span(expression)),
                "a predicate cannot read an atomic cell as a scalar; put the cell's standing \
                 bound on its resident type, as in `Atomic<u32 in D>`",
            ));
        }
        Ok(Some((root, path, value_type)))
    }

    /// A clause names storage beneath a stored shared reference, such as
    /// `self.buffer[4095]` for `buffer: @'s [u16; 4096]`, as the referent the
    /// reference lends: one `Referent` step, then the referent's own fields
    /// or elements. A shared referent cannot change while it is lent, so a
    /// fact about it holds for as long as the reference does. Storage behind
    /// an exclusive reference can be written through it, so a clause there is
    /// refused by name. Anything that is not a reference is `record` itself.
    pub(super) fn through_shared_referent(
        &mut self,
        id: MachineId,
        path: &mut Vec<ScalarReadProjection>,
        record: crate::read::authority::Opened,
        regions: crate::body::Regions,
    ) -> Checked<(crate::read::authority::Opened, crate::body::Regions)> {
        match self.data_type(id, record.record())?.shape {
            StorageShape::Reference {
                referent,
                access: terminal_psi::StructuralAccess::SharedBorrow,
            } => {
                path.push(ScalarReadProjection::Referent);
                let nested = self
                    .region_tuple(regions)
                    .split_first()
                    .map(|(_, nested)| nested.to_vec());
                let inner_regions = nested
                    .map(|nested| self.intern_regions(nested))
                    .unwrap_or(crate::body::Regions::NONE);
                let opened = self
                    .opened(
                        id,
                        Some(ValueType::Record(
                            referent,
                            Qualification::NONE,
                            inner_regions,
                        )),
                        Access::Read,
                    )?
                    .ok_or_else(|| {
                        refuse_at(id, Unserved::Contract("referent that is not data"))
                    })?;
                Ok((opened, inner_regions))
            }
            StorageShape::Reference { .. } => Err(refuse_at(
                id,
                Unserved::Contract("clause through an exclusive stored reference"),
            )),
            _ => Ok((record, regions)),
        }
    }
}

/// Whether a clause node reads storage as a projection: anything but a
/// unary operator, and a dereference only of a field or element, since
/// `$value` of a borrowed formal is read by its own arm.
pub(in crate::read) fn stored_referent_read(
    table: &crate::source_state::expression::ExpressionTable,
    node: &ExpressionNode,
) -> bool {
    match node {
        ExpressionNode::Unary(unary) => {
            unary.operator == UnaryOperator::Dereference
                && matches!(
                    table.expression(unary.operand),
                    ExpressionNode::Member(_) | ExpressionNode::Indexed(_)
                )
        }
        _ => true,
    }
}

pub(in crate::read) fn static_read_path(
    path: &[ScalarReadProjection],
) -> Option<Vec<CanonicalStructuralPathSegment>> {
    path.iter()
        .map(ScalarReadProjection::static_segment)
        .collect()
}
