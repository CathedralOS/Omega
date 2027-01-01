// Support for `bodies`: handles borrow/lifetime/region checks, zero-value
// default eligibility, literal and reference-field coercion, call-argument
// adaptation, and returned-reference wrapping.

use super::*;

impl<'a, 'ctx> BodyLowerer<'a, 'ctx> {
    pub(super) fn project_record(
        &self,
        base: Expression,
        record_id: semantic_vocabulary::StructuralTypeId,
    ) -> (Expression, semantic_vocabulary::StructuralTypeId) {
        let Some(StorageShape::Reference { referent, .. }) = self
            .context
            .records
            .get(record_id)
            .map(|record| &record.shape)
        else {
            return (base, record_id);
        };
        let source = base.source;
        let result = base.result.and_then(|ty| match ty {
            ValueType::Record(_, qualification, regions) => {
                Some(ValueType::Record(*referent, qualification, regions))
            }
            _ => None,
        });
        (
            Expression::new(
                ExpressionKind::Referent(std::sync::Arc::new(base)),
                result,
                source,
            ),
            *referent,
        )
    }

    pub(super) fn byte_element_record(&mut self) -> semantic_vocabulary::StructuralTypeId {
        self.context.intern_scalar_element_record(
            ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).expect("u8")),
            crate::body::Qualification::NONE,
        )
    }

    pub(super) fn mutable_slice_element(
        &mut self,
        parameter: semantic_vocabulary::StructuralTypeId,
        descriptor: semantic_vocabulary::StructuralTypeId,
    ) -> Option<semantic_vocabulary::StructuralTypeId> {
        use terminal_psi::ByteSequenceCarrier;

        match (
            &self.context.records.get(parameter)?.shape,
            &self.context.records.get(descriptor)?.shape,
        ) {
            (
                StorageShape::ElementView {
                    element,
                    qualification: held,
                    access: None,
                },
                StorageShape::ElementView {
                    element: wanted,
                    qualification: requested,
                    access: Some(terminal_psi::StructuralAccess::MutableBorrow),
                },
            ) if element == wanted && held == requested => Some(*element),
            (
                StorageShape::ByteSequence(ByteSequenceCarrier::BorrowedView { access: None }),
                StorageShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                    access: Some(terminal_psi::StructuralAccess::MutableBorrow),
                }),
            ) => Some(self.byte_element_record()),
            _ => None,
        }
    }

    pub(super) fn reject_local_borrow_escape(
        &self,
        target: Option<&Expression>,
        dest_ty: ValueType,
        value: &Expression,
    ) -> Checked<()> {
        fn root_slot(expr: &Expression) -> Option<usize> {
            match &expr.kind {
                ExpressionKind::Slot(slot) => Some(*slot),
                ExpressionKind::Field { base, .. }
                | ExpressionKind::Payload { base, .. }
                | ExpressionKind::Index { base, .. }
                | ExpressionKind::ByteElement { base, .. }
                | ExpressionKind::Referent(base) => root_slot(base),
                _ => None,
            }
        }
        fn borrowed_source_slot(expr: &Expression) -> Option<usize> {
            match &expr.kind {
                ExpressionKind::Borrow { place, .. } => root_slot(place),
                ExpressionKind::CollectionView { base, .. }
                | ExpressionKind::CollectionSubslice { base, .. } => root_slot(base),
                _ => None,
            }
        }
        fn find_qualified_name(
            syntax: &syntax_trees::SyntaxTrees,
            machine: &syntax_trees::item::Machine,
            target_span: source_text::SourceSpan,
            prefix: &str,
        ) -> Option<String> {
            let name = machine.name.as_str(syntax);
            let full = if prefix.is_empty() {
                name.to_owned()
            } else {
                format!("{prefix}::{name}")
            };
            if machine.name.source_span() == target_span {
                return Some(full);
            }
            for nested in machine.nested_machines.handles() {
                if let syntax_trees::declarations::Item::Machine(child) = syntax.items.item(nested)
                    && let Some(found) = find_qualified_name(syntax, child, target_span, &full)
                {
                    return Some(found);
                }
            }
            None
        }
        // A return always leaves this activation. Assignments can escape via a formal.
        if let Some(target) = target
            && root_slot(target).is_none_or(|slot| slot >= self.names.formals.len())
        {
            return Ok(());
        }
        // The lifetime of the referent does not extend the lifetime of
        // a reference cell. A returned borrow must keep both layers live.
        if target.is_none() && self.return_reference_access.is_some() {
            if let ExpressionKind::Borrow { place, .. } = &value.kind
                && matches!(
                    place.kind,
                    ExpressionKind::Borrow { .. } | ExpressionKind::OwnedTemporary { .. }
                )
            {
                return Err(crate::reject(
                    self.machine_id,
                    value.source,
                    "local storage cannot establish the result lifetime of a borrowed temporary",
                ));
            }
            if let ExpressionKind::NativeBorrow {
                operation, operand, ..
            } = &value.kind
            {
                if *operation == language_core::sealed_intrinsics::NativeBorrow::Upgrade {
                    if let Some(promised) =
                        reference_lifetime_name(self.context.syntax, self.return_type)
                        && let Some(slot) =
                            borrowed_source_slot(operand).or_else(|| root_slot(operand))
                        && slot < self.names.formals.len()
                        && self.scope.slot_lifetime(slot) != Some(promised.as_str())
                    {
                        return Err(crate::reject(
                            self.machine_id,
                            value.source,
                            "a mutability upgrade cannot extend the lifetime of its input loan",
                        ));
                    }
                } else if let ExpressionKind::StorageLocation {
                    query: terminal_psi::StorageLocationQuery::Address,
                    place,
                    ..
                } = &operand.kind
                    && let ExpressionKind::Slot(slot) = place.kind
                    && !self.scope.is_borrowed(slot)
                {
                    return Err(crate::reject(
                        self.machine_id,
                        value.source,
                        "a returned native borrow cannot outlive its local backing storage",
                    ));
                }
            }
        }
        let dest_carries_borrow = matches!(
            dest_ty,
            ValueType::Record(record_id, _, _)
                if self.context.records.get(record_id).is_some_and(|record| matches!(
                    record.shape,
                    StorageShape::Reference { .. }
                        | StorageShape::ElementView { access: Some(_), .. }
                        | StorageShape::ByteSequence(
                            terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
                        )
                ))
        );
        if !dest_carries_borrow {
            return Ok(());
        }
        let Some(source_slot) = borrowed_source_slot(value) else {
            return Ok(());
        };
        if source_slot < self.names.formals.len() || self.scope.is_borrowed(source_slot) {
            return Ok(());
        }
        let source_is_ref_carrier = matches!(
            self.scope.slot_type(source_slot),
            Some(ValueType::Record(record_id, _, _))
                if self.context.records.get(record_id).is_some_and(|record| matches!(
                    record.shape,
                    StorageShape::Reference { .. }
                        | StorageShape::ElementView { access: Some(_), .. }
                        | StorageShape::ByteSequence(
                            terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
                        )
                ))
        );
        if source_is_ref_carrier {
            return Ok(());
        }
        let local_name = self
            .scope
            .name_slots
            .iter()
            .rev()
            .find_map(|(name, slot)| (*slot == source_slot).then_some(name.as_ref()))
            .filter(|name| !name.is_empty())
            .unwrap_or("local");
        let body_owner = self
            .names
            .declared
            .and_then(|target_span| {
                self.context.syntax.roots.items.iter().find_map(|&handle| {
                    let syntax_trees::declarations::Item::Machine(root_machine) =
                        self.context.syntax.items.item(handle)
                    else {
                        return None;
                    };
                    find_qualified_name(self.context.syntax, root_machine, target_span, "")
                })
            })
            .unwrap_or_else(|| self.names.machine.to_string());
        Err(crate::reject(
            self.machine_id,
            value.source,
            format!(
                "the place it is assigned to requires one of the machine's declared lifetimes. Storage for `{local_name}` does not outlive the call, so local storage cannot establish that promise while reading the body of `{body_owner}`"
            ),
        ))
    }

    pub(super) fn coerce_reference_field_value(
        &mut self,
        value: &mut Expression,
        expected_type: ValueType,
        source: SourceOrigin,
    ) -> bool {
        let ValueType::Record(ref_rec_id, _, _) = expected_type else {
            return false;
        };
        // A mutable range/slice borrow (`@mutable a[..]` / `@mutable a[0..n]`)
        // is wrapped in `ExpressionKind::Borrow` for call-argument lowering.
        // When stored in a slice-view field, slot, or element, unwrap that
        // outer wrapper so persistent lowering locates the slice descriptor
        // directly.
        if matches!(
            self.context.records.get(ref_rec_id).map(|rec| &rec.shape),
            Some(
                StorageShape::ElementView { .. }
                    | StorageShape::ByteSequence(
                        terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
                    )
            )
        ) && matches!(
            value.kind,
            ExpressionKind::Borrow { ref place, .. }
                if matches!(
                    place.kind,
                    ExpressionKind::CollectionView { .. }
                        | ExpressionKind::CollectionSubslice { .. }
                )
        ) {
            let borrow_placeholder = Expression::new(ExpressionKind::Boolean(false), None, source);
            if let ExpressionKind::Borrow { place, .. } =
                std::mem::replace(value, borrow_placeholder).kind
            {
                *value = std::sync::Arc::unwrap_or_clone(place);
                return true;
            }
        }
        // Form a loan at each arrival before joining views. The joined
        // descriptor must retain every possible parent and its handback.
        if matches!(
            self.context.records.get(ref_rec_id).map(|row| &row.shape),
            Some(
                StorageShape::ElementView { .. }
                    | StorageShape::ByteSequence(
                        terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
                    )
            )
        ) && let ExpressionKind::Match { arms, default, .. } = &mut value.kind
        {
            let mut complete = !arms.is_empty() || default.is_some();
            let mut coerce_arm = |arm: &mut Expression| {
                let selected = match &mut arm.kind {
                    ExpressionKind::Block {
                        value: Some(inner), ..
                    } => std::sync::Arc::make_mut(inner),
                    _ => &mut *arm,
                };
                if self.coerce_reference_field_value(selected, expected_type, selected.source)
                    || selected.result == Some(expected_type)
                {
                    arm.result = Some(expected_type);
                } else {
                    complete = false;
                }
            };
            crate::body::expressions::mutate_arc_slice(arms, |arms| {
                for (_, arm) in arms.iter_mut() {
                    coerce_arm(arm);
                }
            });
            if let Some(default_arc) = default.as_mut() {
                coerce_arm(std::sync::Arc::make_mut(default_arc));
            }
            if complete {
                value.result = Some(expected_type);
            }
            return complete;
        }
        // A direct mutable slice parameter carries permission on the slot.
        // A stored view must carry it in the descriptor. Reborrow the exact
        // element type so lowering emits the loan and its handback.
        if let ExpressionKind::Slot(slot) = value.kind
            && self.scope.borrowed_access(slot) == Some(language_core::ReferenceAccess::Mutable)
            && let Some(ValueType::Record(actual, qualification, regions)) = value.result
            && qualification == expected_type.qualification()
            && let Some(element) = self.mutable_slice_element(actual, ref_rec_id)
        {
            let base = Expression {
                kind: ExpressionKind::Slot(slot),
                result: value.result,
                source: value.source,
                call_context: value.call_context.take(),
            };
            value.kind = ExpressionKind::CollectionView {
                base: std::sync::Arc::new(base),
                access: language_core::ReferenceAccess::Mutable,
                element,
                contract: None,
            };
            value.result = Some(ValueType::Record(ref_rec_id, qualification, regions));
            return true;
        }
        // A borrowed slice parameter is caller storage. A stored view must
        // borrow that backing again, never move the caller's descriptor.
        if value.result == Some(expected_type)
            && let ExpressionKind::Slot(slot) = value.kind
            && let Some(access) = self.scope.borrowed_access(slot)
            && let Some(StorageShape::ElementView { element, .. }) = self
                .context
                .records
                .get(ref_rec_id)
                .map(|record| &record.shape)
        {
            *value = Expression::new(
                ExpressionKind::CollectionView {
                    base: std::sync::Arc::new(Expression::new(
                        ExpressionKind::Slot(slot),
                        value.result,
                        value.source,
                    )),
                    access,
                    element: *element,
                    contract: None,
                },
                Some(expected_type),
                source,
            );
            return true;
        }
        let Some(StorageShape::Reference {
            access: ref_access, ..
        }) = self.context.records.get(ref_rec_id).map(|rec| &rec.shape)
        else {
            return false;
        };
        let ref_access = *ref_access;
        if matches!(value.kind, ExpressionKind::Borrow { .. }) {
            value.result = Some(expected_type);
            return true;
        }
        if let ExpressionKind::Match {
            ref mut arms,
            ref mut default,
            ..
        } = value.kind
        {
            let mut all_coerced = !arms.is_empty() || default.is_some();
            crate::body::expressions::mutate_arc_slice(arms, |arms| {
                for (_, arm_expression) in arms.iter_mut() {
                    if arm_expression.result != Some(expected_type)
                        && !self.coerce_reference_field_value(
                            arm_expression,
                            expected_type,
                            arm_expression.source,
                        )
                    {
                        all_coerced = false;
                    }
                }
            });
            if let Some(default_arc) = default.as_mut()
                && default_arc.result != Some(expected_type)
            {
                let default_expression = std::sync::Arc::make_mut(default_arc);
                if !self.coerce_reference_field_value(
                    default_expression,
                    expected_type,
                    default_expression.source,
                ) {
                    all_coerced = false;
                }
            }
            if all_coerced {
                value.result = Some(expected_type);
                return true;
            }
        }
        if let ExpressionKind::Block {
            value: Some(ref mut tail),
            ..
        } = value.kind
        {
            let tail_source = tail.source;
            if tail.result == Some(expected_type)
                || self.coerce_reference_field_value(
                    std::sync::Arc::make_mut(tail),
                    expected_type,
                    tail_source,
                )
            {
                value.result = Some(expected_type);
                return true;
            }
        }
        if let ExpressionKind::Slot(slot) = value.kind
            && self.scope.is_borrowed(slot)
        {
            let access = match ref_access {
                terminal_psi::StructuralAccess::SharedBorrow => {
                    language_core::ReferenceAccess::Shared
                }
                terminal_psi::StructuralAccess::MutableBorrow => {
                    language_core::ReferenceAccess::Mutable
                }
                terminal_psi::StructuralAccess::WriteOnlyBorrow => {
                    language_core::ReferenceAccess::WriteOnly
                }
                terminal_psi::StructuralAccess::Owned => language_core::ReferenceAccess::Shared,
            };
            let inner = std::mem::replace(
                value,
                Expression::new(ExpressionKind::Slot(slot), None, source),
            );
            *value = Expression::new(
                ExpressionKind::Borrow {
                    access,
                    place: std::sync::Arc::new(inner),
                    home: None,
                    window: None,
                },
                Some(expected_type),
                source,
            );
            return true;
        }
        false
    }

    pub(super) fn type_has_zero_representation(&self, value_type: ValueType) -> bool {
        self.zeroable_at_depth(value_type, 0)
    }

    pub(super) fn zeroable_at_depth(&self, value_type: ValueType, depth: usize) -> bool {
        match value_type {
            ValueType::Scalar(
                ScalarType::Integer(_) | ScalarType::BooleanBits(_) | ScalarType::IeeeFloat(_),
                qual,
            ) => !qual.domains.members().any(|domain| {
                let symbol = domain.declaration.arena_index();
                let item = self
                    .context
                    .item_for_symbol(symbol)
                    .or_else(|| self.context.item_for_symbol(symbol.saturating_add(1)));
                let Some(handle) = item else {
                    return false;
                };
                let syntax_trees::item::Item::Domain(def) = self.context.syntax.items.item(handle)
                else {
                    return false;
                };
                matches!(
                    super::super::access::domain_policy_plan(&self.context, def)
                        .map(|plan| plan.issuance),
                    Some(super::super::access::Issuance::Only(_))
                )
            }),
            ValueType::Scalar(ScalarType::UnsizedBoolean | ScalarType::Callable(_), _) => false,
            ValueType::Record(record_id, _, _) => {
                self.record_has_zero_representation(record_id, depth)
            }
        }
    }

    pub(super) fn record_has_zero_representation(
        &self,
        record_id: semantic_vocabulary::StructuralTypeId,
        depth: usize,
    ) -> bool {
        // Depth cap guards against recursive structural types during zeroability checks.
        if depth > 16 {
            return false;
        }
        let Some(record) = self.context.records.get(record_id) else {
            return false;
        };
        // Zero supplies storage only. The checker must still establish every
        // predicate, including those of the first case of a zeroed sum.
        let zero_case = (!record.cases().is_empty()).then_some(0);
        if record.erased.iter().any(|field| field.case == zero_case) {
            return false;
        }
        match &record.shape {
            StorageShape::PrimitiveScalar {
                scalar_type:
                    ScalarType::Integer(_) | ScalarType::BooleanBits(_) | ScalarType::IeeeFloat(_),
                ..
            } => true,
            StorageShape::AtomicCell(_, qual) => qual.is_none(),
            StorageShape::ByteSequence(terminal_psi::ByteSequenceCarrier::BorrowedView {
                access: Some(terminal_psi::StructuralAccess::SharedBorrow) | None,
            }) => true,
            StorageShape::FixedArray { element, .. } => {
                self.record_has_zero_representation(*element, depth + 1)
            }
            StorageShape::Record(_) | StorageShape::Sum(_) => record
                .cases()
                .first()
                .map_or_else(|| record.fields(), |case| case.fields.as_ref())
                .iter()
                .all(|field| {
                    field.byte_predicates.holds_for(&[])
                        && self.zeroable_at_depth(field.value_type, depth + 1)
                }),
            _ => false,
        }
    }

    pub(super) fn zero_default_expression(
        &self,
        value_type: ValueType,
        for_mutable_omission: bool,
        source: SourceOrigin,
    ) -> Expression {
        if let ValueType::Record(record_id, _, _) = value_type
            && matches!(
                self.context.records.get(record_id).map(|rec| &rec.shape),
                Some(StorageShape::ByteSequence(
                    terminal_psi::ByteSequenceCarrier::BorrowedView {
                        access: Some(terminal_psi::StructuralAccess::SharedBorrow) | None,
                    }
                ))
            )
        {
            return Expression::new(
                ExpressionKind::ByteLiteral(std::sync::Arc::from([])),
                Some(value_type),
                source,
            );
        }
        if let ValueType::Scalar(scalar, qual) = value_type
            && !qual.is_none()
        {
            if for_mutable_omission && !qual.domains.is_empty() {
                return Expression::new(
                    ExpressionKind::Zero,
                    Some(ValueType::Scalar(
                        scalar,
                        crate::body::Qualification {
                            secrecy: qual.secrecy,
                            policy: qual.policy,
                            domains: crate::body::Qualification::NONE.domains,
                        },
                    )),
                    source,
                );
            }
            if !qual.domains.is_empty() {
                let mut clauses = Vec::new();
                let mut first_label = None;
                for domain in qual.domains.members() {
                    if let Some(app) = self
                        .context
                        .scalar_applications
                        .iter()
                        .find(|app| app.instance == domain)
                    {
                        for clause in &app.clauses {
                            if !matches!(clause, semantic_vocabulary::Proposition::Truth) {
                                clauses.push(clause.clone());
                            }
                        }
                        if first_label.is_none() {
                            first_label = Some(app.label());
                        }
                    }
                }
                if !clauses.is_empty() {
                    let stated_domain = format!(
                        "domain `{}`",
                        first_label.unwrap_or_else(|| "scalar".to_owned())
                    );
                    return Expression::new(ExpressionKind::Establish {
                            operand: std::sync::Arc::new(Expression::new(ExpressionKind::Zero, Some(ValueType::plain(scalar)), source)),
                            clauses: std::sync::Arc::from(clauses),
                            const_values: std::sync::Arc::from([]),
                            stated: terminal_check_tables::program::EstablishedCondition::DomainMembership(
                                stated_domain.into_boxed_str(),
                            ),
                        }, Some(value_type), source);
                }
            }
            return Expression::new(
                ExpressionKind::Requalify(std::sync::Arc::new(Expression::new(
                    ExpressionKind::Zero,
                    Some(ValueType::plain(scalar)),
                    source,
                ))),
                Some(value_type),
                source,
            );
        }
        Expression::new(ExpressionKind::Zero, Some(value_type), source)
    }

    pub(super) fn cast_application(
        &self,
        cast: &syntax_trees::expression::TableCastExpression,
        scalar: ScalarType,
    ) -> Option<&crate::qualifications::ScalarApplication> {
        if self.context.scalar_applications.is_empty() {
            return None;
        }
        let path = self
            .context
            .syntax
            .expressions
            .identifier_path_members(cast.semantic_domain);
        let symbol = self
            .context
            .resolved
            .cast_domain(path.last()?.source_span())?;
        let arguments = self
            .context
            .literal_arguments(cast.semantic_domain_arguments)?;
        self.context.scalar_applications.iter().find(|application| {
            application.declaration_symbol_raw() == symbol.raw()
                && application.carrier == scalar
                && application.arguments == arguments
        })
    }

    pub(super) fn lower_domain_entry_clauses_for_cast(
        &self,
        cast: &syntax_trees::expression::TableCastExpression,
        scalar_type: ScalarType,
        selected: Option<&syntax_trees::item::DomainDefinition>,
    ) -> Checked<Option<Vec<semantic_vocabulary::Proposition>>> {
        let path_members = self
            .context
            .syntax
            .expressions
            .identifier_path_members(cast.semantic_domain);
        let full_domain_name = path_members
            .iter()
            .map(|ident| ident.as_str(self.context.syntax))
            .collect::<Vec<_>>()
            .join("::");
        let short_domain_name = path_members
            .last()
            .map(|ident| ident.as_str(self.context.syntax).to_owned())
            .unwrap_or_default();
        if let Some(application) = self.cast_application(cast, scalar_type) {
            return Ok(Some(application.clauses.clone()));
        }
        let Some(domain_def) = selected
            .or_else(|| {
                self.context
                    .domain_for_subject(&full_domain_name, cast.value)
            })
            .or_else(|| self.context.domain_definition_by_name(&full_domain_name))
            .or_else(|| {
                self.context
                    .domain_for_subject(&short_domain_name, cast.value)
            })
            .or_else(|| self.context.domain_definition_by_name(&short_domain_name))
        else {
            return Ok(None);
        };
        let mut const_bindings = Vec::new();
        let width_param_name =
            super::super::contracts::domain_width_param_name(&self.context, domain_def);
        if let Some(binding) = super::super::contracts::domain_width_const_binding(
            &self.context,
            domain_def,
            scalar_type,
        ) {
            const_bindings.push(binding);
        }
        let type_parameters: Vec<_> = self
            .context
            .syntax
            .items
            .type_parameters(domain_def.type_parameters)
            .iter()
            .filter(|param| {
                width_param_name.as_deref() != Some(param.name.as_str(self.context.syntax))
            })
            .cloned()
            .collect();
        let domain_arguments = self
            .context
            .syntax
            .type_references
            .type_reference_handles(cast.semantic_domain_arguments);
        for (param, &arg_ref) in type_parameters.iter().zip(domain_arguments.iter()) {
            if let syntax_trees::types::TypeReferenceNode::ConstExpression(expr_handle) =
                self.context.syntax.type_references.type_reference(arg_ref)
                && let ExpressionNode::Integer(literal) =
                    self.context.syntax.expressions.expression(*expr_handle)
                && let Some(bignum_val) = literal.value_bignum()
            {
                let declared_integer_type = match param.kind {
                    syntax_trees::item::TypeParameterKind::Const { type_reference } => self
                        .context
                        .type_reference_type(type_reference)
                        .and_then(|ty| self.context.integer_type(ty)),
                    _ => None,
                };
                let integer_type = declared_integer_type.unwrap_or_else(|| match scalar_type {
                    ScalarType::Integer(int_type) => int_type,
                    _ => IntegerType::new(IntegerSign::Unsigned, 64).expect("u64"),
                });
                if let Ok(term) = ScalarTerm::integer_literal(integer_type, bignum_val) {
                    const_bindings.push((
                        std::sync::Arc::from(param.name.as_str(self.context.syntax)),
                        term,
                        ScalarType::Integer(integer_type),
                    ));
                }
            }
        }
        let clauses = super::super::contracts::lower_domain_entry_clauses(
            &self.context,
            self.machine_id,
            self.spec_type_args,
            domain_def,
            scalar_type,
            const_bindings,
        )?;
        Ok((!clauses.is_empty()).then_some(clauses))
    }

    pub(in super::super) fn coerce_literal_expression(
        &mut self,
        handle: ExpressionHandle,
        expr: &mut Expression,
        target_type: ValueType,
    ) {
        match (
            self.context.syntax.expressions.expression(handle),
            target_type,
        ) {
            (
                ExpressionNode::Integer(literal),
                ValueType::Scalar(scalar @ ScalarType::Integer(_), qual),
            ) => {
                let coerced_kind =
                    if let Some(coerced) = integer_value_from_literal(literal, target_type) {
                        Some(ExpressionKind::Integer(coerced))
                    } else if let Some(big) = literal.value_bignum()
                        && scalar
                            .as_integer()
                            .is_some_and(|int_type| int_type.admits_big(&big))
                    {
                        Some(ExpressionKind::WideInteger(std::sync::Arc::new(big)))
                    } else {
                        None
                    };
                if let Some(coerced_kind) = coerced_kind {
                    if qual.is_none() {
                        expr.kind = coerced_kind;
                        expr.result = Some(target_type);
                    } else {
                        let source = expr.source;
                        expr.kind = ExpressionKind::Requalify(std::sync::Arc::new(
                            Expression::new(coerced_kind, Some(ValueType::plain(scalar)), source),
                        ));
                        expr.result = Some(target_type);
                    }
                }
            }
            (
                ExpressionNode::Integer(literal),
                ValueType::Scalar(ScalarType::IeeeFloat(fmt), _),
            ) if literal.landing().is_none() => {
                if let Some(ieee) = float_value_from_integer_literal(literal, fmt) {
                    expr.kind = ExpressionKind::Float(ieee);
                    expr.result = Some(ValueType::plain(ScalarType::IeeeFloat(fmt)));
                }
            }
            (ExpressionNode::Float(spelling), ValueType::Scalar(ScalarType::IeeeFloat(fmt), _)) => {
                if let Some(literal) = spelling.literal(self.context.syntax)
                    && literal.landing().is_none()
                {
                    let (_, ieee) = super::super::context::float_constant(
                        &literal,
                        Some(ScalarType::IeeeFloat(fmt)),
                    );
                    expr.kind = ExpressionKind::Float(ieee);
                    expr.result = Some(target_type);
                }
            }
            (
                ExpressionNode::StructLiteral(_) | ExpressionNode::Name { .. },
                ValueType::Record(dst_rec, _, _),
            ) => {
                if let ExpressionKind::Record {
                    mutable_omission,
                    fields,
                    ..
                } = &expr.kind
                    && let Some(ValueType::Record(src_rec, _, _)) = expr.result
                    && src_rec != dst_rec
                    && let (Some(src_record), Some(dst_record)) = (
                        self.context.records.get(src_rec),
                        self.context.records.get(dst_rec),
                    )
                    && self.context.specializes_literal(src_rec, dst_rec)
                    && src_record.fields().len() == dst_record.fields().len()
                    && (dst_record.fields().len() == fields.len() || mutable_omission.is_some())
                    && fields.iter().all(|(field_index, field_expr)| {
                        dst_record
                            .fields()
                            .get(*field_index)
                            .is_some_and(|dst_field| {
                                field_expr.result == Some(dst_field.value_type)
                            })
                    })
                {
                    expr.result = Some(target_type);
                } else if let ExpressionKind::Case {
                    mutable_omission,
                    case,
                    fields,
                    ..
                } = &expr.kind
                    && let Some(ValueType::Record(src_rec, _, _)) = expr.result
                    && src_rec != dst_rec
                    && let (Some(src_record), Some(dst_record)) = (
                        self.context.records.get(src_rec),
                        self.context.records.get(dst_rec),
                    )
                    && self.context.specializes_literal(src_rec, dst_rec)
                    && src_record.cases().len() == dst_record.cases().len()
                    && let Some(dst_case) = dst_record.cases().get(*case)
                    && (dst_case.fields.len() == fields.len() || mutable_omission.is_some())
                    && fields.iter().all(|(field_index, field_expr)| {
                        dst_case.fields.get(*field_index).is_some_and(|dst_field| {
                            field_expr.result == Some(dst_field.value_type)
                        })
                    })
                {
                    expr.result = Some(target_type);
                }
            }
            (ExpressionNode::String(bytes), ValueType::Record(record_id, _, regions)) => {
                if self
                    .context
                    .records
                    .get(record_id)
                    .is_some_and(|rec| matches!(rec.shape, StorageShape::FixedArray { .. }))
                {
                    let u8_int = IntegerType::new(IntegerSign::Unsigned, 8).expect("u8");
                    let u8_val_ty = ValueType::plain(ScalarType::Integer(u8_int));
                    let source = expr.source;
                    let elements = bytes
                        .iter()
                        .map(|&byte| {
                            Expression::new(
                                ExpressionKind::Integer(IntegerValue::Unsigned(u128::from(byte))),
                                Some(u8_val_ty),
                                source,
                            )
                        })
                        .collect();
                    expr.kind = ExpressionKind::Array { elements };
                    // An array literal lowers to `EstablishScalarArray`, which never
                    // declares whole-array domains; any domain addition belongs on an
                    // enclosing `Establish` / `Requalify` cast edge.
                    expr.result = Some(ValueType::Record(
                        record_id,
                        crate::body::Qualification::NONE,
                        regions,
                    ));
                }
            }
            (
                ExpressionNode::ArrayLiteral(elements_span),
                ValueType::Record(record_id, _, regions),
            ) => {
                let element_target_type =
                    self.context
                        .records
                        .get(record_id)
                        .and_then(|record| match record.shape {
                            StorageShape::FixedArray {
                                element,
                                qualification,
                                ..
                            } => self.context.records.get(element).map(|elem_rec| {
                                match elem_rec.shape {
                                    StorageShape::PrimitiveScalar {
                                        scalar_type,
                                        qualification: elem_qual,
                                    } => {
                                        let effective = crate::body::Qualification {
                                            secrecy: qualification.secrecy.join(elem_qual.secrecy),
                                            policy: qualification.policy.or(elem_qual.policy),
                                            domains: if qualification.domains.is_empty() {
                                                elem_qual.domains
                                            } else {
                                                qualification.domains
                                            },
                                        };
                                        ValueType::Scalar(scalar_type, effective)
                                    }
                                    _ => ValueType::Record(
                                        element,
                                        qualification,
                                        crate::body::Regions::NONE,
                                    ),
                                }
                            }),
                            _ => None,
                        });
                if let ExpressionKind::Array { elements } = &mut expr.kind {
                    if let Some(elem_target) = element_target_type {
                        let handles = self
                            .context
                            .syntax
                            .expressions
                            .expression_handles(*elements_span);
                        crate::body::expressions::mutate_arc_slice(elements, |elements| {
                            for (&elem_handle, elem_expr) in handles.iter().zip(elements.iter_mut())
                            {
                                if elem_expr.result != Some(elem_target) {
                                    self.coerce_literal_expression(
                                        elem_handle,
                                        elem_expr,
                                        elem_target,
                                    );
                                }
                            }
                        });
                    }
                    expr.result = Some(ValueType::Record(
                        record_id,
                        crate::body::Qualification::NONE,
                        regions,
                    ));
                }
            }
            (ExpressionNode::Cast(cast_handle), _) => {
                let cast = self.context.syntax.expressions.cast(*cast_handle);
                let target_is_reference = matches!(
                    target_type,
                    ValueType::Record(record, _, _)
                        if matches!(
                            self.context.records.get(record).map(|row| &row.shape),
                            Some(StorageShape::Reference { .. })
                        )
                );
                let expression_is_reference = matches!(
                    expr.result,
                    Some(ValueType::Record(record, _, _))
                        if matches!(
                            self.context.records.get(record).map(|row| &row.shape),
                            Some(StorageShape::Reference { .. })
                        )
                );
                if expression_is_reference && !target_is_reference {
                    return;
                }
                let value_handle = cast.value;
                match &mut expr.kind {
                    ExpressionKind::Requalify(inner) => {
                        let existing_qualified = expr
                            .result
                            .is_some_and(|result| !result.qualification().is_none());
                        let inner_target = match (target_type, inner.result) {
                            (ValueType::Scalar(scalar, _), _) => ValueType::plain(scalar),
                            (
                                ValueType::Record(record, _, regions),
                                Some(ValueType::Record(_, inner_qual, _)),
                            ) => ValueType::Record(record, inner_qual, regions),
                            (other, _) => other,
                        };
                        if inner.result != Some(inner_target) {
                            self.coerce_literal_expression(
                                value_handle,
                                std::sync::Arc::make_mut(inner),
                                inner_target,
                            );
                        }
                        if let Some(target_scalar) = target_type.scalar()
                            && inner.result.and_then(ValueType::scalar) == Some(target_scalar)
                            && (!existing_qualified
                                || expr.result.map(ValueType::qualification)
                                    == Some(target_type.qualification()))
                        {
                            expr.result = Some(target_type);
                        }
                    }
                    ExpressionKind::Establish {
                        operand: inner,
                        clauses,
                        ..
                    } => {
                        let old_scalar = inner.result.and_then(ValueType::scalar);
                        let existing_qualified = expr
                            .result
                            .is_some_and(|result| !result.qualification().is_none());
                        // Keep an unqualified cast operand unqualified so `requalify`
                        // sees the domain transition and emits its
                        // `StructuralQualificationChange`, while preserving any
                        // qualification already produced by a chained inner cast.
                        let inner_target = match (target_type, inner.result) {
                            (ValueType::Scalar(scalar, _), _) => ValueType::plain(scalar),
                            (
                                ValueType::Record(record, _, regions),
                                Some(ValueType::Record(_, inner_qual, _)),
                            ) if !inner_qual.is_none() => {
                                ValueType::Record(record, inner_qual, regions)
                            }
                            (ValueType::Record(record, _, regions), _) => {
                                ValueType::Record(record, crate::body::Qualification::NONE, regions)
                            }
                        };
                        if inner.result != Some(inner_target) {
                            self.coerce_literal_expression(
                                value_handle,
                                std::sync::Arc::make_mut(inner),
                                inner_target,
                            );
                        }
                        let qualification_matches = !existing_qualified
                            || expr.result.map(ValueType::qualification)
                                == Some(target_type.qualification());
                        if inner.result == Some(inner_target) && qualification_matches {
                            expr.result = Some(target_type);
                            let selected = self
                                .context
                                .dense_index
                                .expression_slot(handle)
                                .and_then(|slot| self.context.typed.carrier_domain(slot))
                                .or_else(|| {
                                    self.context
                                        .effective_expression_symbol(self.active_spec, handle)
                                        .map(symbol_resolved_trees::side_table::SymbolId::raw)
                                })
                                .and_then(|symbol| self.context.item_for_symbol(symbol))
                                .and_then(|item| match self.context.syntax.items.item(item) {
                                    syntax_trees::item::Item::Domain(domain) => Some(domain),
                                    _ => None,
                                });
                            if let Some(new_scalar) = target_type.scalar()
                                && old_scalar != Some(new_scalar)
                                && let Ok(Some(relowered)) = self
                                    .lower_domain_entry_clauses_for_cast(cast, new_scalar, selected)
                            {
                                *clauses = std::sync::Arc::from(relowered);
                            }
                        }
                    }
                    _ => {
                        self.coerce_literal_expression(value_handle, expr, target_type);
                    }
                }
            }
            (ExpressionNode::Unary(unary), ValueType::Scalar(ScalarType::Integer(_), _)) => {
                let inner_handle = unary.operand;
                match &mut expr.kind {
                    ExpressionKind::BitwiseNot(operand) => {
                        if operand.result != Some(target_type) {
                            self.coerce_literal_expression(
                                inner_handle,
                                std::sync::Arc::make_mut(operand),
                                target_type,
                            );
                        }
                        if operand.result == Some(target_type) {
                            expr.result = Some(target_type);
                        }
                    }
                    ExpressionKind::Strict { left, right, .. } => {
                        // Unary `-x` lowers as `0 - x`.
                        if let ExpressionKind::Integer(_) = left.kind
                            && let ValueType::Scalar(ScalarType::Integer(int_ty), _) = target_type
                        {
                            let zero = match int_ty.sign() {
                                IntegerSign::Signed => IntegerValue::Signed(0),
                                IntegerSign::Unsigned => IntegerValue::Unsigned(0),
                            };
                            let left = std::sync::Arc::make_mut(left);
                            left.kind = ExpressionKind::Integer(zero);
                            left.result = Some(target_type);
                        }
                        if right.result != Some(target_type) {
                            self.coerce_literal_expression(
                                inner_handle,
                                std::sync::Arc::make_mut(right),
                                target_type,
                            );
                        }
                        if left.result == Some(target_type) && right.result == Some(target_type) {
                            expr.result = Some(target_type);
                        }
                    }
                    ExpressionKind::CpuSupports(_)
                    | ExpressionKind::Atomic(_)
                    | ExpressionKind::RegisterAccess { .. }
                    | ExpressionKind::DescriptorControl(_)
                    | ExpressionKind::TheoremApplication { .. }
                    | ExpressionKind::SavedSubject(_)
                    | ExpressionKind::TestMembership { .. }
                    | ExpressionKind::Integer(_)
                    | ExpressionKind::WideInteger(_)
                    | ExpressionKind::Float(_)
                    | ExpressionKind::Boolean(_)
                    | ExpressionKind::Zero
                    | ExpressionKind::MachineValue { .. }
                    | ExpressionKind::ByteLiteral(_)
                    | ExpressionKind::StorageLocation { .. }
                    | ExpressionKind::CollectionMeasure { .. }
                    | ExpressionKind::PackedInteger { .. }
                    | ExpressionKind::ByteSequencePredicate { .. }
                    | ExpressionKind::ScalarApplication { .. }
                    | ExpressionKind::ByteElement { .. }
                    | ExpressionKind::ByteWordLoad { .. }
                    | ExpressionKind::CpuHint { .. }
                    | ExpressionKind::ByteWordStore { .. }
                    | ExpressionKind::CollectionSubslice { .. }
                    | ExpressionKind::CollectionFixedArray { .. }
                    | ExpressionKind::CollectionView { .. }
                    | ExpressionKind::Array { .. }
                    | ExpressionKind::Index { .. }
                    | ExpressionKind::Slot(_)
                    | ExpressionKind::OwnedTemporary { .. }
                    | ExpressionKind::Record { .. }
                    | ExpressionKind::Field { .. }
                    | ExpressionKind::Case { .. }
                    | ExpressionKind::Payload { .. }
                    | ExpressionKind::IsCase { .. }
                    | ExpressionKind::Match { .. }
                    | ExpressionKind::Block { .. }
                    | ExpressionKind::Not(_)
                    | ExpressionKind::IntegerBitOp { .. }
                    | ExpressionKind::Cast(_)
                    | ExpressionKind::Requalify(_)
                    | ExpressionKind::ScalarSelect { .. }
                    | ExpressionKind::ScalarClassify(_)
                    | ExpressionKind::ScalarDeclassify { .. }
                    | ExpressionKind::ReclassifyStorage(_)
                    | ExpressionKind::Establish { .. }
                    | ExpressionKind::RequireValueIndices { .. }
                    | ExpressionKind::ShortCircuit { .. }
                    | ExpressionKind::Borrow { .. }
                    | ExpressionKind::EstablishAccessReference { .. }
                    | ExpressionKind::Referent(_)
                    | ExpressionKind::NativeBorrow { .. }
                    | ExpressionKind::EstablishActivationClaim { .. }
                    | ExpressionKind::ReleaseActivationClaim { .. }
                    | ExpressionKind::NativeCodeLayout { .. }
                    | ExpressionKind::MachineAddress { .. }
                    | ExpressionKind::Call { .. } => {}
                }
            }
            (ExpressionNode::Binary(binary), ValueType::Scalar(ScalarType::Integer(_), _)) => {
                let left_handle = binary.left;
                let right_handle = binary.right;
                let is_shift = matches!(
                    binary.operator,
                    BinaryOperator::ShiftLeft | BinaryOperator::ShiftRight
                );
                if let ExpressionKind::Strict { left, right, .. } = &mut expr.kind {
                    if left.result != Some(target_type) {
                        self.coerce_literal_expression(
                            left_handle,
                            std::sync::Arc::make_mut(left),
                            target_type,
                        );
                    }
                    if !is_shift && right.result != Some(target_type) {
                        self.coerce_literal_expression(
                            right_handle,
                            std::sync::Arc::make_mut(right),
                            target_type,
                        );
                    }
                    if left.result == Some(target_type)
                        && (is_shift || right.result == Some(target_type))
                    {
                        expr.result = Some(target_type);
                    }
                }
            }
            (ExpressionNode::Call(_), _) => {
                if let ExpressionKind::Call {
                    callee: CallTarget::Boundary { boundary, .. },
                    ..
                } = &mut expr.kind
                    && expr.result != Some(target_type)
                    && expr
                        .result
                        .and_then(|ty| ty.qualified(crate::body::Qualification::NONE))
                        == target_type.qualified(crate::body::Qualification::NONE)
                    && let Some(rebound) = self
                        .context
                        .rebind_boundary_overload(*boundary, target_type)
                {
                    *boundary = rebound;
                    expr.result = Some(target_type);
                }
            }
            (ExpressionNode::Borrow(borrow), _) => {
                let target_is_reference = matches!(
                    target_type,
                    ValueType::Record(record, _, _)
                        if matches!(
                            self.context.records.get(record).map(|row| &row.shape),
                            Some(StorageShape::Reference { .. })
                        )
                );
                let expression_is_reference = matches!(
                    expr.result,
                    Some(ValueType::Record(record, _, _))
                        if matches!(
                            self.context.records.get(record).map(|row| &row.shape),
                            Some(StorageShape::Reference { .. })
                        )
                );
                if expression_is_reference && !target_is_reference {
                    return;
                }
                if let ExpressionKind::Borrow { place, home, .. } = &mut expr.kind {
                    let target_handle = borrow.target;
                    let place = std::sync::Arc::make_mut(place);
                    match &mut place.kind {
                        ExpressionKind::OwnedTemporary {
                            value, scalar_home, ..
                        } => {
                            if value.result != Some(target_type) {
                                self.coerce_literal_expression(
                                    target_handle,
                                    std::sync::Arc::make_mut(value),
                                    target_type,
                                );
                            }
                            if value.result == Some(target_type) {
                                *scalar_home = match target_type {
                                    ValueType::Scalar(scalar, qual) => Some(
                                        self.context.intern_scalar_element_record(scalar, qual),
                                    ),
                                    _ => None,
                                };
                                place.result = Some(target_type);
                                expr.result = Some(target_type);
                            }
                        }
                        _ => {
                            if place.result != Some(target_type) {
                                self.coerce_literal_expression(target_handle, place, target_type);
                            }
                            if place.result == Some(target_type) {
                                if matches!(place.kind, ExpressionKind::Slot(_))
                                    && let ValueType::Scalar(scalar, qualification) = target_type
                                {
                                    if qualification.policy.is_some() {
                                        self.context
                                            .intern_scalar_element_record(scalar, qualification);
                                    }
                                    *home = Some(
                                        self.context.scalar_home_identity(scalar, qualification),
                                    );
                                }
                                expr.result = Some(target_type);
                            }
                        }
                    }
                }
            }
            (
                ExpressionNode::Match(..)
                | ExpressionNode::Block(..)
                | ExpressionNode::SavedSubject(..)
                | ExpressionNode::ArrayLiteral(..)
                | ExpressionNode::Atomic(..)
                | ExpressionNode::Binary(..)
                | ExpressionNode::Boolean(..)
                | ExpressionNode::Float(..)
                | ExpressionNode::UndeterminedNaN(..)
                | ExpressionNode::Indexed(..)
                | ExpressionNode::Integer(..)
                | ExpressionNode::Membership(..)
                | ExpressionNode::Member(..)
                | ExpressionNode::Name { .. }
                | ExpressionNode::Range(..)
                | ExpressionNode::RequirementBinding(..)
                | ExpressionNode::StructLiteral(..)
                | ExpressionNode::String(..)
                | ExpressionNode::Unary(..)
                | ExpressionNode::TypeExpression(..)
                | ExpressionNode::ZeroValue(..),
                _,
            ) => {}
        }
    }

    /// The host only reads the activation identity. Check the source receiver
    /// before adapting it to the shared preparation boundary.
    pub(in super::super) fn selection_receiver(
        &mut self,
        handle: ExpressionHandle,
    ) -> Checked<Expression> {
        use chi_internal::{borrowed_access, require_access};
        let receiver = self.lower_expression(handle)?;
        let mut current = &receiver;
        let mut at_receiver = true;
        loop {
            let access = match current.result {
                Some(ValueType::Record(record, ..)) => {
                    match self.context.records.get(record).map(|row| &row.shape) {
                        Some(StorageShape::Reference { access, .. }) => Some(*access),
                        _ => None,
                    }
                }
                _ => None,
            }
            .or_else(|| match current.kind {
                ExpressionKind::Slot(slot) => self.scope.borrowed_access(slot).map(borrowed_access),
                ExpressionKind::Borrow { access, .. } => Some(borrowed_access(access)),
                _ => None,
            });
            if let Some(access) = access {
                require_access(
                    self.machine_id,
                    receiver.source,
                    access,
                    terminal_psi::StructuralAccess::MutableBorrow,
                )?;
            } else if at_receiver {
                return Err(crate::reject(
                    self.machine_id,
                    receiver.source,
                    "Build selection requires a mutable reference to the current activation",
                ));
            }
            at_receiver = false;
            current = match &current.kind {
                ExpressionKind::Referent(base)
                | ExpressionKind::Borrow { place: base, .. }
                | ExpressionKind::Field { base, .. }
                | ExpressionKind::Index { base, .. }
                | ExpressionKind::Payload { base, .. } => base,
                _ => break,
            };
        }
        Ok(receiver)
    }

    pub(in super::super) fn adapt_call_argument(
        &mut self,
        handle: ExpressionHandle,
        mut argument: Expression,
        position: usize,
        signature: Option<&(
            std::sync::Arc<[ValueType]>,
            Vec<(usize, language_core::ReferenceAccess)>,
        )>,
    ) -> Checked<Expression> {
        // Indexing needs the original place beneath a byte-domain removal.
        // A call lends that place directly, so express the removal on its
        // reference descriptor before capturing the argument.
        if let ExpressionKind::Borrow {
            access,
            place,
            window: None,
            ..
        } = &argument.kind
            && let Some(backing @ ValueType::Record(carrier, before, _)) = place.result
            && let Some(result @ ValueType::Record(target, after, _)) = argument.result
            && carrier == target
            && before.domains != after.domains
            && after.domains.is_subset_of(&before.domains)
            && matches!(
                self.context.syntax.expressions.expression(handle),
                ExpressionNode::Cast(_)
            )
            && matches!(
                access,
                language_core::ReferenceAccess::Shared | language_core::ReferenceAccess::Mutable
            )
        {
            let access = *access;
            let source = argument.source;
            argument.result = Some(backing);
            argument = self.requalify_borrow(argument, access, Some(result), source)?;
        }
        Ok(self.adapt_parameter(handle, argument, position, signature))
    }

    fn adapt_parameter(
        &mut self,
        argument_handle: ExpressionHandle,
        mut arg_expr: Expression,
        position: usize,
        callee_sig_info: Option<&(
            std::sync::Arc<[ValueType]>,
            Vec<(usize, language_core::ReferenceAccess)>,
        )>,
    ) -> Expression {
        if let Some((params, borrowed)) = callee_sig_info {
            if let Some(&expected_ty) = params.get(position)
                && arg_expr.result != Some(expected_ty)
            {
                self.coerce_literal_expression(argument_handle, &mut arg_expr, expected_ty);
            }
            let is_reinterpreting_borrow = match &arg_expr.kind {
                ExpressionKind::Borrow { place, window, .. } => {
                    matches!(
                        arg_expr.result,
                        Some(ValueType::Record(rec_id, _, _))
                            if matches!(
                                self.context.records.get(rec_id).map(|rec| &rec.shape),
                                Some(StorageShape::Reference { .. })
                            )
                    ) && (window.is_some()
                        || params
                            .get(position)
                            .is_some_and(|expected| place.result != Some(*expected)))
                }
                _ => false,
            };
            if let Some(access) = borrowed
                .iter()
                .find_map(|&(borrowed_index, borrowed_access)| {
                    (borrowed_index == position).then_some(borrowed_access)
                })
                && (!matches!(arg_expr.kind, ExpressionKind::Borrow { .. })
                    || is_reinterpreting_borrow)
            {
                let argument_source = arg_expr.source;
                let is_ref_descriptor = matches!(
                    arg_expr.result,
                    Some(ValueType::Record(rec_id, _, _))
                        if matches!(
                            self.context.records.get(rec_id).map(|rec| &rec.shape),
                            Some(StorageShape::Reference { .. })
                        )
                );
                // A borrowed parameter already denotes the outer loan.
                // Forward its storage without opening an inner descriptor.
                let forwards_parameter = matches!(arg_expr.kind, ExpressionKind::Slot(slot)
                    if self.scope.is_borrowed(slot) && params.get(position).copied() == arg_expr.result);
                let place_expression = if is_ref_descriptor && !forwards_parameter {
                    let referent_ty = params.get(position).copied().or(arg_expr.result);
                    Expression::new(
                        ExpressionKind::Referent(std::sync::Arc::new(arg_expr)),
                        referent_ty,
                        argument_source,
                    )
                } else {
                    arg_expr
                };
                let argument_result = place_expression.result;
                let home = if matches!(place_expression.kind, ExpressionKind::Slot(_))
                    && let Some(ValueType::Scalar(scalar, qualification)) = argument_result
                {
                    Some(self.context.scalar_home_identity(scalar, qualification))
                } else {
                    None
                };
                return Expression::new(
                    ExpressionKind::Borrow {
                        access,
                        place: std::sync::Arc::new(place_expression),
                        home,
                        window: None,
                    },
                    argument_result,
                    argument_source,
                );
            }
            return arg_expr;
        }
        // Fallback for dynamic `CallTarget::Selected` where the callee signature is not
        // directly available in `signatures`/`boundaries`.
        if let ExpressionKind::Slot(slot) = arg_expr.kind
            && let Some(access) = self.scope.borrowed_access(slot)
        {
            let argument_result = arg_expr.result;
            let argument_source = arg_expr.source;
            let home = match argument_result {
                Some(ValueType::Scalar(scalar, qualification)) => {
                    Some(self.context.scalar_home_identity(scalar, qualification))
                }
                _ => None,
            };
            return Expression::new(
                ExpressionKind::Borrow {
                    access,
                    place: std::sync::Arc::new(arg_expr),
                    home,
                    window: None,
                },
                argument_result,
                argument_source,
            );
        }
        arg_expr
    }

    pub(super) fn check_record_field_lifetime(
        &self,
        record_id: semantic_vocabulary::StructuralTypeId,
        destination: syntax_trees::types::TypeReferenceHandle,
        field_name: &str,
        value: &Expression,
    ) -> Checked<()> {
        if !destination.is_valid() {
            return Ok(());
        }
        let syntax = self.context.syntax;
        let Some(machine_decl) = self.context.machine_decl(self.source) else {
            return Ok(());
        };
        if machine_decl.lifetime_parameters.len() < 2 {
            return Ok(());
        }
        let Some(supplied_slot) = (match &value.kind {
            ExpressionKind::Slot(slot) => Some(*slot),
            ExpressionKind::Borrow { place, .. } => match place.kind {
                ExpressionKind::Slot(slot) => Some(slot),
                _ => None,
            },
            _ => None,
        }) else {
            return Ok(());
        };
        let Some(actual_life) = self.scope.slot_lifetime(supplied_slot) else {
            return Ok(());
        };
        let is_machine_lifetime = |candidate: &str| {
            machine_decl
                .lifetime_parameters
                .iter()
                .any(|param| param.as_str(syntax) == candidate)
        };
        if !is_machine_lifetime(actual_life) {
            return Ok(());
        }
        let Some(owner_item) = self
            .context
            .record_metadata_for(record_id)
            .and_then(|metadata| metadata.owner)
            .and_then(|symbol| self.context.item_for_symbol(symbol))
        else {
            return Ok(());
        };
        let syntax_trees::item::Item::Data(data_def) = syntax.items.item(owner_item) else {
            return Ok(());
        };
        if data_def.lifetime_parameters.is_empty() {
            return Ok(());
        }
        let dest_lifetimes: Vec<&str> = match syntax.type_references.type_reference(destination) {
            syntax_trees::types::TypeReferenceNode::Generic {
                lifetime_arguments, ..
            } => lifetime_arguments
                .iter()
                .map(|ident| ident.as_str(syntax))
                .collect(),
            syntax_trees::types::TypeReferenceNode::StaticSelection(selection)
            | syntax_trees::types::TypeReferenceNode::ConstructorCarrier(selection) => selection
                .application
                .as_ref()
                .map(|app| {
                    app.lifetime_arguments
                        .iter()
                        .map(|ident| ident.as_str(syntax))
                        .collect()
                })
                .unwrap_or_default(),
            syntax_trees::types::TypeReferenceNode::Reference { .. }
            | syntax_trees::types::TypeReferenceNode::Constrained { .. }
            | syntax_trees::types::TypeReferenceNode::FixedArray { .. }
            | syntax_trees::types::TypeReferenceNode::Slice { .. }
            | syntax_trees::types::TypeReferenceNode::Callable { .. }
            | syntax_trees::types::TypeReferenceNode::ConstExpression(_)
            | syntax_trees::types::TypeReferenceNode::Named(_)
            | syntax_trees::types::TypeReferenceNode::SomeOpening(_)
            | syntax_trees::types::TypeReferenceNode::Unit => return Ok(()),
        };
        if dest_lifetimes.len() != data_def.lifetime_parameters.len() {
            return Ok(());
        }
        let declared_field_life =
            syntax
                .items
                .data_members(data_def.members)
                .iter()
                .find_map(|member| {
                    let syntax_trees::item::DataMember::Field(field) = member else {
                        return None;
                    };
                    (field.name.as_str(syntax) == field_name)
                        .then(|| reference_lifetime_name(syntax, field.type_reference))
                        .flatten()
                });
        let Some(declared_field_life) = declared_field_life else {
            return Ok(());
        };
        let Some(expected_life) = data_def
            .lifetime_parameters
            .iter()
            .position(|param| param.as_str(syntax) == declared_field_life)
            .and_then(|index| dest_lifetimes.get(index).copied())
        else {
            return Ok(());
        };
        if is_machine_lifetime(expected_life) && actual_life != expected_life {
            return Err(crate::reject(
                self.machine_id,
                value.source,
                format!(
                    "this view is of the region of another lifetime of the machine than the field it initializes names: nothing relates two lifetimes of one machine while reading the body of `{}`",
                    self.names.machine,
                ),
            ));
        }
        Ok(())
    }

    pub(super) fn check_implementation_regions(
        &self,
        expression: &Expression,
        expected: &[std::sync::Arc<str>],
    ) -> Checked<()> {
        if matches!(expression.kind, ExpressionKind::Record { .. }) {
            // A fresh constructor takes its regions from the destination type.
            return Ok(());
        }
        let supplied = self.forwarded_regions(expression, Some(expected))?;
        if supplied != expected {
            return Err(crate::reject(
                self.machine_id,
                expression.source,
                "an implementation argument must retain its captured region",
            ));
        }
        Ok(())
    }

    pub(super) fn forwarded_regions(
        &self,
        expression: &Expression,
        destination: Option<&[std::sync::Arc<str>]>,
    ) -> Checked<Vec<std::sync::Arc<str>>> {
        let unavailable = || {
            Unserved::Call("unresolved implementation region binding").at_machine(self.machine_id)
        };
        match &expression.kind {
            ExpressionKind::Slot(slot) => self
                .scope
                .implementation_regions
                .iter()
                .find(|(position, _)| position == slot)
                .map(|(_, regions)| regions.clone())
                .ok_or_else(unavailable),
            ExpressionKind::Call {
                callee: CallTarget::Machine(target),
                arguments,
                ..
            } => {
                let plan = self.context.machine_plan(*target).ok_or_else(unavailable)?;
                let declaration = self
                    .context
                    .machine_decl(plan.source)
                    .ok_or_else(unavailable)?;
                let items = &self.context.syntax.items;
                let state = items.state(
                    *items
                        .state_handles(declaration.states)
                        .get(plan.state_index)
                        .ok_or_else(unavailable)?,
                );
                let mut result = self.context.implementation_regions(state.return_type);
                if result.is_empty() {
                    return Err(unavailable());
                }
                // Bind in the callee's namespace. The caller can have an unrelated
                // lifetime with the very same spelling as the callee's binder.
                let mut bindings = Vec::new();
                for (&parameter, argument) in items
                    .state_parameters(state.parameters)
                    .iter()
                    .zip(arguments.iter())
                {
                    let formal = self
                        .context
                        .implementation_regions(items.state_parameter(parameter).type_reference);
                    if formal.is_empty() {
                        continue;
                    }
                    let actual = self.forwarded_regions(argument, None)?;
                    if formal.len() != actual.len() {
                        return Err(unavailable());
                    }
                    for (binder, region) in formal.into_iter().zip(actual) {
                        if bindings
                            .iter()
                            .any(|(name, bound)| name == &binder && bound != &region)
                        {
                            return Err(crate::reject(
                                self.machine_id,
                                expression.source,
                                "inconsistent implementation region arguments",
                            ));
                        }
                        bindings.push((binder, region));
                    }
                }
                for (position, region) in result.iter_mut().enumerate() {
                    if let Some((_, actual)) = bindings.iter().find(|(binder, _)| binder == region)
                    {
                        if let Some(required) =
                            destination.and_then(|regions| regions.get(position))
                            && actual != required
                        {
                            return Err(crate::reject(
                                self.machine_id,
                                expression.source,
                                format!(
                                    "an implementation argument must retain its captured region: this call needs `{}`'s lifetime `'{}` to be both `'{}` and `'{}` (distinct lifetimes)",
                                    declaration.name.as_str(self.context.syntax),
                                    region,
                                    required,
                                    actual
                                ),
                            ));
                        }
                        *region = actual.clone();
                    } else {
                        // An output-only binder is caller-chosen. The callee's
                        // body must still prove its result for that binder.
                        let chosen = destination
                            .and_then(|regions| regions.get(position))
                            .ok_or_else(unavailable)?;
                        bindings.push((region.clone(), chosen.clone()));
                        *region = chosen.clone();
                    }
                }
                Ok(result)
            }
            _ => Err(unavailable()),
        }
    }

    pub(super) fn wrap_returned_reference(&mut self, mut expr: Expression) -> Expression {
        match &mut expr.kind {
            ExpressionKind::Match { arms, default, .. } => {
                crate::body::expressions::mutate_arc_slice(arms, |arms| {
                    for (_, arm_expression) in arms.iter_mut() {
                        let placeholder = Expression::new(
                            ExpressionKind::Boolean(false),
                            None,
                            arm_expression.source,
                        );
                        let taken = std::mem::replace(arm_expression, placeholder);
                        *arm_expression = self.wrap_returned_reference(taken);
                    }
                });
                if let Some(default_expr) = default.take() {
                    *default = Some(std::sync::Arc::new(
                        self.wrap_returned_reference(std::sync::Arc::unwrap_or_clone(default_expr)),
                    ));
                }
                if self.return_reference_access.is_some()
                    && let Some(ret_ty) = self.result_type
                {
                    expr.result = Some(ret_ty);
                }
                return expr;
            }
            ExpressionKind::Block {
                value: Some(tail), ..
            } => {
                let placeholder =
                    Expression::new(ExpressionKind::Boolean(false), None, tail.source);
                let taken = std::mem::replace(std::sync::Arc::make_mut(tail), placeholder);
                *std::sync::Arc::make_mut(tail) = self.wrap_returned_reference(taken);
                if self.return_reference_access.is_some()
                    && let Some(ret_ty) = self.result_type
                {
                    expr.result = Some(ret_ty);
                }
                return expr;
            }
            ExpressionKind::CpuSupports(_)
            | ExpressionKind::Atomic(_)
            | ExpressionKind::RegisterAccess { .. }
            | ExpressionKind::DescriptorControl(_)
            | ExpressionKind::TheoremApplication { .. }
            | ExpressionKind::SavedSubject(_)
            | ExpressionKind::TestMembership { .. }
            | ExpressionKind::Integer(_)
            | ExpressionKind::WideInteger(_)
            | ExpressionKind::Float(_)
            | ExpressionKind::Boolean(_)
            | ExpressionKind::Zero
            | ExpressionKind::MachineValue { .. }
            | ExpressionKind::ByteLiteral(_)
            | ExpressionKind::StorageLocation { .. }
            | ExpressionKind::CollectionMeasure { .. }
            | ExpressionKind::PackedInteger { .. }
            | ExpressionKind::ByteSequencePredicate { .. }
            | ExpressionKind::ScalarApplication { .. }
            | ExpressionKind::ByteElement { .. }
            | ExpressionKind::ByteWordLoad { .. }
            | ExpressionKind::CpuHint { .. }
            | ExpressionKind::ByteWordStore { .. }
            | ExpressionKind::CollectionSubslice { .. }
            | ExpressionKind::CollectionFixedArray { .. }
            | ExpressionKind::CollectionView { .. }
            | ExpressionKind::Array { .. }
            | ExpressionKind::Index { .. }
            | ExpressionKind::Slot(_)
            | ExpressionKind::OwnedTemporary { .. }
            | ExpressionKind::Record { .. }
            | ExpressionKind::Field { .. }
            | ExpressionKind::Case { .. }
            | ExpressionKind::Payload { .. }
            | ExpressionKind::IsCase { .. }
            | ExpressionKind::Block { .. }
            | ExpressionKind::Strict { .. }
            | ExpressionKind::Not(_)
            | ExpressionKind::BitwiseNot(_)
            | ExpressionKind::IntegerBitOp { .. }
            | ExpressionKind::Cast(_)
            | ExpressionKind::Requalify(_)
            | ExpressionKind::ScalarSelect { .. }
            | ExpressionKind::ScalarClassify(_)
            | ExpressionKind::ScalarDeclassify { .. }
            | ExpressionKind::ReclassifyStorage(_)
            | ExpressionKind::Establish { .. }
            | ExpressionKind::RequireValueIndices { .. }
            | ExpressionKind::ShortCircuit { .. }
            | ExpressionKind::Borrow { .. }
            | ExpressionKind::EstablishAccessReference { .. }
            | ExpressionKind::Referent(_)
            | ExpressionKind::NativeBorrow { .. }
            | ExpressionKind::EstablishActivationClaim { .. }
            | ExpressionKind::ReleaseActivationClaim { .. }
            | ExpressionKind::NativeCodeLayout { .. }
            | ExpressionKind::MachineAddress { .. }
            | ExpressionKind::Call { .. } => {}
        }
        if let Some(access) = self.return_reference_access {
            let expected_structural_access = match access {
                language_core::ReferenceAccess::Shared => {
                    terminal_psi::StructuralAccess::SharedBorrow
                }
                language_core::ReferenceAccess::Mutable => {
                    terminal_psi::StructuralAccess::MutableBorrow
                }
                language_core::ReferenceAccess::WriteOnly => {
                    terminal_psi::StructuralAccess::WriteOnlyBorrow
                }
            };
            if let Some(ValueType::Record(record_id, _, _)) = expr.result
                && let Some(StorageShape::Reference {
                    access: expr_access,
                    ..
                }) = self.context.records.get(record_id).map(|rec| &rec.shape)
                && *expr_access == expected_structural_access
            {
                return expr;
            }
            if matches!(
                expr.kind,
                ExpressionKind::CollectionView { .. }
                    | ExpressionKind::CollectionSubslice { .. }
                    | ExpressionKind::CollectionFixedArray { .. }
                    | ExpressionKind::Call { .. }
            ) {
                return expr;
            }
            if matches!(expr.kind, ExpressionKind::Borrow { .. }) {
                if let Some(ret_ty) = self.result_type {
                    expr.result = Some(ret_ty);
                }
                return expr;
            }
            let expression_source = expr.source;
            let home = if matches!(expr.kind, ExpressionKind::Slot(_))
                && let Some(ValueType::Scalar(scalar, qualification)) = expr.result
            {
                Some(self.context.scalar_home_identity(scalar, qualification))
            } else {
                None
            };
            let ret_result = self.result_type.or(expr.result);
            return Expression::new(
                ExpressionKind::Borrow {
                    access,
                    place: std::sync::Arc::new(expr),
                    home,
                    window: None,
                },
                ret_result,
                expression_source,
            );
        }
        // When returning a borrowed slice (`@mutable [T]` / `@[T]`), unwrap a
        // call-argument `Borrow` wrapper around `CollectionView`/`CollectionSubslice`
        // so persistent return lowering locates the slice descriptor directly.
        let returns_slice_view = matches!(
            self.result_type,
            Some(ValueType::Record(rec_id, _, _))
                if matches!(
                    self.context.records.get(rec_id).map(|rec| &rec.shape),
                    Some(
                        StorageShape::ByteSequence(
                            terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
                        ) | StorageShape::ElementView { .. }
                    )
                )
        );
        if returns_slice_view
            && let Some(ValueType::Record(ref_rec_id, _, _)) = self.result_type
            && let ExpressionKind::Slot(slot) = expr.kind
            && self.scope.borrowed_access(slot) == Some(language_core::ReferenceAccess::Mutable)
            && let Some(ValueType::Record(actual, qualification, regions)) = expr.result
            && self
                .result_type
                .is_some_and(|result_type| qualification == result_type.qualification())
            && let Some(element) = self.mutable_slice_element(actual, ref_rec_id)
        {
            let source = expr.source;
            let base = Expression {
                kind: ExpressionKind::Slot(slot),
                result: expr.result,
                source,
                call_context: expr.call_context.take(),
            };
            expr.kind = ExpressionKind::CollectionView {
                base: std::sync::Arc::new(base),
                access: language_core::ReferenceAccess::Mutable,
                element,
                contract: None,
            };
            expr.result = Some(ValueType::Record(ref_rec_id, qualification, regions));
            return expr;
        }
        if returns_slice_view
            && matches!(
                expr.kind,
                ExpressionKind::Borrow { ref place, .. }
                    if matches!(
                        place.kind,
                        ExpressionKind::CollectionView { .. }
                            | ExpressionKind::CollectionSubslice { .. }
                    )
            )
            && let ExpressionKind::Borrow { place, .. } = expr.kind
        {
            return std::sync::Arc::unwrap_or_clone(place);
        }
        expr
    }
}

pub(super) fn reference_lifetime_name(
    syntax: &syntax_trees::SyntaxTrees,
    reference: syntax_trees::types::TypeReferenceHandle,
) -> Option<String> {
    if !reference.is_valid() {
        return None;
    }
    match syntax.type_references.type_reference(reference) {
        syntax_trees::types::TypeReferenceNode::Reference {
            lifetime: Some(lifetime_name),
            ..
        } => Some(lifetime_name.as_str(syntax).to_owned()),
        _ => None,
    }
}
