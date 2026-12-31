// Support for `bodies`: lowers statements (local bindings, record patterns,
// assignments, calls, transitions, dispatches, root bindings, and inline
// assembly) and transition targets into `crate::body::Statement`.

use super::*;

impl<'a, 'ctx> BodyLowerer<'a, 'ctx> {
    // A guarded catch-all must compete with case tests in source order, just
    // like rows of a tuple dispatch. The subjects have already been stabilized.
    fn lower_ordered_arms(
        &mut self,
        arms: &[syntax_trees::statement::DispatchArm],
        lowered_subjects: &[Expression],
        out: &mut Vec<Statement>,
    ) -> Checked<()> {
        let arm_count = arms.len();
        for (arm_index, arm) in arms.iter().enumerate() {
            let is_last = arm_index + 1 == arm_count;
            let arm_origin = SourceOrigin::of(arm.source_span);
            let saved_name_len = self.scope.name_slots.len();
            let saved_sym_len = self.scope.symbol_slots.len();
            let saved_subjects_len = self.saved_subjects.len();
            for (subject_index, pat) in arm.patterns.iter().enumerate() {
                if pat.capture.is_valid()
                    && let Some(subject_expr) = lowered_subjects.get(subject_index)
                {
                    self.saved_subjects
                        .push((pat.capture, subject_expr.clone()));
                }
            }
            let mut arm_bindings = Vec::new();
            let mut arm_cond: Option<Expression> = None;

            let arm_target_expr = if arm.target.is_valid() {
                self.context
                    .syntax
                    .statements
                    .transition_target(arm.target)
                    .expression()
                    .unwrap_or_else(ExpressionHandle::invalid)
            } else {
                ExpressionHandle::invalid()
            };
            let arm_guard_expr = match arm.guard {
                TransitionGuardNode::When(expr) => expr,
                TransitionGuardNode::Always => ExpressionHandle::invalid(),
            };
            for (subject_index, pat) in arm.patterns.iter().enumerate() {
                let Some(subject_expr) = lowered_subjects.get(subject_index) else {
                    break;
                };
                let (bindings, pat_cond) = self.lower_subject_pattern_check(
                    subject_expr,
                    pat.pattern,
                    arm_target_expr,
                    arm_guard_expr,
                    arm_origin,
                )?;
                arm_bindings.extend(bindings);
                arm_cond = conjoin_optional_conditions(arm_cond, pat_cond, arm_origin);
            }
            if let TransitionGuardNode::When(guard_handle) = arm.guard {
                arm_cond = self.combine_optional_guards(arm_cond, guard_handle, arm_origin)?;
            }
            let raw_target = self.lower_transition_target(arm.target)?;
            self.saved_subjects.truncate(saved_subjects_len);
            self.scope.name_slots.truncate(saved_name_len);
            self.scope.symbol_slots.truncate(saved_sym_len);
            let target = wrap_target_with_bindings(arm_bindings, raw_target, arm_origin);
            let guard = match arm_cond {
                Some(cond_expr) if is_last => ArmGuard::Final(cond_expr),
                Some(cond_expr) => ArmGuard::When(cond_expr),
                None => ArmGuard::Always,
            };
            self.label_transition_arm(arm.source_span, &arm.patterns, arm.guard);
            out.push(Statement::Arm {
                guard,
                target,
                source: arm_origin,
            });
        }
        Ok(())
    }

    pub(super) fn lower_statement(
        &mut self,
        statement_handle: StatementHandle,
        is_tail: bool,
        out: &mut Vec<Statement>,
    ) -> Checked<()> {
        let syntax = self.context.syntax;
        let node = syntax.statements.statement(statement_handle);
        if let Some((pat_expr, _)) = self.active_pattern_case {
            let keeps_pattern_case = matches!(
                node,
                StatementNode::LocalData(local_handle)
                    if {
                        let local = syntax.statements.local_data(*local_handle);
                        local.role == language_core::LocalBindingRole::Value
                            && local.initial_value.is_valid()
                            && matches!(
                                syntax.expressions.expression(local.initial_value),
                                ExpressionNode::Member(member_handle)
                                    if syntax.expressions.member(*member_handle).receiver
                                        == pat_expr
                            )
                    }
            );
            if !keeps_pattern_case {
                self.active_pattern_case = None;
            }
        }
        match node {
            StatementNode::LocalData(local_handle)
                if syntax.statements.local_data(*local_handle).role
                    == language_core::LocalBindingRole::RecordPattern =>
            {
                let local = syntax.statements.local_data(*local_handle);
                // The parser emits the field bindings separately. The marker proves
                // any sum case and consumes owned non-copy subjects in place.
                let subject = self.lower_expression(local.initial_value)?;
                let Some(ValueType::Record(record_id, ..)) = subject.result else {
                    return Err(Unserved::Expression("record pattern needs a record")
                        .at_machine(self.machine_id));
                };
                let is_borrowed = self
                    .context
                    .effective_expression_type(self.active_spec, local.initial_value)
                    .map(|ty| substitute_generic_param_type(&self.context, ty, self.spec_type_args))
                    .is_some_and(|ty| self.context.reference_access(ty).is_some())
                    || {
                        let mut place = &subject;
                        while let ExpressionKind::Field { base, .. } = &place.kind {
                            place = base;
                        }
                        matches!(place.kind, ExpressionKind::Slot(slot) if self.scope.borrowed_access(slot).is_some())
                    };
                let (is_sum, is_record_shape, is_copyable, has_cleanup, field_count) = {
                    let definition = self.context.records.get(record_id).ok_or_else(|| {
                        Unserved::Expression("record pattern has no definition")
                            .at_machine(self.machine_id)
                    })?;
                    (
                        matches!(definition.shape, StorageShape::Sum(_)),
                        matches!(definition.shape, StorageShape::Record(_)),
                        definition.is_copyable(),
                        definition.cleanup.is_some(),
                        definition.fields().len(),
                    )
                };
                if is_sum && local.type_reference.is_valid() {
                    let case_index = self
                        .context
                        .resolved
                        .type_symbol(self.context.dense_index, local.type_reference)
                        .and_then(|sym| self.context.resolved.variant_owner(sym))
                        .map(|(_, ordinal)| ordinal as usize)
                        .ok_or_else(|| {
                            Unserved::Statement("case let pattern missing sum variant")
                                .at_machine(self.machine_id)
                        })?;
                    let decompose = !is_borrowed && (!is_copyable || has_cleanup);
                    out.push(Statement::ProveCase {
                        subject,
                        case: case_index,
                        decompose,
                    });
                    self.active_pattern_case = Some((local.initial_value, case_index));
                    return Ok(());
                }
                self.active_pattern_case = None;
                if !is_borrowed && (!is_copyable || has_cleanup) {
                    let roster = self
                        .context
                        .syntax
                        .expressions
                        .match_fields(local.pattern_fields);
                    let field_names: Vec<std::sync::Arc<str>> = self
                        .context
                        .record_metadata_for(record_id)
                        .map(|meta| meta.field_names.clone())
                        .unwrap_or_default();
                    // A final rest selector waives exactly the fields that
                    // remain after the explicit selectors have been resolved.
                    let (explicit, rest) = match roster.split_last() {
                        Some((last, prefix))
                            if last.selector == language_core::PatternSelector::Rest
                                && matches!(
                                    last.action,
                                    syntax_trees::expression::MatchFieldAction::Waive
                                ) =>
                        {
                            (prefix, true)
                        }
                        _ => (roster, false),
                    };
                    let mut matched = 0;
                    if !is_record_shape
                        || field_names.len() != field_count
                        || (!rest && explicit.len() != field_count)
                        || !field_names.iter().enumerate().all(|(index, field)| {
                            let count = explicit
                                .iter()
                                .filter(|entry| match entry.selector {
                                    language_core::PatternSelector::Name => {
                                        entry.member.as_str(self.context.syntax) == field.as_ref()
                                    }
                                    language_core::PatternSelector::Position(position) => {
                                        position as usize == index
                                    }
                                    language_core::PatternSelector::Rest => false,
                                })
                                .count();
                            matched += count;
                            count == 1 || (rest && count == 0)
                        })
                        || matched != explicit.len()
                    {
                        return Err(crate::reject(
                            self.machine_id,
                            subject.source,
                            "a consuming pattern must cover each record field exactly once",
                        ));
                    }
                    out.push(Statement::Decompose { subject });
                }
                Ok(())
            }
            StatementNode::LocalData(local_handle) => {
                let local = syntax.statements.local_data(*local_handle);
                if super::super::indexed::family(&self.context, local.type_reference).is_some() {
                    if local.relevance != language_core::BindingRelevance::Erased
                        || local.is_mutable
                        || !local.initial_value.is_valid()
                    {
                        return Err(Unserved::Statement(
                            "indexed evidence must be an immutable erased binding",
                        )
                        .at_machine(self.machine_id));
                    }
                    let applied = {
                        let ctx = self.context.as_mut_or_defer(self.machine_id)?;
                        self.evidence.initialize(
                            ctx,
                            self.scope,
                            self.machine_id,
                            local.type_reference,
                            local.initial_value,
                        )?
                    };
                    let symbol = self
                        .context
                        .resolved
                        .local_symbol(self.context.dense_index, statement_handle)
                        .map(|symbol| symbol.raw());
                    let ty = ValueType::plain(ScalarType::BooleanBits(
                        semantic_vocabulary::BooleanWidth::BYTE,
                    ));
                    let slot = self.scope.push_local(
                        ty,
                        symbol,
                        local.name.as_str(self.context.syntax).to_owned(),
                    );
                    self.evidence.held.push((slot, applied));
                    out.push(Statement::Witness {
                        slot,
                        term: Expression::new(
                            ExpressionKind::Boolean(true),
                            Some(ty),
                            self.origin_for_expression(local.initial_value),
                        ),
                    });
                    return Ok(());
                }
                let raw_type_id = self
                    .context
                    .local_statement_type(statement_handle, local.type_reference)
                    .or_else(|| {
                        if local.initial_value.is_valid() {
                            self.context
                                .effective_expression_type(self.active_spec, local.initial_value)
                        } else {
                            None
                        }
                    })
                    .ok_or_else(|| {
                        Unserved::Statement("local binding missing TypeId in TypedSideTable")
                            .at_machine(self.machine_id)
                    })?;
                let concrete_type_id =
                    substitute_generic_param_type(&self.context, raw_type_id, self.spec_type_args);
                let is_ref = self.context.reference_access(concrete_type_id).is_some();
                let is_recast_init = is_ref
                    && local.initial_value.is_valid()
                    && matches!(
                        self.context.syntax.expressions.expression(local.initial_value),
                        ExpressionNode::Cast(cast_handle)
                            if self
                                .context
                                .syntax
                                .expressions
                                .cast(*cast_handle)
                                .form
                                .recast_access()
                                .is_some()
                    );
                let mut value_type = self
                    .context
                    .lower_type_for_reference(
                        self.machine_id,
                        local.type_reference,
                        concrete_type_id,
                        self.spec_type_args,
                    )?
                    .ok_or_else(|| {
                        Unserved::Statement("unit local binding not supported")
                            .at_machine(self.machine_id)
                    })?;
                let is_slice_view_local = matches!(
                    value_type,
                    ValueType::Record(rec_id, _, _)
                        if matches!(
                            self.context.records.get(rec_id).map(|rec| &rec.shape),
                            Some(
                                StorageShape::ByteSequence(
                                    terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
                                ) | StorageShape::ElementView { .. }
                            )
                        ) || self
                            .context
                            .views
                            .iter()
                            .any(|view| view.carrier == rec_id)
                );
                // A loan lives until the last use of its descriptor, even for
                // a shared borrow under a domain cast. Views carry their own loan.
                let borrows_place = is_ref && local.initial_value.is_valid() && {
                    let expressions = &self.context.syntax.expressions;
                    let mut initializer = expressions.expression(local.initial_value);
                    while let ExpressionNode::Cast(cast_handle) = initializer {
                        initializer = expressions.expression(expressions.cast(*cast_handle).value);
                    }
                    matches!(
                        initializer,
                        ExpressionNode::Borrow(_) | ExpressionNode::Match(_)
                    ) || matches!(
                        initializer,
                        ExpressionNode::Call(_)
                            if self.is_native_borrow_call_expr(local.initial_value)
                    )
                };
                // Borrowing a binding exposes the reference cell itself, even
                // when its initializer is a forwarded parameter. Collect the
                // state's borrowed local names lazily on the first `let`.
                let local_name_str = local.name.as_str(self.context.syntax);
                let borrowed = self.borrowed_local_names.get_or_insert_with(|| {
                    collect_borrowed_local_names(&self.context, self.statement_handles)
                });
                let binding_is_borrowed = borrowed.contains(&local_name_str);
                let declared_referent_type = value_type;
                let is_stored_ref_local = is_ref
                    && (local.is_mutable
                        || (!is_slice_view_local
                            && (binding_is_borrowed || is_recast_init || borrows_place)));
                if is_stored_ref_local {
                    let stored_access = if local.type_reference.is_valid()
                        && let syntax_trees::types::TypeReferenceNode::Reference { access, .. } =
                            self.context
                                .syntax
                                .type_references
                                .type_reference(local.type_reference)
                    {
                        *access
                    } else {
                        self.context
                            .reference_access(concrete_type_id)
                            .unwrap_or(language_core::ReferenceAccess::Shared)
                    };
                    let structural_access = match stored_access {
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
                    let ref_record_id = self.context.intern_reference_record(
                        self.machine_id,
                        value_type,
                        structural_access,
                    )?;
                    let ref_qual = value_type.qualification();
                    let ref_regions = match value_type {
                        ValueType::Record(_, _, regions) => regions,
                        _ => Default::default(),
                    };
                    value_type = ValueType::Record(ref_record_id, ref_qual, ref_regions);
                }
                let local_symbol = self
                    .context
                    .resolved
                    .local_symbol(self.context.dense_index, statement_handle)
                    .map(|symbol| symbol.raw());
                let local_name = local.name.as_str(self.context.syntax).to_owned();
                let needs_home = binding_is_borrowed;
                let slot = self.scope.push_local(value_type, local_symbol, local_name);
                self.bind_package_names(slot, local.type_reference, declared_referent_type)?;
                if local.is_mutable {
                    self.scope.mark_mutable(slot);
                }
                let local_dom = self
                    .context
                    .semantic_domain_for_type_reference(local.type_reference);
                self.scope.set_domain(slot, local_dom);
                let regions = self.context.implementation_regions(local.type_reference);
                if !regions.is_empty() {
                    self.scope.implementation_regions.push((slot, regions));
                }
                if is_ref && !is_stored_ref_local {
                    let access = if local.type_reference.is_valid()
                        && let syntax_trees::types::TypeReferenceNode::Reference { access, .. } =
                            self.context
                                .syntax
                                .type_references
                                .type_reference(local.type_reference)
                    {
                        *access
                    } else {
                        self.context
                            .reference_access(concrete_type_id)
                            .unwrap_or(language_core::ReferenceAccess::Shared)
                    };
                    self.scope.mark_borrowed(slot, access);
                }

                let indexed = self.bind_marker(
                    slot,
                    local.type_reference,
                    local.is_mutable,
                    local.initial_value,
                )?;
                let local_is_erased = local.relevance == language_core::BindingRelevance::Erased;
                if local_is_erased {
                    self.scope.mark_erased(slot);
                }
                self.scope.set_lifetime(
                    slot,
                    reference_lifetime_name(self.context.syntax, local.type_reference),
                );
                if local.initial_value.is_valid() {
                    let saved_erased_context = self.erased_context;
                    let saved_allow_mutable_omission = self.allow_mutable_omission;
                    if local_is_erased {
                        self.erased_context = true;
                    }
                    self.allow_mutable_omission = local.is_mutable;
                    let lowered_init = match indexed {
                        Some(value) => Ok(value),
                        None => self.lower_expression_into(
                            local.initial_value,
                            local.type_reference,
                            Some(value_type),
                            true,
                        ),
                    };
                    self.allow_mutable_omission = saved_allow_mutable_omission;
                    self.erased_context = saved_erased_context;
                    let mut init_expr = lowered_init?;
                    if !local.is_mutable && !local_is_erased {
                        let static_case = self.static_case(&init_expr);
                        self.scope.set_static_case(slot, static_case);
                    }
                    if !local.type_reference.is_valid()
                        && let Some(actual) = init_expr.result
                    {
                        let specializes_qualified_record = match (value_type, actual) {
                            (
                                ValueType::Record(base_record, _, _),
                                ValueType::Record(actual_record, _, _),
                            ) => {
                                actual_record != base_record
                                    && self.context.specializes_literal(base_record, actual_record)
                            }
                            _ => false,
                        };
                        if specializes_qualified_record
                            || (!actual.qualification().domains.is_empty()
                                && value_type.qualified(actual.qualification()) == Some(actual))
                            || (matches!(init_expr.kind, ExpressionKind::Field { .. })
                                && self
                                    .context
                                    .field_openings
                                    .get(self.machine_id, init_expr.source)
                                    .is_some())
                        {
                            value_type = actual;
                            self.scope.set_slot_type(slot, actual);
                        }
                    }
                    let init_is_ref_descriptor_early = matches!(
                        init_expr.result,
                        Some(ValueType::Record(rec_id, _, _))
                            if matches!(
                                self.context.records.get(rec_id).map(|rec| &rec.shape),
                                Some(StorageShape::Reference { .. })
                            )
                    );
                    let expected_local_type =
                        if is_stored_ref_local && !init_is_ref_descriptor_early {
                            declared_referent_type
                        } else {
                            value_type
                        };
                    if let ValueType::Record(expected_record, expected, _) = expected_local_type
                        && let Some(ValueType::Record(actual_record, actual, _)) = init_expr.result
                        && expected_record == actual_record
                        && expected.domains != actual.domains
                    {
                        let carrier = super::super::contracts::carrier_name_for_type_reference(
                            &self.context,
                            local.type_reference,
                        )
                        .unwrap_or_else(|| "value".to_owned());
                        let body_owner = &self.names.machine;
                        let detail = match (actual.domains.is_empty(), expected.domains.is_empty())
                        {
                            (true, false) => format!(
                                "this value's type carries no domain and the local it initializes declares {} while reading the body of `{body_owner}`",
                                self.context.format_domain_set(expected.domains, &carrier),
                            ),
                            (false, true) => format!(
                                "this value's type carries {} and the local it initializes declares no domain while reading the body of `{body_owner}`",
                                self.context.format_domain_set(actual.domains, &carrier),
                            ),
                            _ => format!(
                                "this value's type carries {} and the local it initializes declares {} while reading the body of `{body_owner}`",
                                self.context.format_domain_set(actual.domains, &carrier),
                                self.context.format_domain_set(expected.domains, &carrier),
                            ),
                        };
                        return Err(crate::reject(self.machine_id, init_expr.source, detail));
                    }
                    if !is_ref
                        && let ValueType::Record(record, ..) = value_type
                        && local.type_reference.is_valid()
                        && self.context.records.get(record).is_some_and(|ty| {
                            ty.erased
                                .iter()
                                .any(|field| field.value_parameter.is_some())
                        })
                        && !matches!(init_expr.kind, ExpressionKind::Record { .. })
                    {
                        let source = init_expr.source;
                        let indices = self
                            .record_witnesses(record, None, local.type_reference, None, source)?
                            .into_iter()
                            .map(|(field, term)| {
                                (field, crate::body::ValueIndexExpectation::Expression(term))
                            })
                            .collect();
                        init_expr = Expression {
                            call_context: None,
                            result: init_expr.result,
                            source,
                            kind: ExpressionKind::RequireValueIndices {
                                operand: std::sync::Arc::new(init_expr),
                                indices,
                            },
                        };
                    }
                    if let Some((_, expected)) = self
                        .scope
                        .implementation_regions
                        .iter()
                        .find(|(position, _)| *position == slot)
                    {
                        self.check_implementation_regions(&init_expr, expected)?;
                    }
                    let mut init_is_ref_descriptor = matches!(
                        init_expr.result,
                        Some(ValueType::Record(rec_id, _, _))
                            if matches!(
                                self.context.records.get(rec_id).map(|rec| &rec.shape),
                                Some(StorageShape::Reference { .. })
                            )
                    );
                    if is_ref
                        && !is_stored_ref_local
                        && !init_is_ref_descriptor
                        && matches!(
                            init_expr.kind,
                            ExpressionKind::Match { .. } | ExpressionKind::Block { .. }
                        )
                        && let Some(local_access) = self.scope.borrowed_access(slot)
                    {
                        let ref_rec = self.context.intern_reference_record(
                            self.machine_id,
                            value_type,
                            crate::lower::places::borrowed_access(local_access),
                        )?;
                        let ref_ty = ValueType::record(ref_rec);
                        let init_source = init_expr.source;
                        if self.coerce_reference_field_value(&mut init_expr, ref_ty, init_source) {
                            init_is_ref_descriptor = true;
                        }
                    }
                    if is_slice_view_local {
                        let source = init_expr.source;
                        self.coerce_reference_field_value(&mut init_expr, value_type, source);
                    }
                    if let Some(ValueType::Scalar(carrier, qualification)) = init_expr.result
                        && !qualification.domains.is_empty()
                        && value_type.scalar() == Some(carrier)
                    {
                        // A binding aliases the produced scalar. Keep its exact
                        // application until an explicit domain removal creates a new value.
                        // Issued domains already have a closed identity on the
                        // local type. Only resolve a resident application when
                        // the type pool has supplied the bare carrier.
                        let declared = if value_type.qualification().domains.is_empty() {
                            self.context.resident_qualification(
                                self.machine_id,
                                carrier,
                                local.type_reference,
                                self.spec_type_args,
                            )?
                        } else {
                            value_type.qualification()
                        };
                        if qualification != declared {
                            return Err(crate::reject(
                                self.machine_id,
                                init_expr.source,
                                "local domain differs from the supplied scalar application",
                            ));
                        }
                        value_type = ValueType::Scalar(carrier, declared);
                        self.scope.set_slot_type(slot, value_type);
                    }
                    if !is_ref
                        && init_expr.result != Some(value_type)
                        && !self.coerce_accessor_read(&mut init_expr, value_type)?
                    {
                        self.coerce_literal_expression(
                            local.initial_value,
                            &mut init_expr,
                            value_type,
                        );
                    }
                    if is_stored_ref_local {
                        let init_source = init_expr.source;
                        if let Some(span) = init_source.span() {
                            let binder = self
                                .names
                                .intern_local_binder(local.name.as_str(self.context.syntax));
                            self.names.push_binding(span, binder);
                        }
                        self.coerce_reference_field_value(&mut init_expr, value_type, init_source);
                    }
                    if !local.is_mutable
                        && let ValueType::Record(package_record, ..) = value_type
                        && let ExpressionKind::Slot(src_slot) = init_expr.kind
                    {
                        self.propagate_package_opening(slot, src_slot, package_record)?;
                    }
                    if local.relevance == language_core::BindingRelevance::Erased {
                        out.push(Statement::Witness {
                            slot,
                            term: init_expr,
                        });
                    } else if is_ref && !is_stored_ref_local && init_is_ref_descriptor {
                        let is_non_write_match = matches!(
                            init_expr.kind,
                            ExpressionKind::Match { .. }
                        ) && matches!(
                            init_expr.result,
                            Some(ValueType::Record(ref_rec_id, _, _))
                                if matches!(
                                    self.context.records.get(ref_rec_id).map(|rec| &rec.shape),
                                    Some(StorageShape::Reference { access, .. })
                                        if *access != terminal_psi::StructuralAccess::WriteOnlyBorrow
                                )
                        );
                        if is_non_write_match {
                            let referent_expression = Expression::new(
                                ExpressionKind::Referent(std::sync::Arc::new(init_expr)),
                                Some(value_type),
                                self.origin_for_expression(local.initial_value),
                            );
                            out.push(Statement::Observe {
                                slot,
                                value: referent_expression,
                                home: None,
                            });
                        } else {
                            if let Some(ref_ty) = init_expr.result {
                                self.scope.set_slot_type(slot, ref_ty);
                            }
                            self.scope.clear_borrowed(slot);
                            out.push(Statement::Bind {
                                slot,
                                value: init_expr,
                            });
                        }
                    } else if is_ref
                        && !is_stored_ref_local
                        && let ExpressionKind::Slot(original) = init_expr.kind
                    {
                        out.push(Statement::CaptureReference { slot, original });
                    } else if is_ref
                        && !is_stored_ref_local
                        && let ExpressionKind::Borrow {
                            access,
                            place,
                            home,
                            ..
                        } = init_expr.kind
                    {
                        if access == language_core::ReferenceAccess::WriteOnly {
                            return Err(crate::reject(
                                self.machine_id,
                                init_expr.source,
                                "reference capture of a write-only borrow",
                            ));
                        }
                        if access == language_core::ReferenceAccess::Mutable
                            && !self.writable_window_backing(&place)
                        {
                            return Err(crate::reject(
                                self.machine_id,
                                init_expr.source,
                                "cannot borrow immutable or shared storage mutably",
                            ));
                        }
                        if let ExpressionKind::Slot(original) = place.kind {
                            out.push(Statement::CaptureReference { slot, original });
                        } else {
                            out.push(Statement::Observe {
                                slot,
                                value: std::sync::Arc::unwrap_or_clone(place),
                                home,
                            });
                        }
                    } else if is_ref && !is_stored_ref_local {
                        out.push(Statement::Observe {
                            slot,
                            value: init_expr,
                            home: None,
                        });
                    } else {
                        if needs_home {
                            self.scope.mark_homed(slot);
                            if let ValueType::Scalar(scalar, qualification) = value_type
                                && qualification.policy.is_some()
                            {
                                self.context
                                    .intern_scalar_element_record(scalar, qualification);
                            }
                        }
                        // The borrow or store supplies the slot's home during
                        // place planning. Bind establishes that home with the
                        // actual initializer, preserving its exact SSA value.
                        out.push(Statement::Bind {
                            slot,
                            value: init_expr,
                        });
                    }
                } else {
                    let decl_source = SourceOrigin::of(local.name.source_span());
                    let mut uninitialized_predicated = None;
                    if local.type_reference.is_valid()
                        && let ValueType::Record(record_id, ..) = value_type
                        && matches!(
                            self.context.records.get(record_id).map(|row| &row.shape),
                            Some(StorageShape::Record(_) | StorageShape::FixedArray { .. })
                        )
                        && let syntax_trees::types::TypeReferenceNode::Constrained {
                            constraints,
                            ..
                        } = self
                            .context
                            .syntax
                            .type_references
                            .type_reference(local.type_reference)
                    {
                        let mut queue = Vec::new();
                        for (ordinal, constraint) in self
                            .context
                            .syntax
                            .type_references
                            .constraints(*constraints)
                            .iter()
                            .enumerate()
                        {
                            if let Some(def) = self
                                .context
                                .constraint_definition(local.type_reference, ordinal)
                            {
                                queue.push((def, constraint.name.as_str(self.context.syntax)));
                            }
                        }
                        let mut seen_spans = Vec::new();
                        while let Some((def, fallback_name)) = queue.pop() {
                            if seen_spans.contains(&def.name.source_span()) {
                                continue;
                            }
                            seen_spans.push(def.name.source_span());
                            if let Some(alias) = def.alias.as_ref() {
                                for constituent in &alias.constituents {
                                    let parts = self
                                        .context
                                        .syntax
                                        .items
                                        .identifier_path_members(*constituent);
                                    let joined = parts
                                        .iter()
                                        .map(|segment| segment.as_str(self.context.syntax))
                                        .collect::<Vec<_>>()
                                        .join("::");
                                    if let Some(target_def) = self.context.domain_for_type(
                                        &joined,
                                        self.context.type_reference_type(def.target_type),
                                    ) {
                                        let leaf = parts
                                            .last()
                                            .map(|seg| seg.as_str(self.context.syntax))
                                            .unwrap_or(fallback_name);
                                        queue.push((target_def, leaf));
                                    }
                                }
                                continue;
                            }
                            if !def.facts.is_empty() && def.type_parameters.is_empty() {
                                let predicate = super::super::contracts::domain_predicate(
                                    &self.context,
                                    self.machine_id,
                                    def,
                                    value_type,
                                )?;
                                let label =
                                    self.context.format_schema_type_reference(def.target_type);
                                let statement =
                                    super::super::contracts::format_domain_membership_statement(
                                        &self.context,
                                        Some(def),
                                        Some(&label),
                                        None,
                                        fallback_name,
                                        &[],
                                    );
                                uninitialized_predicated = Some((predicate, statement));
                                break;
                            }
                        }
                    }
                    if let Some((predicate, statement)) = uninitialized_predicated {
                        let unqualified_zero = match value_type {
                            ValueType::Record(record_id, _, regions) => ValueType::Record(
                                record_id,
                                crate::body::Qualification::NONE,
                                regions,
                            ),
                            other => other,
                        };
                        let zero_expression = Expression::new(
                            ExpressionKind::Zero,
                            Some(unqualified_zero),
                            decl_source,
                        );
                        out.push(Statement::Bind {
                            slot,
                            value: Expression::new(ExpressionKind::Establish {
                                    operand: std::sync::Arc::new(zero_expression),
                                    clauses: std::sync::Arc::from([predicate]),
                                    const_values: std::sync::Arc::from([]),
                                    stated: terminal_check_tables::program::EstablishedCondition::DomainMembership(statement.into_boxed_str()),
                                }, Some(value_type), decl_source),
                        });
                    } else {
                        let home = match value_type {
                            ValueType::Scalar(scalar, qualification) => {
                                self.scope.mark_homed(slot);
                                if qualification.policy.is_some() {
                                    self.context
                                        .intern_scalar_element_record(scalar, qualification);
                                }
                                Some(self.context.scalar_home_identity(scalar, qualification))
                            }
                            ValueType::Record(..) => None,
                        };
                        out.push(Statement::Declare {
                            slot,
                            home,
                            source: decl_source,
                        });
                    }
                }
                Ok(())
            }
            StatementNode::Assignment(assignment) => {
                if let ExpressionNode::Name { members, .. } = *self
                    .context
                    .syntax
                    .expressions
                    .expression(assignment.target)
                    && let [ident] = self
                        .context
                        .syntax
                        .expressions
                        .identifier_path_members(members)
                    && ident.as_str(self.context.syntax) == "_"
                {
                    let value = self.lower_expression(assignment.value)?;
                    out.push(Statement::Evaluate {
                        expression: value,
                        discards_result: true,
                    });
                    return Ok(());
                }
                let saved_access_mode = self.data_access_mode;
                self.data_access_mode = super::super::access::DataAccessMode::WriteOnly;
                let target_result = self.lower_expression(assignment.target);
                self.data_access_mode = saved_access_mode;
                let target_expr = target_result?;
                if let Some(ValueType::Record(record_id, _, _)) = target_expr.result {
                    let owner = self
                        .context
                        .record_metadata_for(record_id)
                        .and_then(|meta| meta.owner);
                    super::super::access::authorize_data_whole_access(
                        &self.context,
                        self.machine_id,
                        owner,
                        false,
                        true,
                        self.origin_for_expression(assignment.target),
                    )?;
                }
                let saved_allow_mutable_omission = self.allow_mutable_omission;
                self.allow_mutable_omission = true;
                let value_result = self.lower_expression(assignment.value);
                self.allow_mutable_omission = saved_allow_mutable_omission;
                let mut value = value_result?;
                if let Some(accessor_stmt) = self.accessor_write_statement(
                    target_expr.clone(),
                    value.clone(),
                    self.origin_for_expression(assignment.target),
                )? {
                    out.push(accessor_stmt);
                    return Ok(());
                }
                if let Some(dest_ty) = target_expr.result {
                    let value_source = self.origin_for_expression(assignment.value);
                    if !self.coerce_reference_field_value(&mut value, dest_ty, value_source)
                        && value.result != Some(dest_ty)
                    {
                        self.coerce_literal_expression(assignment.value, &mut value, dest_ty);
                    }
                    self.reject_local_borrow_escape(Some(&target_expr), dest_ty, &value)?;
                    // An explicit unit on a scalar write cannot establish another
                    // nominal unit merely because the storage widths agree.
                    if let (ValueType::Scalar(_, required), Some(ValueType::Scalar(_, supplied))) =
                        (dest_ty, value.result)
                    {
                        for domain in required.domains.members() {
                            if supplied.domains.contains(domain) {
                                continue;
                            }
                            let symbol = domain
                                .declaration
                                .arena_index()
                                .checked_add(1)
                                .ok_or_else(|| self.index_error())?;
                            let handle = self
                                .context
                                .item_for_symbol(symbol)
                                .ok_or_else(|| self.index_error())?;
                            let syntax_trees::item::Item::Domain(definition) =
                                self.context.syntax.items.item(handle)
                            else {
                                return Err(self.index_error());
                            };
                            if definition.predicate_presence
                                == language_core::DomainPredicatePresence::Absent
                            {
                                return Err(crate::reject(
                                    self.machine_id,
                                    value_source,
                                    format!(
                                        "assignment requires domain {}",
                                        definition.name.as_str(self.context.syntax)
                                    ),
                                ));
                            }
                        }
                    }
                }
                if let ExpressionKind::Slot(slot) = target_expr.kind {
                    if matches!(
                        self.context
                            .syntax
                            .expressions
                            .expression(assignment.target),
                        ExpressionNode::Name { .. }
                    ) {
                        if self.scope.is_borrowed(slot) {
                            return Err(crate::reject(
                                self.machine_id,
                                self.origin_for_expression(assignment.target),
                                "this reference binding is immutable. A store through a writable reference uses `$`",
                            ));
                        }
                        if !self.scope.is_mutable(slot) {
                            return Err(crate::reject(
                                self.machine_id,
                                self.origin_for_expression(assignment.target),
                                "writing to an immutable owned binding requires `mutable`",
                            ));
                        }
                    }
                    if let Some((_, expected)) = self
                        .scope
                        .implementation_regions
                        .iter()
                        .find(|(position, _)| *position == slot)
                    {
                        self.check_implementation_regions(&value, expected)?;
                    }
                    if let Some(ValueType::Record(record, ..)) = target_expr.result
                        && let Some(record) = self.context.records.get(record)
                        && record
                            .erased
                            .iter()
                            .any(|field| field.value_parameter.is_some())
                    {
                        let indices = record
                            .erased
                            .iter()
                            .filter(|field| field.value_parameter.is_some())
                            .map(|field| {
                                (
                                    field.id,
                                    crate::body::ValueIndexExpectation::SameAsSlot(slot),
                                )
                            })
                            .collect();
                        value = Expression {
                            call_context: None,
                            source: value.source,
                            result: value.result,
                            kind: ExpressionKind::RequireValueIndices {
                                operand: std::sync::Arc::new(value),
                                indices,
                            },
                        };
                    }
                    let is_outer_scalar = self.block_floor.is_some_and(|floor| slot < floor)
                        && matches!(target_expr.result, Some(ValueType::Scalar(..)));
                    let is_record = matches!(target_expr.result, Some(ValueType::Record(..)));
                    if self.scope.is_borrowed(slot)
                        || self.scope.is_homed(slot)
                        || is_record
                        || is_outer_scalar
                    {
                        let slot_home = if (self.scope.is_homed(slot) || is_outer_scalar)
                            && let Some(ValueType::Scalar(scalar, qualification)) =
                                target_expr.result
                        {
                            Some(self.context.scalar_home_identity(scalar, qualification))
                        } else {
                            None
                        };
                        let store_source = value.source;
                        out.push(Statement::Store {
                            slot_home,
                            destination: target_expr,
                            value,
                            source: store_source,
                        });
                    } else {
                        out.push(Statement::Bind { slot, value });
                    }
                } else {
                    out.push(Statement::Store {
                        slot_home: None,
                        destination: target_expr,
                        value,
                        source: self.origin_for_expression(assignment.target),
                    });
                }
                Ok(())
            }
            StatementNode::Call(call) => {
                if self.collection_store(call.expression, out)? {
                    return Ok(());
                }
                if super::super::build_ops::try_lower_designated_build_statement(
                    self,
                    call.expression,
                    false,
                    out,
                )? {
                    return Ok(());
                }
                let expression = self.lower_suspension_root(call.expression)?;
                let is_tail_unit_call = is_tail
                    && !self.has_result
                    && expression.result.is_none()
                    && matches!(expression.kind, ExpressionKind::Call { .. });
                if (is_tail && !call.discards_result && self.has_result) || is_tail_unit_call {
                    let source = expression.source;
                    out.push(Statement::Arm {
                        guard: ArmGuard::Always,
                        target: Target::Value(expression),
                        source,
                    });
                } else {
                    out.push(Statement::Evaluate {
                        expression,
                        discards_result: call.discards_result,
                    });
                }
                Ok(())
            }
            StatementNode::ProofOutputBindingStatement(proof_stmt) => {
                let expression = self.lower_suspension_root(proof_stmt.call)?;
                out.push(Statement::Evaluate {
                    expression,
                    discards_result: false,
                });
                Ok(())
            }
            &StatementNode::Expression(expr_handle) => {
                if self.collection_store(expr_handle, out)? {
                    return Ok(());
                }
                if super::super::build_ops::try_lower_designated_build_statement(
                    self,
                    expr_handle,
                    is_tail,
                    out,
                )? {
                    return Ok(());
                }
                let expression = if is_tail
                    && matches!(
                        self.context.syntax.expressions.expression(expr_handle),
                        ExpressionNode::StructLiteral(_)
                    ) {
                    self.lower_expression_into(
                        expr_handle,
                        self.return_type,
                        self.result_type,
                        true,
                    )?
                } else {
                    self.lower_suspension_root(expr_handle)?
                };
                if is_tail {
                    let source = expression.source;
                    let target = if expression.result.is_some() {
                        if let Some(result) = self.result_type {
                            self.reject_local_borrow_escape(None, result, &expression)?;
                        }
                        Target::Value(self.wrap_returned_reference(expression))
                    } else {
                        out.push(Statement::Evaluate {
                            expression,
                            discards_result: false,
                        });
                        Target::Unit
                    };
                    out.push(Statement::Arm {
                        guard: ArmGuard::Always,
                        target,
                        source,
                    });
                } else {
                    out.push(Statement::Evaluate {
                        expression,
                        discards_result: false,
                    });
                }
                Ok(())
            }
            StatementNode::Transition(transition_handle) => {
                let transition = syntax.statements.transition(*transition_handle);
                let guard = match transition.guard {
                    TransitionGuardNode::Always => ArmGuard::Always,
                    TransitionGuardNode::When(condition) => {
                        let condition_expr = self.lower_expression(condition)?;
                        if transition.ends_dispatch {
                            ArmGuard::Final(condition_expr)
                        } else {
                            ArmGuard::When(condition_expr)
                        }
                    }
                };
                let target = match transition.exit {
                    TransitionExit::Crash(cause) => Target::Crash(lower_crash_cause(cause)),
                    TransitionExit::Ordinary => self.lower_transition_target(transition.target)?,
                };
                out.push(Statement::Arm {
                    guard,
                    target,
                    source: SourceOrigin::of(transition.source_span),
                });
                Ok(())
            }
            &StatementNode::Dispatch(dispatch_handle) => {
                let dispatch = self
                    .context
                    .syntax
                    .statements
                    .dispatch(dispatch_handle)
                    .clone();
                let subjects: Vec<ExpressionHandle> = self
                    .context
                    .syntax
                    .statements
                    .expression_handles(dispatch.subjects)
                    .to_vec();
                if subjects.is_empty() {
                    // Guard-only transition { cond -> target, _ -> fallback }
                    let arm_count = dispatch.arms.len();
                    for (arm_index, arm) in dispatch.arms.iter().enumerate() {
                        let is_last = arm_index + 1 == arm_count;
                        let (guard, taken_unconditionally) = match arm.guard {
                            TransitionGuardNode::Always => (ArmGuard::Always, true),
                            TransitionGuardNode::When(condition) => {
                                let is_type_guard = self.is_compile_time_type_guard(condition);
                                let cond_expr = self.lower_expression(condition)?;
                                // Only compile-time type-equality or static Secrecy guards in
                                // generic specializations prune unreachable arms during Stage 05.
                                // Runtime boolean guard arms (`false -> ...` or arms after
                                // `true -> ...`) remain in unoptimized Psi so Stage 06 checks
                                // the unoptimized program and optional CFG cleanup belongs to
                                // `ControlFlowCleanup`.
                                let folded_guard = is_type_guard
                                    .then(|| matching::eval_pure_constant_boolean(&cond_expr))
                                    .flatten();
                                if folded_guard == Some(false) {
                                    continue;
                                }
                                if folded_guard == Some(true) {
                                    (ArmGuard::Always, true)
                                } else if is_last {
                                    (ArmGuard::Final(cond_expr), false)
                                } else {
                                    (ArmGuard::When(cond_expr), false)
                                }
                            }
                        };
                        let target = self.lower_transition_target(arm.target)?;
                        self.label_transition_arm(arm.source_span, &arm.patterns, arm.guard);
                        out.push(Statement::Arm {
                            guard,
                            target,
                            source: SourceOrigin::of(arm.source_span),
                        });
                        if taken_unconditionally {
                            break;
                        }
                    }
                    return Ok(());
                }
                if subjects.len() == 1 {
                    let mut subject_expr = self.lower_suspension_root(subjects[0])?;
                    let subject_is_waiting = matches!(
                        self.context.syntax.expressions.expression(subjects[0]),
                        ExpressionNode::Call(call)
                            if call.operational_acknowledgement
                                != language_core::CallOperationalAcknowledgement::default()
                    );
                    if subject_is_waiting {
                        subject_expr = self.bind_dispatch_subject(
                            subject_expr,
                            SourceOrigin::of(dispatch.source_span),
                            out,
                        );
                    }
                    if let Some(ValueType::Record(record_id, _, _)) = subject_expr.result {
                        if !self.spec_type_args.is_empty()
                            && self.syntax_expr_mentions_machine_generic(subjects[0])
                            && self
                                .context
                                .record_metadata_for(record_id)
                                .is_some_and(|meta| !meta.case_names.is_empty())
                            && let ExpressionKind::Case {
                                case: selected_case,
                                ref fields,
                                ..
                            } = subject_expr.kind
                            && fields.is_empty()
                        {
                            for arm in dispatch.arms.iter() {
                                let arm_origin = SourceOrigin::of(arm.source_span);
                                let first_pat = arm.patterns.first();
                                let matched = match first_pat.map(|pat| pat.pattern) {
                                    None | Some(MatchPattern::Wildcard) => true,
                                    Some(MatchPattern::Value(pattern_expr)) => {
                                        self.resolve_case_index(record_id, pattern_expr)?
                                            == selected_case
                                    }
                                    Some(MatchPattern::Destructure(destructure))
                                        if destructure.head.is_valid() =>
                                    {
                                        self.resolve_case_index(record_id, destructure.head)?
                                            == selected_case
                                    }
                                    Some(MatchPattern::Destructure(_)) => true,
                                };
                                if !matched {
                                    continue;
                                }
                                let (guard, taken_unconditionally) = match arm.guard {
                                    TransitionGuardNode::Always => (ArmGuard::Always, true),
                                    TransitionGuardNode::When(expr) => {
                                        let cond_expr = self.lower_expression(expr)?;
                                        (ArmGuard::When(cond_expr), false)
                                    }
                                };
                                let target = self.lower_transition_target(arm.target)?;
                                self.label_transition_arm(
                                    arm.source_span,
                                    &arm.patterns,
                                    arm.guard,
                                );
                                out.push(Statement::Arm {
                                    guard,
                                    target,
                                    source: arm_origin,
                                });
                                if taken_unconditionally {
                                    break;
                                }
                            }
                            return Ok(());
                        }
                        if !matches!(subject_expr.kind, ExpressionKind::Slot(_)) {
                            let subject_type = subject_expr.result.expect("record result type");
                            let borrow_access = self.prepare_record_subject(&mut subject_expr)?;
                            let slot_type = subject_expr.result.expect("record subject type");
                            let bind_value = subject_expr;
                            let temp_slot = self.scope.push_local(
                                slot_type,
                                None,
                                format!("__dispatch_subject_{}", self.scope.slot_count()),
                            );
                            if let Some(access) = borrow_access {
                                self.scope.mark_borrowed(temp_slot, access);
                            }
                            // Freeze selectors without moving the selected storage.
                            out.push(
                                if borrow_access.is_none() && is_place_expression(&bind_value) {
                                    Statement::Observe {
                                        slot: temp_slot,
                                        value: bind_value,
                                        home: None,
                                    }
                                } else {
                                    Statement::Bind {
                                        slot: temp_slot,
                                        value: bind_value,
                                    }
                                },
                            );
                            let slot_expression = Expression::new(
                                ExpressionKind::Slot(temp_slot),
                                Some(slot_type),
                                SourceOrigin::of(dispatch.source_span),
                            );
                            subject_expr = if borrow_access.is_some() {
                                Expression::new(
                                    ExpressionKind::Referent(std::sync::Arc::new(slot_expression)),
                                    Some(subject_type),
                                    SourceOrigin::of(dispatch.source_span),
                                )
                            } else {
                                slot_expression
                            };
                        }
                        // Stabilize the selector before projecting. Binding the referent
                        // itself to a temporary would move a borrowed non-copy sum.
                        let (subject_expr, record_id) = self.project_sum_subject(
                            subject_expr,
                            record_id,
                            dispatch
                                .arms
                                .iter()
                                .filter_map(|arm| arm.patterns.first().map(|slot| slot.pattern)),
                        );
                        let is_sum = self
                            .context
                            .record_metadata_for(record_id)
                            .is_some_and(|meta| !meta.case_names.is_empty());
                        if !is_sum
                            && self
                                .context
                                .records
                                .get(record_id)
                                .is_some_and(|rec| matches!(rec.shape, StorageShape::Record(_)))
                        {
                            let arm_count = dispatch.arms.len();
                            for (arm_index, arm) in dispatch.arms.iter().enumerate() {
                                let is_last = arm_index + 1 == arm_count;
                                let arm_origin = SourceOrigin::of(arm.source_span);
                                let saved_subjects_len = self.saved_subjects.len();
                                let first_pat = arm.patterns.first();
                                let has_valid_capture =
                                    first_pat.is_some_and(|pat| pat.capture.is_valid());
                                if let Some(pat) = first_pat
                                    && pat.capture.is_valid()
                                {
                                    self.saved_subjects
                                        .push((pat.capture, subject_expr.clone()));
                                }
                                let extra_guard = match arm.guard {
                                    TransitionGuardNode::Always => ExpressionHandle::invalid(),
                                    TransitionGuardNode::When(expr) => expr,
                                };
                                let (guard, target) = match first_pat.map(|pat| pat.pattern) {
                                    None | Some(MatchPattern::Wildcard) => {
                                        let cond = self.combine_optional_guards(
                                            None,
                                            extra_guard,
                                            arm_origin,
                                        )?;
                                        let target = self.lower_transition_target(arm.target)?;
                                        let guard = match cond {
                                            Some(condition) if is_last => {
                                                ArmGuard::Final(condition)
                                            }
                                            Some(condition) => ArmGuard::When(condition),
                                            None => ArmGuard::Always,
                                        };
                                        (guard, target)
                                    }
                                    Some(MatchPattern::Destructure(destructure))
                                        if !destructure.head.is_valid()
                                            && destructure.subject_binding.is_valid() =>
                                    {
                                        let saved_name_len = self.scope.name_slots.len();
                                        let saved_sym_len = self.scope.symbol_slots.len();
                                        let binding_stmt = self.bind_irrefutable_subject(
                                            destructure.subject_binding,
                                            &subject_expr,
                                        )?;
                                        let cond = self.combine_optional_guards(
                                            None,
                                            destructure.guard,
                                            arm_origin,
                                        )?;
                                        let cond = self.combine_optional_guards(
                                            cond,
                                            extra_guard,
                                            arm_origin,
                                        )?;
                                        let raw_target =
                                            self.lower_transition_target(arm.target)?;
                                        self.scope.name_slots.truncate(saved_name_len);
                                        self.scope.symbol_slots.truncate(saved_sym_len);
                                        let target = wrap_target_with_bindings(
                                            binding_stmt.into_iter().collect(),
                                            raw_target,
                                            arm_origin,
                                        );
                                        let guard = match cond {
                                            Some(condition) if is_last => {
                                                ArmGuard::Final(condition)
                                            }
                                            Some(condition) => ArmGuard::When(condition),
                                            None => ArmGuard::Always,
                                        };
                                        (guard, target)
                                    }
                                    Some(MatchPattern::Destructure(destructure)) => {
                                        let saved_name_len = self.scope.name_slots.len();
                                        let saved_sym_len = self.scope.symbol_slots.len();
                                        let (field_bindings, field_cond) = self
                                            .lower_destructure_fields(
                                                record_id,
                                                0,
                                                &subject_expr,
                                                destructure,
                                                arm_origin,
                                                !has_valid_capture,
                                            )?;
                                        let cond = self.combine_optional_guards(
                                            field_cond,
                                            destructure.guard,
                                            arm_origin,
                                        )?;
                                        let cond = self.combine_optional_guards(
                                            cond,
                                            extra_guard,
                                            arm_origin,
                                        )?;
                                        let raw_target =
                                            self.lower_transition_target(arm.target)?;
                                        self.scope.name_slots.truncate(saved_name_len);
                                        self.scope.symbol_slots.truncate(saved_sym_len);
                                        let target = wrap_target_with_bindings(
                                            field_bindings,
                                            raw_target,
                                            arm_origin,
                                        );
                                        let guard = match cond {
                                            Some(condition) if is_last => {
                                                ArmGuard::Final(condition)
                                            }
                                            Some(condition) => ArmGuard::When(condition),
                                            None => ArmGuard::Always,
                                        };
                                        (guard, target)
                                    }
                                    Some(MatchPattern::Value(pattern_expr)) => {
                                        let domain_cond = self
                                            .lower_domain_value_pattern_predicate(
                                                &subject_expr,
                                                pattern_expr,
                                                arm_origin,
                                            )?;
                                        let base_cond = match domain_cond {
                                            Some(pred) => pred,
                                            None => {
                                                let rhs = self.lower_expression(pattern_expr)?;
                                                Expression::new(
                                                    ExpressionKind::Strict {
                                                        operation: Strict::Equal,
                                                        policy: None,
                                                        left: std::sync::Arc::new(
                                                            subject_expr.clone(),
                                                        ),
                                                        right: std::sync::Arc::new(rhs),
                                                    },
                                                    Some(ValueType::plain(
                                                        ScalarType::BooleanBits(
                                                            semantic_vocabulary::BooleanWidth::BYTE,
                                                        ),
                                                    )),
                                                    arm_origin,
                                                )
                                            }
                                        };
                                        let cond = self.combine_optional_guards(
                                            Some(base_cond),
                                            extra_guard,
                                            arm_origin,
                                        )?;
                                        let target = self.lower_transition_target(arm.target)?;
                                        let guard = match cond {
                                            Some(condition) if is_last => {
                                                ArmGuard::Final(condition)
                                            }
                                            Some(condition) => ArmGuard::When(condition),
                                            None => ArmGuard::Always,
                                        };
                                        (guard, target)
                                    }
                                };
                                self.saved_subjects.truncate(saved_subjects_len);
                                out.push(Statement::Arm {
                                    guard,
                                    target,
                                    source: arm_origin,
                                });
                            }
                            return Ok(());
                        }
                        // A tag dispatch has only one unconditional default. It cannot
                        // represent an intervening guarded wildcard or whole-value binding.
                        if dispatch.arms.iter().any(|arm| {
                            let conditional = matches!(arm.guard, TransitionGuardNode::When(_));
                            match arm.patterns.first().map(|pat| pat.pattern) {
                                None | Some(MatchPattern::Wildcard) => conditional,
                                Some(MatchPattern::Destructure(pat)) => {
                                    !pat.head.is_valid() && (conditional || pat.guard.is_valid())
                                }
                                Some(MatchPattern::Value(_)) => false,
                            }
                        }) {
                            return self.lower_ordered_arms(&dispatch.arms, &[subject_expr], out);
                        }
                        let mut arms = Vec::new();
                        let mut default_arm = None;
                        for arm in dispatch.arms.iter() {
                            let arm_origin = SourceOrigin::of(arm.source_span);
                            let saved_subjects_len = self.saved_subjects.len();
                            let first_pat = arm.patterns.first();
                            let has_valid_capture =
                                first_pat.is_some_and(|pat| pat.capture.is_valid());
                            if let Some(pat) = first_pat
                                && pat.capture.is_valid()
                            {
                                self.saved_subjects
                                    .push((pat.capture, subject_expr.clone()));
                            }
                            let extra_guard = match arm.guard {
                                TransitionGuardNode::Always => ExpressionHandle::invalid(),
                                TransitionGuardNode::When(expr) => expr,
                            };
                            match first_pat.map(|pat| pat.pattern) {
                                None | Some(MatchPattern::Wildcard) => {
                                    let target = self.lower_transition_target(arm.target)?;
                                    default_arm = Some((target, arm_origin));
                                }
                                Some(MatchPattern::Destructure(destructure))
                                    if !destructure.head.is_valid()
                                        && destructure.subject_binding.is_valid() =>
                                {
                                    let saved_name_len = self.scope.name_slots.len();
                                    let saved_sym_len = self.scope.symbol_slots.len();
                                    let binding_stmt = self.bind_irrefutable_subject(
                                        destructure.subject_binding,
                                        &subject_expr,
                                    )?;
                                    let raw_target = self.lower_transition_target(arm.target)?;
                                    self.scope.name_slots.truncate(saved_name_len);
                                    self.scope.symbol_slots.truncate(saved_sym_len);
                                    let target = wrap_target_with_bindings(
                                        binding_stmt.into_iter().collect(),
                                        raw_target,
                                        arm_origin,
                                    );
                                    default_arm = Some((target, arm_origin));
                                }
                                Some(MatchPattern::Destructure(destructure)) => {
                                    let case_index =
                                        self.resolve_case_index(record_id, destructure.head)?;
                                    let saved_name_len = self.scope.name_slots.len();
                                    let saved_sym_len = self.scope.symbol_slots.len();
                                    let prev_dispatch_case = self.active_dispatch_case;
                                    self.active_dispatch_case = Some(case_index);
                                    let (field_bindings, field_cond) = self
                                        .lower_destructure_fields(
                                            record_id,
                                            case_index,
                                            &subject_expr,
                                            destructure,
                                            arm_origin,
                                            !has_valid_capture,
                                        )?;
                                    let guard_expr = self.combine_optional_guards(
                                        field_cond,
                                        destructure.guard,
                                        arm_origin,
                                    )?;
                                    let guard_expr = self.combine_optional_guards(
                                        guard_expr,
                                        extra_guard,
                                        arm_origin,
                                    )?;
                                    let raw_target = self.lower_transition_target(arm.target)?;
                                    self.active_dispatch_case = prev_dispatch_case;
                                    self.scope.name_slots.truncate(saved_name_len);
                                    self.scope.symbol_slots.truncate(saved_sym_len);
                                    let target = wrap_target_with_bindings(
                                        field_bindings,
                                        raw_target,
                                        arm_origin,
                                    );
                                    arms.push((
                                        CaseSelector {
                                            case: case_index,
                                            condition: guard_expr.map(std::sync::Arc::new),
                                        },
                                        target,
                                        arm_origin,
                                    ));
                                }
                                Some(MatchPattern::Value(pattern_expr)) => {
                                    let case_index =
                                        self.resolve_case_index(record_id, pattern_expr)?;
                                    let condition = self.combine_optional_guards(
                                        None,
                                        extra_guard,
                                        arm_origin,
                                    )?;
                                    let selector = CaseSelector {
                                        case: case_index,
                                        condition: condition.map(std::sync::Arc::new),
                                    };
                                    let target = self.lower_transition_target(arm.target)?;
                                    arms.push((selector, target, arm_origin));
                                }
                            }
                            self.saved_subjects.truncate(saved_subjects_len);
                        }
                        if default_arm.is_none() {
                            self.check_generic_coverage(
                                subjects[0],
                                &subject_expr,
                                record_id,
                                arms.iter().map(|(selector, _, _)| selector.case),
                                SourceOrigin::of(dispatch.source_span),
                            )?;
                        }
                        out.push(Statement::Dispatch {
                            subject: subject_expr,
                            arms: std::sync::Arc::from(arms),
                            default: default_arm,
                            source: SourceOrigin::of(dispatch.source_span),
                        });
                        return Ok(());
                    }

                    // A folded type test or specialization constant condition selects
                    // one branch. Do not emit the unselected alternatives in this specialization.
                    let selected_arm = self
                        .constant_specialization_boolean(subjects[0], &subject_expr)
                        .and_then(|value| {
                            constant_boolean_arm(self.context.syntax, &dispatch.arms, value)
                        });

                    // Scalar dispatch: lower each arm as a guarded Statement::Arm, simplifying
                    // boolean literal patterns (`true` / `false`) and closing the final arm.
                    let arm_count = dispatch.arms.len();
                    let exhaustive_bool_pair = if let [first, second] = dispatch.arms.as_ref()
                        && matches!(first.guard, TransitionGuardNode::Always)
                        && matches!(second.guard, TransitionGuardNode::Always)
                        && let [first_pattern] = first.patterns.as_ref()
                        && !first_pattern.capture.is_valid()
                    {
                        match second.patterns.as_ref() {
                            [second_pattern] if !second_pattern.capture.is_valid() => self
                                .complementary_boolean_patterns(
                                    first_pattern.pattern,
                                    second_pattern.pattern,
                                ),
                            [] => self.complementary_boolean_patterns(
                                first_pattern.pattern,
                                MatchPattern::Wildcard,
                            ),
                            _ => false,
                        }
                    } else {
                        false
                    };
                    // Keep a single leading test in the guard so the checker sees the
                    // facts that justify its target. A capture, a repeated test or a
                    // wildcard alone needs a binding to evaluate the subject once.
                    let tested_once = dispatch.arms.split_first().is_some_and(|(first, rest)| {
                        matches!(first.patterns.as_ref(), [pat]
                        if !pat.capture.is_valid()
                            && matches!(
                                pat.pattern,
                                MatchPattern::Value(pattern_expr)
                                    if !self.is_domain_value_pattern(pattern_expr)
                            ))
                            && rest.iter().all(|arm| match arm.patterns.as_ref() {
                                [] => true,
                                [pat] => {
                                    !pat.capture.is_valid()
                                        && (exhaustive_bool_pair
                                            || matches!(pat.pattern, MatchPattern::Wildcard))
                                }
                                _ => false,
                            })
                    });
                    if selected_arm.is_none() && !tested_once {
                        subject_expr = self.bind_dispatch_subject(
                            subject_expr,
                            SourceOrigin::of(dispatch.source_span),
                            out,
                        );
                    }
                    for (arm_index, arm) in dispatch.arms.iter().enumerate() {
                        if selected_arm.is_some_and(|selected| selected != arm_index) {
                            continue;
                        }
                        let is_last = arm_index + 1 == arm_count;
                        let saved_subjects_len = self.saved_subjects.len();
                        if let Some(pat) = arm.patterns.first()
                            && pat.capture.is_valid()
                        {
                            self.saved_subjects
                                .push((pat.capture, subject_expr.clone()));
                        }
                        let saved_names = self.scope.name_slots.len();
                        let saved_symbols = self.scope.symbol_slots.len();
                        let arm_origin = SourceOrigin::of(arm.source_span);
                        let guard = if selected_arm.is_some() || (is_last && exhaustive_bool_pair) {
                            ArmGuard::Always
                        } else {
                            let pattern = match arm.patterns.first().map(|pat| pat.pattern) {
                                None | Some(MatchPattern::Wildcard) => None,
                                Some(MatchPattern::Value(pattern_expr)) => {
                                    let cond_expr = match self
                                        .context
                                        .syntax
                                        .expressions
                                        .expression(pattern_expr)
                                    {
                                        ExpressionNode::Boolean(true) => subject_expr.clone(),
                                        ExpressionNode::Boolean(false) => Expression::new(
                                            ExpressionKind::Not(std::sync::Arc::new(
                                                subject_expr.clone(),
                                            )),
                                            Some(subject_expr.result.unwrap_or_else(|| {
                                                ValueType::plain(ScalarType::UnsizedBoolean)
                                            })),
                                            arm_origin,
                                        ),
                                        _ => {
                                            if let Some(domain_predicate) = self
                                                .lower_domain_value_pattern_predicate(
                                                    &subject_expr,
                                                    pattern_expr,
                                                    arm_origin,
                                                )?
                                            {
                                                domain_predicate
                                            } else {
                                                let mut rhs =
                                                    self.lower_expression(pattern_expr)?;
                                                if let Some(subject_ty) = subject_expr.result
                                                    && rhs.result != Some(subject_ty)
                                                {
                                                    self.coerce_literal_expression(
                                                        pattern_expr,
                                                        &mut rhs,
                                                        subject_ty,
                                                    );
                                                }
                                                let condition_scalar = match subject_expr.result {
                                                    Some(ValueType::Scalar(scalar, _))
                                                        if scalar.is_boolean() =>
                                                    {
                                                        scalar
                                                    }
                                                    _ => ScalarType::UnsizedBoolean,
                                                };
                                                Expression::new(
                                                    ExpressionKind::Strict {
                                                        operation: Strict::Equal,
                                                        policy: None,
                                                        left: std::sync::Arc::new(
                                                            subject_expr.clone(),
                                                        ),
                                                        right: std::sync::Arc::new(rhs),
                                                    },
                                                    Some(ValueType::plain(condition_scalar)),
                                                    arm_origin,
                                                )
                                            }
                                        }
                                    };
                                    Some(cond_expr)
                                }
                                Some(MatchPattern::Destructure(binding))
                                    if !binding.head.is_valid()
                                        && binding.subject_binding.is_valid() =>
                                {
                                    self.bind_scalar_pattern(
                                        binding.subject_binding,
                                        &subject_expr,
                                    )?;
                                    self.combine_optional_guards(None, binding.guard, arm_origin)?
                                }
                                Some(MatchPattern::Destructure(_)) => {
                                    self.saved_subjects.truncate(saved_subjects_len);
                                    let mut error = Unserved::Transition(
                                        "destructure pattern on scalar dispatch",
                                    )
                                    .at_machine(self.machine_id);
                                    error.source_span = arm_origin.span();
                                    return Err(error);
                                }
                            };
                            let condition = match arm.guard {
                                TransitionGuardNode::Always => pattern,
                                TransitionGuardNode::When(handle) => {
                                    self.combine_optional_guards(pattern, handle, arm_origin)?
                                }
                            };
                            match condition {
                                Some(expr) if is_last => ArmGuard::Final(expr),
                                Some(expr) => ArmGuard::When(expr),
                                None => ArmGuard::Always,
                            }
                        };
                        let target = self.lower_transition_target(arm.target)?;
                        self.scope.name_slots.truncate(saved_names);
                        self.scope.symbol_slots.truncate(saved_symbols);
                        let unconditional = matches!(guard, ArmGuard::Always);
                        self.saved_subjects.truncate(saved_subjects_len);
                        self.label_transition_arm(arm.source_span, &arm.patterns, arm.guard);
                        out.push(Statement::Arm {
                            guard,
                            target,
                            source: arm_origin,
                        });
                        if unconditional {
                            break;
                        }
                    }
                    return Ok(());
                }
                // Multi-subject dispatch: evaluate all subjects once, then lower each arm's
                // per-subject patterns into a conjoined guard + payload bindings.
                let mut lowered_subjects = Vec::with_capacity(subjects.len());
                for (position, subject_handle) in subjects.into_iter().enumerate() {
                    let mut subject_expr = self.lower_suspension_root(subject_handle)?;
                    if !matches!(subject_expr.kind, ExpressionKind::Slot(_))
                        && let Some(subject_type) = subject_expr.result
                    {
                        let temp_slot = self.scope.push_local(
                            subject_type,
                            None,
                            format!("__dispatch_subject_{}", self.scope.slot_count()),
                        );
                        out.push(if is_place_expression(&subject_expr) {
                            Statement::Observe {
                                slot: temp_slot,
                                value: subject_expr,
                                home: None,
                            }
                        } else {
                            Statement::Bind {
                                slot: temp_slot,
                                value: subject_expr,
                            }
                        });
                        subject_expr = Expression::new(
                            ExpressionKind::Slot(temp_slot),
                            Some(subject_type),
                            SourceOrigin::of(dispatch.source_span),
                        );
                    }
                    if let Some(ValueType::Record(record, _, _)) = subject_expr.result {
                        subject_expr = self
                            .project_sum_subject(
                                subject_expr,
                                record,
                                dispatch.arms.iter().filter_map(|arm| {
                                    arm.patterns.get(position).map(|slot| slot.pattern)
                                }),
                            )
                            .0;
                    }
                    lowered_subjects.push(subject_expr);
                }
                let col_domains: Vec<Option<usize>> = lowered_subjects
                    .iter()
                    .map(|subject| match subject.result {
                        Some(ValueType::Record(record_id, _, _)) => self
                            .context
                            .records
                            .get(record_id)
                            .and_then(|rec| match &rec.shape {
                                StorageShape::Sum(cases) => Some(cases.len()),
                                _ => None,
                            }),
                        Some(ValueType::Scalar(
                            ScalarType::UnsizedBoolean | ScalarType::BooleanBits(_),
                            _,
                        )) => Some(2),
                        _ => None,
                    })
                    .collect();
                if col_domains.iter().any(Option::is_some) {
                    let mut matrix: Vec<Vec<Option<usize>>> =
                        Vec::with_capacity(dispatch.arms.len());
                    for arm in dispatch.arms.iter() {
                        let mut row = Vec::with_capacity(lowered_subjects.len());
                        for (subject_index, subject) in lowered_subjects.iter().enumerate() {
                            let pat = arm.patterns.get(subject_index).map(|slot| slot.pattern);
                            let cell = match (pat, subject.result) {
                                (
                                    Some(MatchPattern::Destructure(destructure)),
                                    Some(ValueType::Record(record_id, _, _)),
                                ) if destructure.head.is_valid()
                                    && !destructure.subject_binding.is_valid() =>
                                {
                                    self.resolve_case_index(record_id, destructure.head).ok()
                                }
                                (
                                    Some(MatchPattern::Value(expr_handle)),
                                    Some(ValueType::Record(record_id, _, _)),
                                ) => self.resolve_case_index(record_id, expr_handle).ok(),
                                (
                                    Some(MatchPattern::Value(expr_handle)),
                                    Some(ValueType::Scalar(
                                        ScalarType::UnsizedBoolean | ScalarType::BooleanBits(_),
                                        _,
                                    )),
                                ) => {
                                    match self.context.syntax.expressions.expression(expr_handle) {
                                        ExpressionNode::Boolean(false) => Some(0),
                                        ExpressionNode::Boolean(true) => Some(1),
                                        _ => None,
                                    }
                                }
                                _ => None,
                            };
                            row.push(cell);
                        }
                        matrix.push(row);
                    }
                    fn matrix_is_exhaustive(
                        rows: &[Vec<Option<usize>>],
                        domains: &[Option<usize>],
                    ) -> bool {
                        if rows.is_empty() {
                            return false;
                        }
                        let Some((&first_domain, rest_domains)) = domains.split_first() else {
                            return true;
                        };
                        if rows
                            .iter()
                            .all(|row| row.first().copied().flatten().is_none())
                        {
                            let narrowed: Vec<Vec<Option<usize>>> =
                                rows.iter().map(|row| row[1..].to_vec()).collect();
                            return matrix_is_exhaustive(&narrowed, rest_domains);
                        }
                        match first_domain {
                            Some(ctor_count) => (0..ctor_count).all(|ctor| {
                                let specialized: Vec<Vec<Option<usize>>> = rows
                                    .iter()
                                    .filter(|row| {
                                        !row.first()
                                            .copied()
                                            .flatten()
                                            .is_some_and(|tag| tag != ctor)
                                    })
                                    .map(|row| row[1..].to_vec())
                                    .collect();
                                matrix_is_exhaustive(&specialized, rest_domains)
                            }),
                            None => {
                                let wildcards: Vec<Vec<Option<usize>>> = rows
                                    .iter()
                                    .filter(|row| row.first().copied().flatten().is_none())
                                    .map(|row| row[1..].to_vec())
                                    .collect();
                                matrix_is_exhaustive(&wildcards, rest_domains)
                            }
                        }
                    }
                    if !matrix_is_exhaustive(&matrix, &col_domains) {
                        let (machine_name, state_name) = self
                            .context
                            .machine_plan(self.machine_id)
                            .and_then(|plan| {
                                let decl = self.context.machine_decl(plan.source)?;
                                let machine_label =
                                    decl.name.as_str(self.context.syntax).to_owned();
                                let state_label = self
                                    .context
                                    .syntax
                                    .items
                                    .state_handles(decl.states)
                                    .get(plan.state_index)
                                    .map(|&state_handle| {
                                        self.context
                                            .syntax
                                            .items
                                            .state(state_handle)
                                            .name
                                            .as_str(self.context.syntax)
                                            .to_owned()
                                    })
                                    .unwrap_or_else(|| "entry".to_owned());
                                Some((machine_label, state_label))
                            })
                            .unwrap_or_else(|| ("machine".to_owned(), "entry".to_owned()));
                        return Err(crate::reject(
                            self.machine_id,
                            SourceOrigin::of(dispatch.source_span),
                            format!(
                                "transition pattern matrix in `{machine_name}::{state_name}` is not exhaustive"
                            ),
                        ));
                    }
                }
                self.lower_ordered_arms(&dispatch.arms, &lowered_subjects, out)
            }
            StatementNode::RootBinding(root_binding_handle) => {
                let root_binding = syntax.statements.root_binding(*root_binding_handle);
                let slot_path = root_binding
                    .slot
                    .iter()
                    .map(|ident| ident.as_str(self.context.syntax))
                    .collect::<Vec<_>>()
                    .join("::");
                let implementation_path = root_binding
                    .implementation
                    .iter()
                    .map(|ident| ident.as_str(self.context.syntax))
                    .collect::<Vec<_>>()
                    .join("::");
                let call_origin = SourceOrigin::of(root_binding.source_span);
                super::super::build_ops::emit_root_binding(
                    self,
                    root_binding.receiver,
                    slot_path,
                    implementation_path,
                    root_binding.implementation_operand,
                    root_binding.source_span,
                    call_origin,
                    out,
                )
            }
            &StatementNode::Assembly(assembly_handle) => {
                let graph = self
                    .context
                    .syntax
                    .statements
                    .assembly(assembly_handle)
                    .clone();
                let raw_blocks = self
                    .context
                    .syntax
                    .statements
                    .assembly_blocks(graph.blocks)
                    .to_vec();
                let block_labels: Vec<String> = raw_blocks
                    .iter()
                    .map(|block| block.label.as_str(self.context.syntax).to_owned())
                    .collect();
                let mut lowered_blocks = Vec::with_capacity(raw_blocks.len());
                for (block_index, block) in raw_blocks.iter().enumerate() {
                    let instr_handles: Vec<StatementHandle> = self
                        .context
                        .syntax
                        .statements
                        .assembly_instructions(block.instructions)
                        .to_vec();
                    let mut block_stmts = Vec::with_capacity(instr_handles.len());
                    for instr_handle in instr_handles {
                        self.lower_statement(instr_handle, false, &mut block_stmts)?;
                    }
                    let exit = match &block.exit {
                        syntax_trees::statement::AssemblyExit::Fallthrough
                        | syntax_trees::statement::AssemblyExit::Adjacent
                        | syntax_trees::statement::AssemblyExit::EnclosingTransition => {
                            AssemblyGraphExit::Fallthrough
                        }
                        syntax_trees::statement::AssemblyExit::Return => AssemblyGraphExit::Return,
                        syntax_trees::statement::AssemblyExit::PrivilegeExit => {
                            AssemblyGraphExit::PrivilegeExit
                        }
                        syntax_trees::statement::AssemblyExit::Jump(target_ident) => {
                            let target_name = target_ident.as_str(self.context.syntax);
                            let target_index = block_labels
                                .iter()
                                .position(|label| label == target_name)
                                .unwrap_or(block_index);
                            AssemblyGraphExit::Jump(target_index)
                        }
                        syntax_trees::statement::AssemblyExit::ZeroFlag(target_ident, when_set) => {
                            let target_name = target_ident.as_str(self.context.syntax);
                            let target_index = block_labels
                                .iter()
                                .position(|label| label == target_name)
                                .unwrap_or(block_index);
                            let zf_slot = self.scope.push_local(
                                ValueType::plain(ScalarType::BooleanBits(
                                    semantic_vocabulary::BooleanWidth::BYTE,
                                )),
                                None,
                                format!("__zf_{block_index}"),
                            );
                            AssemblyGraphExit::ZeroFlag {
                                zf_slot,
                                target: target_index,
                                when_set: *when_set,
                            }
                        }
                    };
                    lowered_blocks.push(AssemblyGraphBlock {
                        label: std::sync::Arc::from(block_labels[block_index].as_str()),
                        requires: std::sync::Arc::from([]),
                        ranking: None,
                        statements: std::sync::Arc::from(block_stmts),
                        ensures: std::sync::Arc::from([]),
                        exit,
                        source: SourceOrigin::of(block.label.source_span()),
                    });
                }
                out.push(Statement::AssemblyGraph {
                    hardware_entry: None,
                    scratch_slots: std::sync::Arc::from([]),
                    hardware_registers: std::sync::Arc::from([]),
                    scalar_clause_slots: std::sync::Arc::from([]),
                    structural_clause_slots: std::sync::Arc::from([]),
                    result_type: if is_tail { self.result_type } else { None },
                    blocks: std::sync::Arc::from(lowered_blocks),
                    source: SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                });
                Ok(())
            }
            &StatementNode::AuthoredAssembly(authored_handle) => {
                super::super::authored_assembly::lower_authored_assembly(
                    self,
                    authored_handle,
                    is_tail,
                    out,
                )
            }
            StatementNode::AssemblyFact(_) => Ok(()),
        }
    }

    fn domain_value_pattern_name(
        &self,
        pattern_expression: syntax_trees::expression::ExpressionHandle,
    ) -> Option<String> {
        let ExpressionNode::Name { members, .. } = self
            .context
            .syntax
            .expressions
            .expression(pattern_expression)
        else {
            return None;
        };
        let parts = self
            .context
            .syntax
            .expressions
            .identifier_path_members(*members);
        if parts.is_empty() {
            return None;
        }
        Some(
            parts
                .iter()
                .map(|ident| ident.as_str(self.context.syntax))
                .collect::<Vec<_>>()
                .join("::"),
        )
    }

    fn is_domain_value_pattern(
        &self,
        pattern_expression: syntax_trees::expression::ExpressionHandle,
    ) -> bool {
        self.domain_value_pattern_name(pattern_expression)
            .is_some_and(|domain_name| {
                self.context
                    .domain_definition_by_name(&domain_name)
                    .is_some()
            })
    }

    fn lower_domain_value_pattern_predicate(
        &mut self,
        subject_expr: &Expression,
        pattern_expression: syntax_trees::expression::ExpressionHandle,
        arm_origin: SourceOrigin,
    ) -> Checked<Option<Expression>> {
        let Some(domain_name) = self.domain_value_pattern_name(pattern_expression) else {
            return Ok(None);
        };
        self.lower_domain_membership_predicate(
            subject_expr.clone(),
            &domain_name,
            arena::HandleSpan::empty(),
            arm_origin,
        )
    }

    fn bind_dispatch_subject(
        &mut self,
        subject: Expression,
        source: SourceOrigin,
        out: &mut Vec<Statement>,
    ) -> Expression {
        let Some(subject_type) = subject.result else {
            return subject;
        };
        if matches!(subject.kind, ExpressionKind::Slot(_)) {
            return subject;
        }
        let slot = self.scope.push_local(
            subject_type,
            None,
            format!("__dispatch_subject_{}", self.scope.slot_count()),
        );
        out.push(Statement::Bind {
            slot,
            value: subject,
        });
        Expression::new(ExpressionKind::Slot(slot), Some(subject_type), source)
    }

    pub(super) fn lower_transition_target(
        &mut self,
        target_handle: syntax_trees::statement::TransitionTargetHandle,
    ) -> Checked<Target> {
        if !target_handle.is_valid() {
            return Ok(Target::Unit);
        }
        let target_node = self
            .context
            .syntax
            .statements
            .transition_target(target_handle)
            .clone();
        match target_node {
            TransitionTargetNode::Terminal => Ok(Target::Unit),
            TransitionTargetNode::Value(expr_handle) => {
                if !expr_handle.is_valid() {
                    return Ok(Target::Unit);
                }
                let mut expr = self.lower_expression_into(
                    expr_handle,
                    self.return_type,
                    self.result_type,
                    true,
                )?;
                if let Some(expected_ret) = self
                    .signatures
                    .get(self.machine_id)
                    .and_then(|sig| sig.result)
                    && expr.result != Some(expected_ret)
                {
                    self.coerce_literal_expression(expr_handle, &mut expr, expected_ret);
                }
                if expr.result.is_none()
                    && matches!(
                        &expr.kind,
                        ExpressionKind::Block {
                            statements,
                            value: None,
                        } if statements.is_empty()
                    )
                {
                    Ok(Target::Unit)
                } else {
                    if let Some(result) = self.result_type {
                        self.reject_local_borrow_escape(None, result, &expr)?;
                    }
                    Ok(Target::Value(self.wrap_returned_reference(expr)))
                }
            }
            TransitionTargetNode::Named(expr_handle) => {
                if !expr_handle.is_valid() {
                    return Ok(Target::Unit);
                }
                // If the target is a bare state name (zero-arg transition to another state
                // in this machine), emit a call to that state's MachineId so Stage 05's
                // component analysis folds state cycles into canonical loops.
                if let ExpressionNode::Name { members, .. } =
                    *self.context.syntax.expressions.expression(expr_handle)
                {
                    let state_name = self
                        .context
                        .syntax
                        .expressions
                        .identifier_path_members(members)
                        .last()
                        .map(|ident| ident.as_str(self.context.syntax).to_owned());
                    if let Some(name) = state_name
                        && let Some(symbol) = self
                            .context
                            .resolved
                            .expression_symbol(self.context.dense_index, expr_handle)
                        && let Some(state_machine_id) =
                            self.context
                                .state_machine_for(self.source, self.active_spec, symbol)
                    {
                        let result_type = self.expression_value_type(expr_handle)?;
                        let source = self.origin_for_expression(expr_handle);
                        let span = self.context.syntax.expressions.source_span(expr_handle);
                        self.collected_calls.push(SideTableCallSite {
                            machine: self.machine_id,
                            path: std::sync::Arc::from(name),
                            span,
                        });
                        let call_expression = Expression::new(
                            ExpressionKind::Call {
                                callee: CallTarget::Machine(state_machine_id),
                                required_contract: None,
                                static_reach_binding: None,
                                static_reach_arguments: std::sync::Arc::from([]),
                                forwarded_binders: std::sync::Arc::from([]),
                                proof_arguments: std::sync::Arc::from([]),
                                arguments: std::sync::Arc::from([]),
                                designated: None,
                            },
                            result_type,
                            source,
                        );
                        return Ok(Target::Value(call_expression));
                    }
                }
                let expr = self.lower_suspension_root(expr_handle)?;
                if expr.result.is_none()
                    && matches!(
                        &expr.kind,
                        ExpressionKind::Block {
                            statements,
                            value: None,
                        } if statements.is_empty()
                    )
                {
                    Ok(Target::Unit)
                } else {
                    if let Some(result) = self.result_type {
                        self.reject_local_borrow_escape(None, result, &expr)?;
                    }
                    Ok(Target::Value(self.wrap_returned_reference(expr)))
                }
            }
        }
    }
}

pub(super) fn wrap_target_with_bindings(
    bindings: Vec<Statement>,
    target: Target,
    origin: SourceOrigin,
) -> Target {
    if bindings.is_empty() {
        return target;
    }
    match target {
        Target::Value(value_expression) => {
            let result = value_expression.result;
            Target::Value(Expression::new(
                ExpressionKind::Block {
                    statements: std::sync::Arc::from(bindings),
                    value: Some(std::sync::Arc::new(value_expression)),
                },
                result,
                origin,
            ))
        }
        Target::Unit => Target::Value(Expression::new(
            ExpressionKind::Block {
                statements: std::sync::Arc::from(bindings),
                value: None,
            },
            None,
            origin,
        )),
        Target::Crash(cause) => Target::Crash(cause),
        Target::AssemblyReturn(view, expression) => Target::AssemblyReturn(view, expression),
    }
}

pub(super) fn lower_crash_cause(cause: SyntaxCrashCause) -> CrashCause {
    match cause {
        SyntaxCrashCause::Trap => CrashCause::Trap,
        SyntaxCrashCause::Abort => CrashCause::Abort,
    }
}
