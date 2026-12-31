// Support for `bodies`: lowers match expressions, destructuring patterns,
// sum-case exclusion checks, and executable domain-membership predicates.

use super::*;

impl<'a, 'ctx> BodyLowerer<'a, 'ctx> {
    // Written expressions and proof facts own their paths in different arenas.
    // Once resolved, the subject and predicate have identical executable semantics.
    pub(super) fn lower_membership(
        &mut self,
        symbol: Option<symbol_resolved_trees::side_table::SymbolId>,
        value: ExpressionHandle,
        members: &[syntax_trees::identifier::Identifier],
        arguments: arena::HandleSpan<syntax_trees::types::TypeReferenceHandle>,
        source: SourceOrigin,
    ) -> Checked<Expression> {
        let syntax = self.context.syntax;
        let subject = self.lower_expression(value)?;
        let path = members
            .iter()
            .map(|member| member.as_str(syntax))
            .collect::<Vec<_>>()
            .join("::");
        if let Some(ValueType::Record(record, _, _)) = subject.result {
            let target_record = match self.context.records.get(record).map(|entry| &entry.shape) {
                Some(StorageShape::Reference { referent, .. }) => *referent,
                _ => record,
            };
            if arguments.is_empty()
                && let Some(case) = self.context.case_index(target_record, symbol, &path)
            {
                let (projected_subject, _) = self.project_record(subject, record);
                return Ok(Expression::new(
                    ExpressionKind::IsCase {
                        subject: std::sync::Arc::new(projected_subject),
                        case,
                    },
                    Some(ValueType::plain(ScalarType::BooleanBits(
                        semantic_vocabulary::BooleanWidth::BYTE,
                    ))),
                    source,
                ));
            }
        }
        if let Some(item) = symbol.and_then(|symbol| self.context.item_for_symbol(symbol.raw()))
            && let syntax_trees::item::Item::Domain(domain) = syntax.items.item(item)
        {
            return self
                .lower_selected_domain_predicate(subject, &path, arguments, source, domain)?
                .ok_or_else(|| {
                    Unserved::Expression("unresolved membership predicate")
                        .at_machine(self.machine_id)
                });
        }
        if let Some(predicate) =
            self.lower_domain_membership_predicate(subject, &path, arguments, source)?
        {
            return Ok(predicate);
        }
        if arguments.is_empty() && self.context.is_declared_domain_name(&path) {
            // Built-in arithmetic policies impose no value predicate.
            return Ok(Expression::new(
                ExpressionKind::Boolean(true),
                Some(ValueType::plain(ScalarType::BooleanBits(
                    semantic_vocabulary::BooleanWidth::BYTE,
                ))),
                source,
            ));
        }
        Err(
            Unserved::Expression("unknown sum case or domain in membership expression")
                .at_machine(self.machine_id),
        )
    }

    pub(super) fn lower_domain_membership_predicate(
        &mut self,
        subject: Expression,
        domain_name: &str,
        arguments: arena::HandleSpan<syntax_trees::types::TypeReferenceHandle>,
        source: SourceOrigin,
    ) -> Checked<Option<Expression>> {
        let Some(domain_def) = self.context.domain_definition_by_name(domain_name) else {
            return Ok(None);
        };
        self.lower_selected_domain_predicate(subject, domain_name, arguments, source, domain_def)
    }

    fn lower_selected_domain_predicate(
        &mut self,
        subject: Expression,
        domain_name: &str,
        arguments: arena::HandleSpan<syntax_trees::types::TypeReferenceHandle>,
        source: SourceOrigin,
        domain_def: &'ctx syntax_trees::item::DomainDefinition,
    ) -> Checked<Option<Expression>> {
        if let Some(ValueType::Record(record_id, _, _)) = subject.result {
            let mut carrier_record = match self.context.records.get(record_id).map(|row| &row.shape)
            {
                Some(StorageShape::Reference { referent, .. }) => *referent,
                _ => record_id,
            };
            if let Some(layout_rec) = self
                .context
                .layout_storage_records
                .iter()
                .find(|entry| entry.record_id == carrier_record)
            {
                carrier_record = layout_rec.schema_record_id;
            }
            let subject_owner = self
                .context
                .record_metadata_for(carrier_record)
                .and_then(|meta| meta.owner);
            let domain_target = self
                .context
                .resolved
                .type_symbol(self.context.dense_index, domain_def.target_type);
            if let (Some(subject_owner), Some(domain_target)) = (subject_owner, domain_target)
                && subject_owner != domain_target
            {
                let carrier_name = self
                    .context
                    .format_schema_type_reference(domain_def.target_type);
                return Err(crate::reject(
                    self.machine_id,
                    source,
                    format!("domain `{domain_name}` requires carrier `{carrier_name}`"),
                ));
            }
        }
        let restricted_policy = domain_def
            .access_policy
            .as_deref()
            .is_some_and(|access_policy| !self.access_policy_is_unrestricted(access_policy));
        let domain_instance = if restricted_policy {
            // A test may be the only use of a policy in the program.
            // Register its concrete carrier without granting membership.
            let applications = {
                let ctx = self.context.as_mut_or_defer(self.machine_id)?;
                super::super::access::application_for_definition(
                    ctx,
                    self.machine_id,
                    domain_def,
                    subject.result,
                    false,
                    arguments,
                    self.spec_type_args,
                )?
            };
            let mut instances = applications.members();
            let Some(instance) = instances.next() else {
                return Err(self.index_error());
            };
            if instances.next().is_some() {
                return Err(self.index_error());
            }
            Some(instance)
        } else {
            None
        };
        let subject_for_membership = restricted_policy.then(|| subject.clone());
        let syntax = self.context.syntax;
        let mut indices = Vec::new();
        if !arguments.is_empty() {
            let parameters = syntax.items.type_parameters(domain_def.type_parameters);
            let actuals = syntax.type_references.type_reference_handles(arguments);
            if parameters.len() != actuals.len() {
                return Err(self.index_error());
            }
            for (parameter, &actual) in parameters.iter().zip(actuals) {
                let syntax_trees::item::TypeParameterKind::Const { type_reference } =
                    parameter.kind
                else {
                    return Err(self.index_error());
                };
                let syntax_trees::types::TypeReferenceNode::ConstExpression(handle) =
                    *syntax.type_references.type_reference(actual)
                else {
                    return Err(self.index_error());
                };
                let integer = self
                    .context
                    .type_reference_type(type_reference)
                    .and_then(|ty| self.context.integer_type(ty))
                    .ok_or_else(|| self.index_error())?;
                let expected = ValueType::plain(ScalarType::Integer(integer));
                let mut value = self.lower_expression(handle)?;
                self.coerce_literal_expression(handle, &mut value, expected);
                if value.result != Some(expected)
                    || !matches!(
                        value.kind,
                        ExpressionKind::Integer(_) | ExpressionKind::WideInteger(_)
                    )
                {
                    return Err(self.index_error());
                }
                indices.push((parameter.name.as_str(syntax), value));
            }
        }
        let domain_facts = syntax.items.proof_facts(domain_def.facts);
        let predicate = if domain_facts.is_empty() {
            if domain_def.access_policy.is_none() {
                let nominal_match = if let Some(ValueType::Record(record_id, qualification, _)) =
                    subject.result
                    && let Some(domain_sym) =
                        super::super::access::domain_symbol(&self.context, domain_def)
                            .and_then(symbol_resolved_trees::side_table::SymbolId::new)
                    && let Some(nominal_domain) = self.context.nominal_instance(
                        self.machine_id,
                        record_id,
                        domain_sym,
                        arena::HandleSpan::empty(),
                        self.spec_type_args,
                    )? {
                    Some(qualification.domains.contains(nominal_domain))
                } else {
                    None
                };
                if let Some(is_member) = nominal_match {
                    return Ok(Some(Expression::new(
                        ExpressionKind::Boolean(is_member),
                        Some(ValueType::plain(ScalarType::BooleanBits(
                            semantic_vocabulary::BooleanWidth::BYTE,
                        ))),
                        source,
                    )));
                }
                return Err(Unserved::Expression(
                    "nominal domain membership without lowered carrier facts",
                )
                .at_machine(self.machine_id));
            }
            Some(Expression::new(
                ExpressionKind::Boolean(true),
                Some(ValueType::plain(ScalarType::BooleanBits(
                    semantic_vocabulary::BooleanWidth::BYTE,
                ))),
                source,
            ))
        } else {
            let name = domain_def.name.as_str(syntax);
            if self.active_domains.contains(&name) || self.active_domains.len() >= 64 {
                return Err(Unserved::Expression(
                    "recursive or excessive domain membership expansion",
                )
                .at_machine(self.machine_id));
            }
            self.active_domains.push(name);
            let previous_self = self
                .self_substitution
                .replace(DomainSubstitution { subject, indices });
            let lowered = domain_facts.iter().try_fold(None, |combined, fact| {
                let predicate = match fact {
                    syntax_trees::item::ProofFact::Expression(expression) => {
                        self.lower_expression(*expression)?
                    }
                    syntax_trees::item::ProofFact::Membership(inner) => self.lower_membership(
                        syntax
                            .items
                            .identifier_path_members(inner.domain)
                            .last()
                            .and_then(|member| self.context.proof_symbol(member.source_span())),
                        inner.value,
                        syntax.items.identifier_path_members(inner.domain),
                        inner.domain_arguments,
                        source,
                    )?,
                };
                Ok(conjoin_optional_conditions(
                    combined,
                    Some(predicate),
                    source,
                ))
            });
            self.self_substitution = previous_self;
            self.active_domains.pop();
            lowered?
        };
        if let (Some(domain), Some(tested_subject), Some(predicate)) =
            (domain_instance, subject_for_membership, predicate.as_ref())
        {
            return Ok(Some(Expression::new(
                ExpressionKind::TestMembership {
                    subject: std::sync::Arc::new(tested_subject),
                    domain,
                    predicate: std::sync::Arc::new(predicate.clone()),
                },
                Some(ValueType::plain(ScalarType::BooleanBits(
                    semantic_vocabulary::BooleanWidth::BYTE,
                ))),
                source,
            )));
        }
        Ok(predicate)
    }

    // Preserve the callee's declared result for termination checking. An
    // expression coerced from an empty type supplies no value to a block or join.
    pub(super) fn normal_result(
        &self,
        handle: ExpressionHandle,
        value: &Expression,
    ) -> Option<ValueType> {
        let result = value.result?;
        let coercion = self
            .context
            .dense_index
            .expression_slot(handle)
            .and_then(|slot| self.context.typed.coercion_for_expression(slot));
        match coercion.map(|entry| entry.kind) {
            Some(typed_trees::side_table::CoercionKind::NeverToExpected) => None,
            _ => Some(result),
        }
    }

    pub(super) fn format_pattern_label(&self, pattern: MatchPattern) -> String {
        let syntax = self.context.syntax;
        match pattern {
            MatchPattern::Wildcard => String::from("_"),
            MatchPattern::Value(expr) => format_pattern_expr_label(syntax, expr),
            MatchPattern::Destructure(destructure) => {
                if destructure.head.is_valid() {
                    format_pattern_expr_label(syntax, destructure.head)
                } else if destructure.subject_binding.is_valid() {
                    format_pattern_expr_label(syntax, destructure.subject_binding)
                } else {
                    String::from("_")
                }
            }
        }
    }

    pub(super) fn label_match_arm(
        &mut self,
        arm_value: &Expression,
        patterns: &[MatchPattern],
        guard: ExpressionHandle,
    ) {
        let SourceOrigin::Authored(span) = arm_value.source else {
            return;
        };
        let parts: Vec<String> = patterns
            .iter()
            .map(|&pattern| self.format_pattern_label(pattern))
            .collect();
        let label = match parts.as_slice() {
            [] if guard.is_valid() => format_pattern_expr_label(self.context.syntax, guard),
            [] => String::from("_"),
            [one] => one.clone(),
            _ => format!("({})", parts.join(", ")),
        };
        self.names
            .push_arm(span, &format!("the `{label}` arm of a match"));
    }

    pub(super) fn label_transition_arm(
        &mut self,
        arm_span: source_text::SourceSpan,
        patterns: &[syntax_trees::statement::DispatchPattern],
        guard: syntax_trees::statement::TransitionGuardNode,
    ) {
        let label = if patterns.is_empty() {
            match guard {
                syntax_trees::statement::TransitionGuardNode::Always => {
                    String::from("the `_` arm of a transition")
                }
                syntax_trees::statement::TransitionGuardNode::When(expr) => {
                    let rendered = format_pattern_expr_label(self.context.syntax, expr);
                    format!("the `{rendered}` arm of a transition")
                }
            }
        } else {
            let parts: Vec<String> = patterns
                .iter()
                .map(|pat| self.format_pattern_label(pat.pattern))
                .collect();
            let rendered = match parts.as_slice() {
                [one] => one.clone(),
                _ => format!("({})", parts.join(", ")),
            };
            format!("the `{rendered}` arm of a transition")
        };
        self.names.push_arm(arm_span, &label);
    }

    pub(super) fn constant_specialization_boolean(
        &self,
        syntax_expression: ExpressionHandle,
        lowered: &Expression,
    ) -> Option<bool> {
        if self.spec_type_args.is_empty() {
            return None;
        }
        if let ExpressionKind::Boolean(value) = lowered.kind {
            return Some(value);
        }
        if !self.syntax_expr_mentions_machine_generic(syntax_expression) {
            return None;
        }
        eval_pure_constant_boolean(lowered)
    }

    pub(super) fn syntax_expr_mentions_machine_generic(&self, handle: ExpressionHandle) -> bool {
        if !handle.is_valid() {
            return false;
        }
        let Some(machine_decl) = self.context.machine_decl(self.source) else {
            return false;
        };
        let parameters = self
            .context
            .syntax
            .items
            .type_parameters(machine_decl.type_parameters);
        if parameters.is_empty() {
            return false;
        }
        let parameter_names: Vec<&str> = parameters
            .iter()
            .map(|parameter| parameter.name.as_str(self.context.syntax))
            .collect();
        expr_mentions_any_name(self.context.syntax, handle, &parameter_names)
    }

    pub(super) fn complementary_boolean_patterns(
        &self,
        first: MatchPattern,
        second: MatchPattern,
    ) -> bool {
        let expressions = &self.context.syntax.expressions;
        match (first, second) {
            (MatchPattern::Value(first), MatchPattern::Value(second)) => matches!(
                (
                    expressions.expression(first),
                    expressions.expression(second)
                ),
                (
                    ExpressionNode::Boolean(true),
                    ExpressionNode::Boolean(false)
                ) | (
                    ExpressionNode::Boolean(false),
                    ExpressionNode::Boolean(true)
                )
            ),
            (MatchPattern::Value(first), MatchPattern::Wildcard) => {
                matches!(expressions.expression(first), ExpressionNode::Boolean(_))
            }
            _ => false,
        }
    }

    // Formal loans already expose the sum. For a stored loan, use the same
    // referent for the case test and every payload read. A wildcard or a
    // binding of the whole reference does not itself inspect a case.
    pub(super) fn project_sum_subject(
        &self,
        subject: Expression,
        record: semantic_vocabulary::StructuralTypeId,
        mut patterns: impl Iterator<Item = MatchPattern>,
    ) -> (Expression, semantic_vocabulary::StructuralTypeId) {
        if let Some(StorageShape::Reference { referent, .. }) =
                self.context.records.get(record).map(|row| &row.shape)
            && self
                .context
                .record_metadata_for(*referent)
                .is_some_and(|metadata| !metadata.case_names.is_empty())
            && patterns.any(|pattern| match pattern {
                MatchPattern::Wildcard => false,
                MatchPattern::Destructure(pattern) => pattern.head.is_valid(),
                MatchPattern::Value(head) => self.context
                    .effective_expression_symbol(self.active_spec, head)
                    .and_then(|symbol| self.context.resolved.variant_owner(symbol))
                    .is_some() || matches!(
                        self.context.syntax.expressions.expression(head),
                        ExpressionNode::Name { application: Some(applied), .. } if applied.member.is_valid()
                    ),
            })
        {
            return self.project_record(subject, record);
        }
        (subject, record)
    }

    /// A written borrow of a sum initially carries the type of the place.
    /// Capture the reference descriptor, then project the sum for case tests.
    /// Both kinds of dispatch must keep the original loan and its access.
    pub(super) fn prepare_record_subject(
        &mut self,
        subject: &mut Expression,
    ) -> Checked<Option<language_core::ReferenceAccess>> {
        let ExpressionKind::Borrow { access, place, .. } = &subject.kind else {
            return Ok(None);
        };
        let Some(ty @ ValueType::Record(_, _, regions)) = subject.result else {
            return Ok(None);
        };
        if *access == language_core::ReferenceAccess::WriteOnly {
            return Err(crate::reject(
                self.machine_id,
                subject.source,
                "reference capture of a write-only borrow",
            ));
        }
        if *access == language_core::ReferenceAccess::Mutable
            && !self.writable_window_backing(place)
        {
            return Err(crate::reject(
                self.machine_id,
                subject.source,
                "cannot borrow immutable or shared storage mutably",
            ));
        }
        let descriptor = self.context.intern_reference_record(
            self.machine_id,
            ty,
            crate::lower::places::borrowed_access(*access),
        )?;
        subject.result = Some(ValueType::Record(descriptor, ty.qualification(), regions));
        Ok(Some(*access))
    }

    pub(super) fn lower_match_expression(
        &mut self,
        match_handle: ExpressionHandle,
        match_expr: syntax_trees::expression::TableMatchExpression,
        destination: syntax_trees::types::TypeReferenceHandle,
        expected: Option<ValueType>,
        result_type: Option<ValueType>,
        source: SourceOrigin,
    ) -> Checked<Expression> {
        let capture_handles: Vec<Handle<MatchSubjectCapture>> = self
            .context
            .syntax
            .expressions
            .match_captures(match_expr)
            .to_vec();
        let arm_rows = self
            .context
            .syntax
            .expressions
            .match_arms(match_expr.arms)
            .to_vec();

        let saved_subjects_checkpoint = self.saved_subjects.len();
        let mut lowered_subjects = Vec::with_capacity(capture_handles.len());
        for (position, capture_handle) in capture_handles.iter().enumerate() {
            let subject_handle = self
                .context
                .syntax
                .expressions
                .match_subject(*capture_handle)
                .subject;
            let mut value = self.lower_expression(subject_handle)?;
            self.prepare_record_subject(&mut value)?;
            if let Some(ValueType::Record(record, _, _)) = value.result {
                value = self
                    .project_sum_subject(
                        value,
                        record,
                        arm_rows.iter().filter_map(|arm| {
                            self.context
                                .syntax
                                .expressions
                                .match_patterns(arm.patterns)
                                .get(position)
                                .copied()
                        }),
                    )
                    .0;
            }
            let operand = MatchOperand {
                capture: arena::Handle::from_parts(
                    capture_handle.arena_index(),
                    capture_handle.generation(),
                ),
                value,
            };
            self.saved_subjects
                .push((*capture_handle, saved_match_subject(&operand)));
            lowered_subjects.push(operand);
        }

        let mut arms = Vec::new();
        let mut default = None;
        // Keep ordinary rows for diagnostics and result typing. Static type
        // equations below restrict which values exist in this specialization.
        let mut push_arm = |selector: Option<Selector>, value: Expression| {
            if default.is_none() {
                match selector {
                    Some(selector) => arms.push((selector, value)),
                    None => default = Some(std::sync::Arc::new(value)),
                }
            }
        };
        let mut inferred_result: Option<ValueType> = None;
        // Arm values inherit the match destination, just like a block tail.
        // Applied names such as Reply::<u8>::Failed may need it to select the
        // record. Infer the actual result only from arms that return normally.
        let mut lower_arm = |this: &mut Self, handle: ExpressionHandle| -> Checked<Expression> {
            let value =
                this.lower_expression_into(handle, destination, expected.or(result_type), false)?;
            if inferred_result.is_none() {
                inferred_result = this.normal_result(handle, &value);
            }
            Ok(value)
        };

        if lowered_subjects.is_empty() {
            // A field visitor may perform different operations for each
            // admitted type. As in a transition, decide a pure type test
            // before lowering a value that depends on the equation.
            for arm in &arm_rows {
                let mut selected = None;
                let guard = if arm.guard.is_valid() {
                    let condition = self.lower_expression(arm.guard)?;
                    if self.is_compile_time_type_guard(arm.guard) {
                        selected = eval_pure_constant_boolean(&condition);
                    }
                    match selected {
                        Some(false) => continue,
                        Some(true) => None,
                        None => Some(Selector::Guard(condition)),
                    }
                } else {
                    None
                };
                let value = lower_arm(self, arm.value)?;
                self.label_match_arm(&value, &[], arm.guard);
                push_arm(guard, value);
                if selected == Some(true) {
                    break;
                }
            }
        } else if let [operand] = lowered_subjects.as_slice() {
            let subject_expr = saved_match_subject(operand);
            let sum_record_id = match subject_expr.result {
                Some(ValueType::Record(record_id, _, _))
                    if self
                        .context
                        .record_metadata_for(record_id)
                        .is_some_and(|meta| !meta.case_names.is_empty()) =>
                {
                    Some(record_id)
                }
                _ => None,
            };
            let static_nullary_case = if !self.spec_type_args.is_empty()
                && sum_record_id.is_some()
                && let Some(capture_handle) = capture_handles.first().copied()
                && self.syntax_expr_mentions_machine_generic(
                    self.context
                        .syntax
                        .expressions
                        .match_subject(capture_handle)
                        .subject,
                )
                && let ExpressionKind::Case {
                    case, ref fields, ..
                } = operand.value.kind
                && fields.is_empty()
            {
                Some(case)
            } else {
                None
            };
            let mut named_domain_excluded = false;
            let mut written_cases = Vec::new();

            // The first literal's failure establishes its complement without
            // reasoning about the arithmetic that produced the saved Boolean.
            let expressions = &self.context.syntax.expressions;
            let exhaustive_bool_pair = if let [first, second] = arm_rows.as_slice()
                && !first.guard.is_valid()
                && !second.guard.is_valid()
                && subject_expr.result.is_some_and(|ty| {
                    ty.scalar()
                        .is_some_and(|scalar| scalar.is_boolean() && ty == ValueType::plain(scalar))
                })
                && let [first_pattern] = expressions.match_patterns(first.patterns)
                && let [second_pattern] = expressions.match_patterns(second.patterns)
            {
                self.complementary_boolean_patterns(*first_pattern, *second_pattern)
            } else {
                false
            };
            for (arm_index, arm) in arm_rows.iter().enumerate() {
                let arm_origin = SourceOrigin::of(arm.source_span);
                let row_patterns: Vec<MatchPattern> = self
                    .context
                    .syntax
                    .expressions
                    .match_patterns(arm.patterns)
                    .to_vec();
                let first_pattern = row_patterns.first().copied();
                match first_pattern {
                    None | Some(MatchPattern::Wildcard) => {
                        let arm_value = lower_arm(self, arm.value)?;
                        self.label_match_arm(&arm_value, &row_patterns, arm.guard);
                        if arm.guard.is_valid() {
                            let guard_expr = self.lower_expression(arm.guard)?;
                            push_arm(Some(Selector::Guard(guard_expr)), arm_value);
                        } else {
                            push_arm(None, arm_value);
                            if static_nullary_case.is_some() {
                                break;
                            }
                        }
                    }
                    Some(MatchPattern::Value(pattern_expr)) => {
                        if let Some(record_id) = sum_record_id {
                            let case_index = self.resolve_case_index(record_id, pattern_expr)?;
                            if let Some(selected_case) = static_nullary_case {
                                if case_index != selected_case {
                                    continue;
                                }
                                let arm_value = lower_arm(self, arm.value)?;
                                self.label_match_arm(&arm_value, &row_patterns, arm.guard);
                                if arm.guard.is_valid() {
                                    let guard_expr = self.lower_expression(arm.guard)?;
                                    push_arm(Some(Selector::Guard(guard_expr)), arm_value);
                                } else {
                                    push_arm(None, arm_value);
                                    break;
                                }
                                continue;
                            }
                            if !self.spec_type_args.is_empty() {
                                written_cases.push(case_index);
                            }
                            match self.sum_case_exclusion(record_id, &operand.value, case_index) {
                                SumCaseExclusion::DefaultDomain => continue,
                                SumCaseExclusion::NamedDomain => {
                                    named_domain_excluded = true;
                                    continue;
                                }
                                SumCaseExclusion::Live => {}
                            }
                            let prev_active_case = self.active_dispatch_case.replace(case_index);
                            let arm_result =
                                (|| -> Checked<(Option<std::sync::Arc<Expression>>, Expression)> {
                                    let arm_value =
                                        lower_arm(self, arm.value)?;
                                    let condition = if arm.guard.is_valid() {
                                        Some(std::sync::Arc::new(
                                            self.lower_expression(arm.guard)?,
                                        ))
                                    } else {
                                        None
                                    };
                                    Ok((condition, arm_value))
                                })();
                            self.active_dispatch_case = prev_active_case;
                            let (condition, arm_value) = arm_result?;
                            self.label_match_arm(&arm_value, &row_patterns, arm.guard);
                            push_arm(
                                Some(Selector::Case(CaseSelector {
                                    case: case_index,
                                    condition,
                                })),
                                arm_value,
                            );
                        } else if let syntax_trees::expression::ExpressionNode::Name {
                            members, ..
                        } = *self.context.syntax.expressions.expression(pattern_expr)
                            && let Some(domain_name) = {
                                let parts = self
                                    .context
                                    .syntax
                                    .expressions
                                    .identifier_path_members(members);
                                (!parts.is_empty()).then(|| {
                                    parts
                                        .iter()
                                        .map(|ident| ident.as_str(self.context.syntax))
                                        .collect::<Vec<_>>()
                                        .join("::")
                                })
                            }
                            && let Some(domain_pred) = self.lower_domain_membership_predicate(
                                subject_expr.clone(),
                                &domain_name,
                                arena::HandleSpan::empty(),
                                arm_origin,
                            )?
                        {
                            let selector_guard = if arm.guard.is_valid() {
                                let guard_expr = self.lower_expression(arm.guard)?;
                                Expression::new(
                                    ExpressionKind::ShortCircuit {
                                        conjunction: true,
                                        left: std::sync::Arc::new(domain_pred),
                                        right: std::sync::Arc::new(guard_expr),
                                    },
                                    Some(ValueType::plain(ScalarType::BooleanBits(
                                        semantic_vocabulary::BooleanWidth::BYTE,
                                    ))),
                                    arm_origin,
                                )
                            } else {
                                domain_pred
                            };
                            let arm_value = lower_arm(self, arm.value)?;
                            self.label_match_arm(&arm_value, &row_patterns, arm.guard);
                            push_arm(Some(Selector::Guard(selector_guard)), arm_value);
                        } else {
                            let arm_value = lower_arm(self, arm.value)?;
                            self.label_match_arm(&arm_value, &row_patterns, arm.guard);
                            let pattern_val = self.lower_expression(pattern_expr)?;
                            if arm.guard.is_valid() {
                                let guard_expr = self.lower_expression(arm.guard)?;
                                let equality_expression = Expression::new(
                                    ExpressionKind::Strict {
                                        operation: Strict::Equal,
                                        policy: None,
                                        left: std::sync::Arc::new(subject_expr.clone()),
                                        right: std::sync::Arc::new(pattern_val),
                                    },
                                    Some(ValueType::plain(ScalarType::BooleanBits(
                                        semantic_vocabulary::BooleanWidth::BYTE,
                                    ))),
                                    arm_origin,
                                );
                                let combined = Expression::new(
                                    ExpressionKind::ShortCircuit {
                                        conjunction: true,
                                        left: std::sync::Arc::new(equality_expression),
                                        right: std::sync::Arc::new(guard_expr),
                                    },
                                    Some(ValueType::plain(ScalarType::BooleanBits(
                                        semantic_vocabulary::BooleanWidth::BYTE,
                                    ))),
                                    arm_origin,
                                );
                                push_arm(Some(Selector::Guard(combined)), arm_value);
                            } else if exhaustive_bool_pair && arm_index == 1 {
                                push_arm(None, arm_value);
                            } else {
                                push_arm(Some(Selector::Value(pattern_val)), arm_value);
                            }
                        }
                    }
                    Some(MatchPattern::Destructure(destructure))
                        if !destructure.head.is_valid()
                            && destructure.subject_binding.is_valid() =>
                    {
                        let saved_name_len = self.scope.name_slots.len();
                        let saved_sym_len = self.scope.symbol_slots.len();
                        let binding_stmt = self
                            .bind_irrefutable_subject(destructure.subject_binding, &subject_expr)?;
                        let lowered_arm = (|| -> Checked<(Option<Expression>, Expression)> {
                            let cond_after_pat =
                                self.combine_optional_guards(None, destructure.guard, arm_origin)?;
                            let final_cond = self.combine_optional_guards(
                                cond_after_pat,
                                arm.guard,
                                arm_origin,
                            )?;
                            let raw_arm_value = lower_arm(self, arm.value)?;
                            Ok((final_cond, raw_arm_value))
                        })();
                        self.scope.name_slots.truncate(saved_name_len);
                        self.scope.symbol_slots.truncate(saved_sym_len);
                        let (final_cond, raw_arm_value) = lowered_arm?;
                        let arm_value = if let Some(stmt) = binding_stmt {
                            let val_result = raw_arm_value.result;
                            Expression::new(
                                ExpressionKind::Block {
                                    statements: std::sync::Arc::from([stmt]),
                                    value: Some(std::sync::Arc::new(raw_arm_value)),
                                },
                                val_result,
                                arm_origin,
                            )
                        } else {
                            raw_arm_value
                        };
                        self.label_match_arm(&arm_value, &row_patterns, arm.guard);
                        push_arm(final_cond.map(Selector::Guard), arm_value);
                    }
                    Some(MatchPattern::Destructure(destructure)) => {
                        if let Some(record_id) = sum_record_id {
                            let case_index =
                                self.resolve_case_index(record_id, destructure.head)?;
                            if !self.spec_type_args.is_empty() {
                                written_cases.push(case_index);
                            }
                            match self.sum_case_exclusion(record_id, &operand.value, case_index) {
                                SumCaseExclusion::DefaultDomain => continue,
                                SumCaseExclusion::NamedDomain => {
                                    named_domain_excluded = true;
                                    continue;
                                }
                                SumCaseExclusion::Live => {}
                            }
                            let saved_name_len = self.scope.name_slots.len();
                            let saved_sym_len = self.scope.symbol_slots.len();
                            let emit_bindings = self.destructure_arm_needs_explicit_bindings(
                                destructure,
                                arm.value,
                                arm.guard,
                            );
                            let (field_bindings, field_cond) = self.lower_destructure_fields(
                                record_id,
                                case_index,
                                &subject_expr,
                                destructure,
                                arm_origin,
                                emit_bindings,
                            )?;
                            let prev_active_case = self.active_dispatch_case.replace(case_index);
                            let lowered_arm = (|| -> Checked<(Option<Expression>, Expression)> {
                                let cond_after_pat = self.combine_optional_guards(
                                    field_cond,
                                    destructure.guard,
                                    arm_origin,
                                )?;
                                let final_cond = self.combine_optional_guards(
                                    cond_after_pat,
                                    arm.guard,
                                    arm_origin,
                                )?;
                                let raw_arm_value = lower_arm(self, arm.value)?;
                                Ok((final_cond, raw_arm_value))
                            })();
                            self.active_dispatch_case = prev_active_case;
                            self.scope.name_slots.truncate(saved_name_len);
                            self.scope.symbol_slots.truncate(saved_sym_len);
                            let (final_cond, raw_arm_value) = lowered_arm?;
                            let arm_value = if field_bindings.is_empty() {
                                raw_arm_value
                            } else {
                                let val_result = raw_arm_value.result;
                                Expression::new(
                                    ExpressionKind::Block {
                                        statements: std::sync::Arc::from(field_bindings),
                                        value: Some(std::sync::Arc::new(raw_arm_value)),
                                    },
                                    val_result,
                                    arm_origin,
                                )
                            };
                            self.label_match_arm(&arm_value, &row_patterns, arm.guard);
                            push_arm(
                                Some(Selector::Case(CaseSelector {
                                    case: case_index,
                                    condition: final_cond.map(std::sync::Arc::new),
                                })),
                                arm_value,
                            );
                        } else if let Some(ValueType::Record(record_id, _, _)) = subject_expr.result
                            && self
                                .context
                                .records
                                .get(record_id)
                                .is_some_and(|rec| matches!(rec.shape, StorageShape::Record(_)))
                        {
                            let saved_name_len = self.scope.name_slots.len();
                            let saved_sym_len = self.scope.symbol_slots.len();
                            let (field_bindings, field_cond) = self.lower_destructure_fields(
                                record_id,
                                0,
                                &subject_expr,
                                destructure,
                                arm_origin,
                                false,
                            )?;
                            let cond_after_pat = self.combine_optional_guards(
                                field_cond,
                                destructure.guard,
                                arm_origin,
                            )?;
                            let final_cond = self.combine_optional_guards(
                                cond_after_pat,
                                arm.guard,
                                arm_origin,
                            )?;
                            let raw_arm_value = lower_arm(self, arm.value)?;
                            self.scope.name_slots.truncate(saved_name_len);
                            self.scope.symbol_slots.truncate(saved_sym_len);
                            let arm_value = if field_bindings.is_empty() {
                                raw_arm_value
                            } else {
                                let val_result = raw_arm_value.result;
                                Expression::new(
                                    ExpressionKind::Block {
                                        statements: std::sync::Arc::from(field_bindings),
                                        value: Some(std::sync::Arc::new(raw_arm_value)),
                                    },
                                    val_result,
                                    arm_origin,
                                )
                            };
                            self.label_match_arm(&arm_value, &row_patterns, arm.guard);
                            push_arm(final_cond.map(Selector::Guard), arm_value);
                        } else {
                            self.saved_subjects.truncate(saved_subjects_checkpoint);
                            return Err(Unserved::Expression(
                                "destructure match arm on non-sum subject",
                            )
                            .at_machine(self.machine_id));
                        }
                    }
                }
            }
            if default.is_none()
                && let Some(record) = sum_record_id
            {
                let subject = expressions.match_subject(capture_handles[0]).subject;
                self.check_generic_coverage(
                    subject,
                    &operand.value,
                    record,
                    written_cases.into_iter(),
                    source,
                )?;
            }
            let has_mixed_case_and_non_case = arms
                .iter()
                .any(|(selector, _)| matches!(selector, Selector::Case(_)))
                && arms
                    .iter()
                    .any(|(selector, _)| !matches!(selector, Selector::Case(_)));
            if named_domain_excluded || has_mixed_case_and_non_case {
                for (selector, arm_value) in &mut arms {
                    if let Selector::Case(case_sel) = selector {
                        let case_test = Expression::new(
                            ExpressionKind::IsCase {
                                subject: std::sync::Arc::new(subject_expr.clone()),
                                case: case_sel.case,
                            },
                            Some(ValueType::plain(ScalarType::BooleanBits(
                                semantic_vocabulary::BooleanWidth::BYTE,
                            ))),
                            arm_value.source,
                        );
                        let guard_expr = match case_sel.condition.take() {
                            Some(extra) => Expression::new(
                                ExpressionKind::ShortCircuit {
                                    conjunction: true,
                                    left: std::sync::Arc::new(case_test),
                                    right: extra,
                                },
                                Some(ValueType::plain(ScalarType::BooleanBits(
                                    semantic_vocabulary::BooleanWidth::BYTE,
                                ))),
                                arm_value.source,
                            ),
                            None => case_test,
                        };
                        *selector = Selector::Guard(guard_expr);
                    }
                }
            }
        } else {
            // Multi-subject match: combine per-subject pattern checks and payload bindings
            // into `Selector::Guard` arms (all-wildcard arms lower to `default`).
            for arm in &arm_rows {
                let arm_origin = SourceOrigin::of(arm.source_span);
                let arm_patterns: Vec<MatchPattern> = self
                    .context
                    .syntax
                    .expressions
                    .match_patterns(arm.patterns)
                    .to_vec();
                let saved_name_len = self.scope.name_slots.len();
                let saved_sym_len = self.scope.symbol_slots.len();
                let mut arm_bindings = Vec::new();
                let mut arm_cond: Option<Expression> = None;

                for (subject_index, &pattern) in arm_patterns.iter().enumerate() {
                    let Some(operand) = lowered_subjects.get(subject_index) else {
                        break;
                    };
                    let (bindings, pat_cond) = self.lower_subject_pattern_check(
                        &saved_match_subject(operand),
                        pattern,
                        arm.value,
                        arm.guard,
                        arm_origin,
                    )?;
                    arm_bindings.extend(bindings);
                    arm_cond = conjoin_optional_conditions(arm_cond, pat_cond, arm_origin);
                }
                arm_cond = self.combine_optional_guards(arm_cond, arm.guard, arm_origin)?;
                let raw_arm_value = lower_arm(self, arm.value)?;
                self.scope.name_slots.truncate(saved_name_len);
                self.scope.symbol_slots.truncate(saved_sym_len);

                let arm_value = if arm_bindings.is_empty() {
                    raw_arm_value
                } else {
                    let val_result = raw_arm_value.result;
                    Expression::new(
                        ExpressionKind::Block {
                            statements: std::sync::Arc::from(arm_bindings),
                            value: Some(std::sync::Arc::new(raw_arm_value)),
                        },
                        val_result,
                        arm_origin,
                    )
                };
                self.label_match_arm(&arm_value, &arm_patterns, arm.guard);
                push_arm(arm_cond.map(Selector::Guard), arm_value);
            }
        }

        self.saved_subjects.truncate(saved_subjects_checkpoint);
        fn unwrap_slice_view_borrow(expr: Expression) -> Expression {
            if matches!(
                expr.kind,
                ExpressionKind::Borrow { ref place, .. }
                    if matches!(
                        place.kind,
                        ExpressionKind::CollectionView { .. }
                            | ExpressionKind::CollectionSubslice { .. }
                    )
            ) && let ExpressionKind::Borrow { place, .. } = expr.kind
            {
                std::sync::Arc::unwrap_or_clone(place)
            } else {
                expr
            }
        }
        for (_, arm_value) in &mut arms {
            let taken = std::mem::replace(
                arm_value,
                Expression::new(ExpressionKind::Boolean(false), None, source),
            );
            *arm_value = unwrap_slice_view_borrow(taken);
        }
        if let Some(default_box) = default.take() {
            default = Some(std::sync::Arc::new(unwrap_slice_view_borrow(
                std::sync::Arc::unwrap_or_clone(default_box),
            )));
        }
        // Dereferencing a borrowed parameter (`$x`) lowers to `ExpressionKind::Slot(slot)`
        // whose slot still records `borrowed_access`, so only coerce match arms into a
        // stored reference record when the match expression itself is not typed as a
        // non-reference value (e.g. a scalar or by-value record).
        let match_is_non_reference = self
            .context
            .effective_expression_type(self.active_spec, match_handle)
            .map(|ty| substitute_generic_param_type(&self.context, ty, self.spec_type_args))
            .is_some_and(|ty| self.context.reference_access(ty).is_none());
        let borrow_arm_access = if match_is_non_reference {
            None
        } else {
            arms.iter()
                .map(|(_, arm_value)| arm_value)
                .chain(default.as_deref())
                .find_map(|arm_value| match &arm_value.kind {
                    ExpressionKind::Borrow { access, .. } => Some(*access),
                    ExpressionKind::Slot(slot) => self.scope.borrowed_access(*slot),
                    ExpressionKind::Block {
                        value: Some(inner), ..
                    } => match &inner.kind {
                        ExpressionKind::Borrow { access, .. } => Some(*access),
                        ExpressionKind::Slot(slot) => self.scope.borrowed_access(*slot),
                        _ => None,
                    },
                    _ => None,
                })
        };
        if let Some(borrow_access) = borrow_arm_access
            && let Some(referent_ty) = inferred_result.or(result_type)
        {
            let existing_shape = match referent_ty {
                ValueType::Record(rec_id, _, _) => {
                    self.context.records.get(rec_id).map(|rec| &rec.shape)
                }
                _ => None,
            };
            let is_view = matches!(
                existing_shape,
                Some(StorageShape::ByteSequence(_) | StorageShape::ElementView { .. })
            );
            let is_reference = matches!(existing_shape, Some(StorageShape::Reference { .. }));
            if !is_view {
                let ref_ty = if is_reference {
                    referent_ty
                } else {
                    let structural_access = match borrow_access {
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
                    let ref_rec_id = self.context.intern_reference_record(
                        self.machine_id,
                        referent_ty,
                        structural_access,
                    )?;
                    let ref_qual = referent_ty.qualification();
                    let ref_regions = match referent_ty {
                        ValueType::Record(_, _, regions) => regions,
                        _ => Default::default(),
                    };
                    ValueType::Record(ref_rec_id, ref_qual, ref_regions)
                };
                for (_, arm_val) in &mut arms {
                    if let ExpressionKind::Block {
                        value: Some(inner), ..
                    } = &mut arm_val.kind
                    {
                        let inner = std::sync::Arc::make_mut(inner);
                        self.coerce_reference_field_value(inner, ref_ty, inner.source);
                        arm_val.result = Some(ref_ty);
                    } else {
                        self.coerce_reference_field_value(arm_val, ref_ty, arm_val.source);
                    }
                }
                if let Some(default_arc) = default.as_mut() {
                    let default_val = std::sync::Arc::make_mut(default_arc);
                    if let ExpressionKind::Block {
                        value: Some(inner), ..
                    } = &mut default_val.kind
                    {
                        let inner = std::sync::Arc::make_mut(inner);
                        self.coerce_reference_field_value(inner, ref_ty, inner.source);
                        default_val.result = Some(ref_ty);
                    } else {
                        self.coerce_reference_field_value(default_val, ref_ty, default_val.source);
                    }
                }
                inferred_result = Some(ref_ty);
            }
        }
        Ok(Expression::new(
            ExpressionKind::Match {
                subjects: std::sync::Arc::from(lowered_subjects),
                arms: std::sync::Arc::from(arms),
                default,
            },
            inferred_result.or(result_type),
            source,
        ))
    }

    pub(super) fn sum_case_exclusion(
        &self,
        record_id: semantic_vocabulary::StructuralTypeId,
        subject_expression: &Expression,
        case_index: usize,
    ) -> SumCaseExclusion {
        let Some(record) = self.context.records.get(record_id) else {
            return SumCaseExclusion::Live;
        };
        let Some(case_id) = record.cases().get(case_index).map(|variant| variant.id) else {
            return SumCaseExclusion::Live;
        };
        if let Some(self_place) = crate::body::self_place()
            && terminal_semantics::inhabitation::predicates_exclude_case(
                &record.requires,
                self_place,
                case_id,
            )
        {
            return SumCaseExclusion::DefaultDomain;
        }
        if let ExpressionKind::Slot(slot) = subject_expression.kind
            && let Some(sig) = self.signatures.get(self.machine_id)
            && slot < sig.parameters.len()
        {
            let mut structural_lane = 0u64;
            for (parameter_index, parameter_type) in sig.parameters.iter().enumerate() {
                if matches!(parameter_type, ValueType::Record(..)) {
                    structural_lane += 1;
                    if parameter_index == slot {
                        if let Some(param_place) =
                            semantic_vocabulary::PlaceId::new(structural_lane)
                            && terminal_semantics::inhabitation::predicates_exclude_case(
                                &sig.requires,
                                param_place,
                                case_id,
                            )
                        {
                            return SumCaseExclusion::NamedDomain;
                        }
                        break;
                    }
                }
            }
        }
        SumCaseExclusion::Live
    }

    pub(super) fn lower_destructure_fields(
        &mut self,
        record_id: semantic_vocabulary::StructuralTypeId,
        case_index: usize,
        subject_expression: &Expression,
        destructure: TableDestructurePattern,
        arm_origin: SourceOrigin,
        emit_bindings: bool,
    ) -> Checked<(Vec<Statement>, Option<Expression>)> {
        let match_fields = self
            .context
            .syntax
            .expressions
            .match_fields(destructure.fields)
            .to_vec();
        if match_fields.is_empty() {
            return Ok((Vec::new(), None));
        }
        let is_record = self
            .context
            .records
            .get(record_id)
            .is_some_and(|record| matches!(record.shape, StorageShape::Record(_)));
        let field_names = if is_record {
            self.context
                .record_metadata_for(record_id)
                .map(|meta| meta.field_names.clone())
                .unwrap_or_default()
        } else {
            self.context
                .record_metadata_for(record_id)
                .and_then(|meta| meta.case_field_names.get(case_index))
                .map(<[std::sync::Arc<str>]>::to_vec)
                .unwrap_or_default()
        };
        let field_types: Vec<ValueType> = self
            .context
            .records
            .get(record_id)
            .and_then(|record| match &record.shape {
                StorageShape::Record(fields) => Some(fields.as_ref()),
                StorageShape::Sum(cases) => cases
                    .get(case_index)
                    .map(|case_shape| case_shape.fields.as_ref()),
                _ => None,
            })
            .map(|fields| fields.iter().map(|field| field.value_type).collect())
            .unwrap_or_default();

        let mut bindings = Vec::new();
        let mut condition: Option<Expression> = None;

        for (ordinal, field) in match_fields.iter().enumerate() {
            let member_name = field.member.as_str(self.context.syntax);
            let field_index = if !member_name.is_empty() {
                field_names
                    .iter()
                    .position(|name| name.as_ref() == member_name)
                    .unwrap_or(ordinal)
            } else {
                ordinal
            };
            let field_type = field_types.get(field_index).copied();
            let payload_expression = Expression::new(
                if is_record {
                    ExpressionKind::Field {
                        base: std::sync::Arc::new(subject_expression.clone()),
                        field: field_index,
                    }
                } else {
                    ExpressionKind::Payload {
                        base: std::sync::Arc::new(subject_expression.clone()),
                        case: case_index,
                        field: field_index,
                    }
                },
                field_type,
                arm_origin,
            );
            match &field.action {
                MatchFieldAction::Bind(ident) => {
                    if emit_bindings {
                        let binding_name = ident.as_str(self.context.syntax).to_owned();
                        let Some(value_type) = field_type else {
                            return Err(Unserved::Expression(
                                "destructure payload binding missing field type",
                            )
                            .at_machine(self.machine_id));
                        };
                        let slot = self.scope.push_local(value_type, None, binding_name);
                        bindings.push(Statement::Bind {
                            slot,
                            value: payload_expression,
                        });
                    }
                }
                MatchFieldAction::Equal(eq_handle) => {
                    let right_operand = self.lower_expression(*eq_handle)?;
                    let equality_expression = Expression::new(
                        ExpressionKind::Strict {
                            operation: Strict::Equal,
                            policy: None,
                            left: std::sync::Arc::new(payload_expression),
                            right: std::sync::Arc::new(right_operand),
                        },
                        Some(ValueType::plain(ScalarType::BooleanBits(
                            semantic_vocabulary::BooleanWidth::BYTE,
                        ))),
                        arm_origin,
                    );
                    condition = Some(match condition {
                        None => equality_expression,
                        Some(existing) => Expression::new(
                            ExpressionKind::ShortCircuit {
                                conjunction: true,
                                left: std::sync::Arc::new(existing),
                                right: std::sync::Arc::new(equality_expression),
                            },
                            Some(ValueType::plain(ScalarType::BooleanBits(
                                semantic_vocabulary::BooleanWidth::BYTE,
                            ))),
                            arm_origin,
                        ),
                    });
                }
                MatchFieldAction::Waive => {}
            }
        }
        Ok((bindings, condition))
    }

    pub(super) fn destructure_arm_needs_explicit_bindings(
        &self,
        destructure: TableDestructurePattern,
        arm_value: ExpressionHandle,
        arm_guard: ExpressionHandle,
    ) -> bool {
        let syntax = self.context.syntax;
        let match_fields = syntax.expressions.match_fields(destructure.fields);
        let mut bound_names: Vec<&str> = Vec::new();
        for field in match_fields {
            if let MatchFieldAction::Bind(ident) = &field.action {
                bound_names.push(ident.as_str(syntax));
            }
        }
        if bound_names.is_empty() {
            return false;
        }
        let mut expression_stack: Vec<ExpressionHandle> = Vec::new();
        for root in [arm_value, arm_guard, destructure.guard] {
            if root.is_valid() {
                expression_stack.push(root);
            }
        }
        let mut stmt_stack: Vec<StatementHandle> = Vec::new();
        while !expression_stack.is_empty() || !stmt_stack.is_empty() {
            if let Some(expr) = expression_stack.pop() {
                if !expr.is_valid() {
                    continue;
                }
                match syntax.expressions.expression(expr) {
                    ExpressionNode::Name { members, .. } => {
                        let idents = syntax.expressions.identifier_path_members(*members);
                        if idents.len() == 1
                            && self
                                .context
                                .resolved
                                .expression_symbol(self.context.dense_index, expr)
                                .is_none()
                            && bound_names.contains(&idents[0].as_str(syntax))
                        {
                            return true;
                        }
                    }
                    ExpressionNode::Borrow(borrow) => expression_stack.push(borrow.target),
                    ExpressionNode::Binary(bin) => {
                        expression_stack.push(bin.left);
                        expression_stack.push(bin.right);
                    }
                    ExpressionNode::Unary(unary) => expression_stack.push(unary.operand),
                    ExpressionNode::Cast(cast_handle) => {
                        expression_stack.push(syntax.expressions.cast(*cast_handle).value)
                    }
                    ExpressionNode::Call(call) => {
                        expression_stack.push(call.receiver);
                        expression_stack.push(call.callee);
                        expression_stack.extend_from_slice(
                            syntax.expressions.expression_handles(call.arguments),
                        );
                    }
                    ExpressionNode::Member(member_handle) => {
                        expression_stack.push(syntax.expressions.member(*member_handle).receiver)
                    }
                    ExpressionNode::Indexed(indexed) => {
                        expression_stack.push(indexed.collection);
                        expression_stack.push(indexed.index);
                    }
                    ExpressionNode::ArrayLiteral(elements) => {
                        expression_stack
                            .extend_from_slice(syntax.expressions.expression_handles(*elements));
                    }
                    ExpressionNode::StructLiteral(lit_handle) => {
                        let literal = syntax.expressions.struct_literal(*lit_handle);
                        for field in syntax.expressions.struct_fields(literal.fields) {
                            expression_stack.push(field.value);
                        }
                    }
                    ExpressionNode::Block(block) => {
                        stmt_stack.extend_from_slice(
                            syntax.statements.block_statements(block.statements),
                        );
                        expression_stack.push(block.tail);
                    }
                    ExpressionNode::Match(match_expr) => {
                        for &capture_handle in syntax.expressions.match_captures(*match_expr) {
                            expression_stack
                                .push(syntax.expressions.match_subject(capture_handle).subject);
                        }
                        for nested_arm in syntax.expressions.match_arms(match_expr.arms) {
                            expression_stack.push(nested_arm.guard);
                            expression_stack.push(nested_arm.value);
                        }
                    }
                    ExpressionNode::Membership(membership_handle) => expression_stack
                        .push(syntax.expressions.membership(*membership_handle).value),
                    ExpressionNode::Range(range) => {
                        expression_stack.push(range.start);
                        expression_stack.push(range.end);
                    }
                    ExpressionNode::SavedSubject(_)
                    | ExpressionNode::Atomic(_)
                    | ExpressionNode::Boolean(_)
                    | ExpressionNode::Float(_)
                    | ExpressionNode::UndeterminedNaN(_)
                    | ExpressionNode::Integer(_)
                    | ExpressionNode::RequirementBinding(_)
                    | ExpressionNode::String(_)
                    | ExpressionNode::TypeExpression(_)
                    | ExpressionNode::ZeroValue(_) => {}
                }
            } else if let Some(stmt) = stmt_stack.pop() {
                if !stmt.is_valid() {
                    continue;
                }
                match syntax.statements.statement(stmt) {
                    StatementNode::LocalData(local_handle) => expression_stack
                        .push(syntax.statements.local_data(*local_handle).initial_value),
                    StatementNode::Assignment(assign) => {
                        expression_stack.push(assign.target);
                        expression_stack.push(assign.value);
                    }
                    StatementNode::Call(call) => expression_stack.push(call.expression),
                    StatementNode::ProofOutputBindingStatement(proof_stmt) => {
                        expression_stack.push(proof_stmt.call);
                    }
                    StatementNode::Expression(expr) => expression_stack.push(*expr),
                    StatementNode::Transition(transition_handle) => {
                        let transition = syntax.statements.transition(*transition_handle);
                        if let TransitionGuardNode::When(expr) = transition.guard {
                            expression_stack.push(expr);
                        }
                        if transition.target.is_valid()
                            && let Some(expr) = syntax
                                .statements
                                .transition_target(transition.target)
                                .expression()
                        {
                            expression_stack.push(expr);
                        }
                    }
                    StatementNode::Dispatch(dispatch_handle) => {
                        let dispatch = syntax.statements.dispatch(*dispatch_handle);
                        expression_stack.extend_from_slice(
                            syntax.statements.expression_handles(dispatch.subjects),
                        );
                        for arm in dispatch.arms.iter() {
                            if let TransitionGuardNode::When(expr) = arm.guard {
                                expression_stack.push(expr);
                            }
                            if arm.target.is_valid()
                                && let Some(expr) =
                                    syntax.statements.transition_target(arm.target).expression()
                            {
                                expression_stack.push(expr);
                            }
                        }
                    }
                    StatementNode::Assembly(_)
                    | StatementNode::RootBinding(_)
                    | StatementNode::AssemblyFact(_)
                    | StatementNode::AuthoredAssembly(_) => {}
                }
            }
        }
        false
    }

    pub(super) fn lower_subject_pattern_check(
        &mut self,
        subject_expression: &Expression,
        pattern: MatchPattern,
        arm_value: ExpressionHandle,
        arm_guard: ExpressionHandle,
        arm_origin: SourceOrigin,
    ) -> Checked<(Vec<Statement>, Option<Expression>)> {
        let sum_record_id = match subject_expression.result {
            Some(ValueType::Record(record_id, _, _))
                if self
                    .context
                    .record_metadata_for(record_id)
                    .is_some_and(|meta| !meta.case_names.is_empty()) =>
            {
                Some(record_id)
            }
            _ => None,
        };
        match pattern {
            MatchPattern::Wildcard => Ok((Vec::new(), None)),
            MatchPattern::Value(pattern_expr) => {
                if let Some(record_id) = sum_record_id {
                    let case_index = self.resolve_case_index(record_id, pattern_expr)?;
                    Ok((
                        Vec::new(),
                        Some(Expression::new(
                            ExpressionKind::IsCase {
                                subject: std::sync::Arc::new(subject_expression.clone()),
                                case: case_index,
                            },
                            Some(ValueType::plain(ScalarType::BooleanBits(
                                semantic_vocabulary::BooleanWidth::BYTE,
                            ))),
                            arm_origin,
                        )),
                    ))
                } else {
                    let right_operand = self.lower_expression(pattern_expr)?;
                    let condition_scalar = match subject_expression.result {
                        Some(ValueType::Scalar(scalar, _)) if scalar.is_boolean() => scalar,
                        _ => ScalarType::UnsizedBoolean,
                    };
                    Ok((
                        Vec::new(),
                        Some(Expression::new(
                            ExpressionKind::Strict {
                                operation: Strict::Equal,
                                policy: None,
                                left: std::sync::Arc::new(subject_expression.clone()),
                                right: std::sync::Arc::new(right_operand),
                            },
                            Some(ValueType::plain(condition_scalar)),
                            arm_origin,
                        )),
                    ))
                }
            }
            MatchPattern::Destructure(destructure)
                if !destructure.head.is_valid() && destructure.subject_binding.is_valid() =>
            {
                let binding_stmt =
                    self.bind_irrefutable_subject(destructure.subject_binding, subject_expression)?;
                let combined = self.combine_optional_guards(None, destructure.guard, arm_origin)?;
                let combined = self.combine_optional_guards(combined, arm_guard, arm_origin)?;
                Ok((binding_stmt.into_iter().collect(), combined))
            }
            MatchPattern::Destructure(destructure) => {
                let Some(record_id) = sum_record_id else {
                    return Err(
                        Unserved::Expression("destructure pattern on non-sum subject")
                            .at_machine(self.machine_id),
                    );
                };
                let case_index = self.resolve_case_index(record_id, destructure.head)?;
                let is_case = Expression::new(
                    ExpressionKind::IsCase {
                        subject: std::sync::Arc::new(subject_expression.clone()),
                        case: case_index,
                    },
                    Some(ValueType::plain(ScalarType::BooleanBits(
                        semantic_vocabulary::BooleanWidth::BYTE,
                    ))),
                    arm_origin,
                );
                let emit_bindings =
                    self.destructure_arm_needs_explicit_bindings(destructure, arm_value, arm_guard);
                let (bindings, field_cond) = self.lower_destructure_fields(
                    record_id,
                    case_index,
                    subject_expression,
                    destructure,
                    arm_origin,
                    emit_bindings,
                )?;
                let with_fields =
                    conjoin_optional_conditions(Some(is_case), field_cond, arm_origin);
                let combined =
                    self.combine_optional_guards(with_fields, destructure.guard, arm_origin)?;
                Ok((bindings, combined))
            }
        }
    }

    pub(super) fn combine_optional_guards(
        &mut self,
        existing: Option<Expression>,
        guard_handle: ExpressionHandle,
        origin: SourceOrigin,
    ) -> Checked<Option<Expression>> {
        if !guard_handle.is_valid() {
            return Ok(existing);
        }
        let next = self.lower_expression(guard_handle)?;
        Ok(Some(match existing {
            None => next,
            Some(prev) => Expression::new(
                ExpressionKind::ShortCircuit {
                    conjunction: true,
                    left: std::sync::Arc::new(prev),
                    right: std::sync::Arc::new(next),
                },
                Some(ValueType::plain(ScalarType::BooleanBits(
                    semantic_vocabulary::BooleanWidth::BYTE,
                ))),
                origin,
            ),
        }))
    }

    pub(super) fn resolve_case_index(
        &self,
        record_id: semantic_vocabulary::StructuralTypeId,
        pattern_expression: ExpressionHandle,
    ) -> Checked<usize> {
        let pattern_refusal = |detail| {
            let mut error = Unserved::Transition(detail).at_machine(self.machine_id);
            error.source_span = Some(
                self.context
                    .syntax
                    .expressions
                    .source_span(pattern_expression),
            );
            error
        };
        let metadata = self
            .context
            .record_metadata_for(record_id)
            .ok_or_else(|| pattern_refusal("missing sum metadata for dispatch case"))?;
        if let ExpressionNode::Name {
            members,
            application,
        } = self
            .context
            .syntax
            .expressions
            .expression(pattern_expression)
        {
            let path = self
                .context
                .syntax
                .expressions
                .identifier_path_members(*members);
            let trailing_applied_name = application.as_ref().and_then(|applied| {
                let mut next_member = applied.member;
                let mut last_name = None;
                while let Some(member) = self.context.syntax.expressions.static_member(next_member)
                {
                    if let Some(ident) = member.path.last() {
                        last_name = Some(ident.as_str(self.context.syntax));
                    }
                    next_member = member
                        .application
                        .as_ref()
                        .map_or(Handle::default(), |nested| nested.member);
                }
                last_name
            });
            if let Some(last) = path.last() {
                if let Some((owner, ordinal)) = self
                    .context
                    .effective_expression_symbol(self.active_spec, pattern_expression)
                    .and_then(|symbol| self.context.resolved.variant_owner(symbol))
                {
                    let owner_matches = metadata.owner == Some(owner)
                        || self.context.layout_storage_records.iter().any(|row| {
                            row.record_id == record_id && row.value_symbol_id == owner.raw()
                        });
                    if owner_matches && (ordinal as usize) < metadata.case_names.len() {
                        return Ok(ordinal as usize);
                    }
                    return Err(pattern_refusal(
                        "sum case pattern owner does not match subject carrier",
                    ));
                }
                if let Some(applied_case) = trailing_applied_name
                    && let Some(index) = metadata
                        .case_names
                        .iter()
                        .position(|name| name.as_ref() == applied_case)
                {
                    return Ok(index);
                }
                if path.len() >= 2 {
                    return Err(pattern_refusal(
                        "qualified sum case has no resolved declaration",
                    ));
                }
                let case_name = last.as_str(self.context.syntax);
                if let Some(index) = metadata
                    .case_names
                    .iter()
                    .position(|name| name.as_ref() == case_name)
                {
                    return Ok(index);
                }
            }
        }
        Err(pattern_refusal("unresolved sum case pattern in dispatch"))
    }

    fn subject_binding_name(&self, subject_binding: ExpressionHandle) -> Checked<String> {
        let ExpressionNode::Name { members, .. } =
            self.context.syntax.expressions.expression(subject_binding)
        else {
            return Err(
                Unserved::Transition("irrefutable subject binding must be an identifier")
                    .at_machine(self.machine_id),
            );
        };
        let Some(ident) = self
            .context
            .syntax
            .expressions
            .identifier_path_members(*members)
            .first()
        else {
            return Err(
                Unserved::Transition("irrefutable subject binding has no identifier")
                    .at_machine(self.machine_id),
            );
        };
        Ok(ident.as_str(self.context.syntax).to_owned())
    }

    pub(super) fn bind_scalar_pattern(
        &mut self,
        binding: ExpressionHandle,
        subject: &Expression,
    ) -> Checked<()> {
        let ExpressionKind::Slot(slot) = subject.kind else {
            return Err(
                Unserved::Transition("scalar binding requires a saved subject")
                    .at_machine(self.machine_id),
            );
        };
        let name = self.subject_binding_name(binding)?;
        let symbol = self
            .context
            .effective_expression_symbol(self.active_spec, binding)
            .map(symbol_resolved_trees::side_table::SymbolId::raw);
        self.scope.bind_formal(slot, symbol, name);
        Ok(())
    }

    pub(super) fn bind_irrefutable_subject(
        &mut self,
        subject_binding: ExpressionHandle,
        subject_expression: &Expression,
    ) -> Checked<Option<Statement>> {
        let binding_name = self.subject_binding_name(subject_binding)?;
        if binding_name == "_" {
            return Ok(None);
        }
        let Some(value_type) = subject_expression.result else {
            return Err(
                Unserved::Transition("irrefutable subject binding missing subject type")
                    .at_machine(self.machine_id),
            );
        };
        let symbol = self
            .context
            .effective_expression_symbol(self.active_spec, subject_binding)
            .map(symbol_resolved_trees::side_table::SymbolId::raw);
        let slot = self.scope.push_local(value_type, symbol, binding_name);
        // Whole-pattern names alias the saved subject. Taking ownership here
        // would consume it before the arm can move it or lend it. Scalars
        // are already captured by value and have no storage to observe.
        if matches!(value_type, ValueType::Record(..)) {
            return Ok(Some(Statement::Observe {
                slot,
                value: subject_expression.clone(),
                home: None,
            }));
        }
        Ok(Some(Statement::Bind {
            slot,
            value: subject_expression.clone(),
        }))
    }
}

fn format_pattern_expr_label(
    syntax: &syntax_trees::SyntaxTrees,
    handle: ExpressionHandle,
) -> String {
    if !handle.is_valid() {
        return String::from("_");
    }
    match syntax.expressions.expression(handle) {
        ExpressionNode::Boolean(true) => String::from("true"),
        ExpressionNode::Boolean(false) => String::from("false"),
        ExpressionNode::Integer(literal) => {
            if literal.is_negative() {
                format!("-{}", literal.magnitude_u128().unwrap_or(0))
            } else {
                literal.magnitude_u128().unwrap_or(0).to_string()
            }
        }
        ExpressionNode::Name { members, .. } => syntax
            .expressions
            .identifier_path_members(*members)
            .iter()
            .map(|ident| ident.as_str(syntax))
            .collect::<Vec<_>>()
            .join("::"),
        ExpressionNode::Member(member_handle) => {
            let member = syntax.expressions.member(*member_handle);
            let receiver = format_pattern_expr_label(syntax, member.receiver);
            format!("{receiver}::{}", member.member.as_str(syntax))
        }
        _ => String::from("_"),
    }
}

fn expr_mentions_any_name(
    syntax: &syntax_trees::SyntaxTrees,
    handle: ExpressionHandle,
    names: &[&str],
) -> bool {
    if !handle.is_valid() {
        return false;
    }
    match syntax.expressions.expression(handle) {
        ExpressionNode::Name { members, .. } => {
            let idents = syntax.expressions.identifier_path_members(*members);
            idents.len() == 1 && names.contains(&idents[0].as_str(syntax))
        }
        ExpressionNode::Unary(unary) => expr_mentions_any_name(syntax, unary.operand, names),
        ExpressionNode::Binary(binary) => {
            expr_mentions_any_name(syntax, binary.left, names)
                || expr_mentions_any_name(syntax, binary.right, names)
        }
        ExpressionNode::Cast(cast_handle) => {
            expr_mentions_any_name(syntax, syntax.expressions.cast(*cast_handle).value, names)
        }
        _ => false,
    }
}

fn eval_pure_constant_int(expression: &Expression) -> Option<i128> {
    match &expression.kind {
        ExpressionKind::Integer(IntegerValue::Unsigned(unsigned_value)) => {
            i128::try_from(*unsigned_value).ok()
        }
        ExpressionKind::Integer(IntegerValue::Signed(signed_value)) => Some(*signed_value),
        _ => None,
    }
}

pub(super) fn eval_pure_constant_boolean(expression: &Expression) -> Option<bool> {
    match &expression.kind {
        ExpressionKind::Boolean(value) => Some(*value),
        ExpressionKind::Not(inner) => {
            eval_pure_constant_boolean(inner).map(|boolean_value| !boolean_value)
        }
        ExpressionKind::ShortCircuit {
            conjunction,
            left,
            right,
        } => {
            let left_operand = eval_pure_constant_boolean(left)?;
            if *conjunction {
                if !left_operand {
                    Some(false)
                } else {
                    eval_pure_constant_boolean(right)
                }
            } else if left_operand {
                Some(true)
            } else {
                eval_pure_constant_boolean(right)
            }
        }
        ExpressionKind::Strict {
            operation,
            left,
            right,
            ..
        } => {
            if let (Some(left_int), Some(right_int)) =
                (eval_pure_constant_int(left), eval_pure_constant_int(right))
            {
                return match operation {
                    Strict::Equal => Some(left_int == right_int),
                    Strict::NotEqual => Some(left_int != right_int),
                    Strict::Less => Some(left_int < right_int),
                    Strict::LessOrEqual => Some(left_int <= right_int),
                    Strict::Greater => Some(left_int > right_int),
                    Strict::GreaterOrEqual => Some(left_int >= right_int),
                    _ => None,
                };
            }
            if let (Some(left_bool), Some(right_bool)) = (
                eval_pure_constant_boolean(left),
                eval_pure_constant_boolean(right),
            ) {
                return match operation {
                    Strict::Equal => Some(left_bool == right_bool),
                    Strict::NotEqual => Some(left_bool != right_bool),
                    _ => None,
                };
            }
            if left.result == right.result
                && let (
                    ExpressionKind::Case {
                        case: left_case,
                        fields: left_fields,
                        ..
                    },
                    ExpressionKind::Case {
                        case: right_case,
                        fields: right_fields,
                        ..
                    },
                ) = (&left.kind, &right.kind)
                && left_fields.is_empty()
                && right_fields.is_empty()
            {
                return match operation {
                    Strict::Equal => Some(left_case == right_case),
                    Strict::NotEqual => Some(left_case != right_case),
                    _ => None,
                };
            }
            None
        }
        _ => None,
    }
}

pub(super) fn conjoin_optional_conditions(
    left: Option<Expression>,
    right: Option<Expression>,
    origin: SourceOrigin,
) -> Option<Expression> {
    match (left, right) {
        (None, other) | (other, None) => other,
        (Some(left_condition), Some(right_condition)) => Some(Expression::new(
            ExpressionKind::ShortCircuit {
                conjunction: true,
                left: std::sync::Arc::new(left_condition),
                right: std::sync::Arc::new(right_condition),
            },
            Some(ValueType::plain(ScalarType::BooleanBits(
                semantic_vocabulary::BooleanWidth::BYTE,
            ))),
            origin,
        )),
    }
}

// Guards and bindings read the exact subject evaluated by the match, even
// when evaluating the source expression again would select another place.
pub(super) fn saved_match_subject(operand: &MatchOperand) -> Expression {
    Expression::new(
        ExpressionKind::SavedSubject(operand.capture),
        operand.value.result,
        operand.value.source,
    )
}
