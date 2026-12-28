// Match and destructure pattern typing, positional/record field checks, and pattern bindings.

use super::*;

impl<'input> SideTableTyper<'input> {
    pub(super) fn type_match_pattern(
        &mut self,
        pattern: MatchPattern,
        subject: Option<(ExpressionHandle, TypeId)>,
    ) {
        let subject_type = subject.map(|(_, ty)| ty);
        match pattern {
            MatchPattern::Wildcard => {}
            MatchPattern::Value(value) => {
                // Domain pattern arm (e.g. `Cell::Ready -> ...`): if the pattern name resolves
                // to a declared domain, it refines the scrutinee without requiring a value match.
                if let ExpressionNode::Name { .. } = self.ast.expressions.expression(value)
                    && let Some(sym) = self.resolved.expression_symbol(self.dense_index, value)
                    && self.domain_carrier_types.contains_key(sym.raw())
                {
                    if let (Some(slot), Some(subj_ty)) =
                        (self.dense_index.expression_slot(value), subject_type)
                    {
                        self.write_expression_type(slot, subj_ty);
                    }
                    return;
                }
                let expected_pattern_type =
                    subject_type.map(|ty| self.typed.type_pool.peel_references(ty));
                if let (Some((subject, actual)), Some(expected)) = (subject, expected_pattern_type)
                    && matches!(
                        self.typed.type_pool.kind(expected),
                        Some(TypeKind::Int | TypeKind::Bool | TypeKind::Float)
                    )
                    && self.refuse_implicit_read(subject, actual, expected)
                {
                    return;
                }
                if (self.resolved_variant(value).is_some()
                    || matches!(
                        self.ast.expressions.expression(value),
                        ExpressionNode::Name {
                            application: Some(app),
                            ..
                        } if app.member.is_valid()
                    ))
                    && let Some(expected_subj) = expected_pattern_type
                {
                    if let Some(pattern_ty) = self.type_expression(value, None)
                        && pattern_ty != expected_subj
                    {
                        let _ = self.apply_at_destination(
                            value,
                            expected_subj,
                            pattern_ty,
                            Destination::Pattern,
                        );
                    }
                } else {
                    let _ = self.type_at_destination(
                        value,
                        expected_pattern_type,
                        Destination::Pattern,
                    );
                }
            }
            MatchPattern::Destructure(destructure) => {
                self.type_destructure_pattern(
                    destructure,
                    subject_type,
                    subject.map(|(expr, _)| expr),
                );
            }
        }
    }

    // A saved projection keeps the head that introduced the binding. Another
    // match on the same sum can be active when the binding is read.
    pub(super) fn pattern_variant(&self, head: ExpressionHandle) -> Option<(u32, &str)> {
        self.resolved_variant(head)
            .map(|variant| (variant.owner_symbol, variant.variant_name))
    }

    pub(super) fn type_destructure_pattern(
        &mut self,
        destructure: TableDestructurePattern,
        subject_type: Option<TypeId>,
        subject_expression: Option<ExpressionHandle>,
    ) {
        let mut pattern_type = subject_type;
        if destructure.application_type.is_valid()
            && let Some(lowered) =
                self.lower_type_reference(destructure.application_type, SourceSpan::default())
        {
            if let Some(subject_ty) = subject_type {
                let peeled_subject = self.typed.type_pool.peel_references(subject_ty);
                let expected_subject = self
                    .unwrap_layout_storage_value_type(peeled_subject)
                    .unwrap_or(peeled_subject);
                if expected_subject != lowered && destructure.head.is_valid() {
                    let _ = self.apply_at_destination(
                        destructure.head,
                        expected_subject,
                        lowered,
                        Destination::Pattern,
                    );
                }
            }
            pattern_type = Some(lowered);
        }
        let mut variant_name = None;
        if destructure.head.is_valid() {
            variant_name = self
                .resolved_variant(destructure.head)
                .map(|variant| variant.variant_name);
            let head_type = if variant_name.is_some() {
                let expected = pattern_type.map(|ty| {
                    let peeled = self.typed.type_pool.peel_references(ty);
                    self.unwrap_layout_storage_value_type(peeled)
                        .unwrap_or(peeled)
                });
                self.type_at_destination(destructure.head, expected, Destination::Pattern)
            } else {
                self.type_expression(destructure.head, pattern_type)
            };
            pattern_type = pattern_type.or(head_type);
        }
        if destructure.subject_binding.is_valid()
            && let ExpressionNode::Name { members, .. } =
                self.ast.expressions.expression(destructure.subject_binding)
            && let Some(ident) = self
                .ast
                .expressions
                .identifier_path_members(*members)
                .first()
        {
            let bound_type = pattern_type.unwrap_or(TypeId::UNIT);
            let sym = self
                .resolved
                .expression_symbol(self.dense_index, destructure.subject_binding);
            if let Some(symbol) = sym {
                self.bind_symbol_type(symbol, bound_type);
            }
            let bound_name = ident.as_str(self.ast);
            self.check_callable_binding_machine_collision(
                bound_name,
                bound_type,
                ident.source_span(),
            );
            self.local_bindings.push(LocalBindingEntry {
                type_reference: destructure.application_type,
                symbol_id: sym,
                name_text: bound_name,
                type_id: bound_type,
                domain: None,
                domain_unknown: true,
                is_parameter: false,
            });
        }
        if let Some(target_ty) = pattern_type {
            if let Some(var_name) = variant_name {
                let peeled = self.typed.type_pool.peel_references(target_ty);
                let carrier = self
                    .unwrap_layout_storage_value_type(peeled)
                    .unwrap_or(peeled);
                if let Some(row) = self.typed.type_pool.row(carrier)
                    && matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance)
                {
                    self.active_match_variants
                        .push((row.data_first, std::sync::Arc::from(var_name)));
                }
                self.push_case_type_equations_for_variant(carrier, var_name);
            }
            let positional_failed = !destructure.subject_binding.is_valid()
                && variant_name.is_none()
                && self.check_positional_pattern_fields(
                    target_ty,
                    destructure.fields,
                    subject_expression,
                    destructure.has_rest,
                );
            if !positional_failed
                && !destructure.subject_binding.is_valid()
                && !destructure.has_rest
            {
                self.check_destructure_field_completeness(target_ty, variant_name, destructure);
            }
            let bind_target_type = if subject_type.is_some_and(|st| {
                self.typed.type_pool.row(st).is_some_and(|row| {
                    row.kind == TypeKind::Reference && row.data_second == REFERENCE_ACCESS_MUTABLE
                })
            }) && self.typed.type_pool.kind(target_ty)
                != Some(TypeKind::Reference)
            {
                self.typed
                    .type_pool
                    .intern_reference(target_ty, REFERENCE_ACCESS_MUTABLE)
            } else {
                target_ty
            };
            self.bind_pattern_fields(bind_target_type, variant_name, destructure.fields);
        } else {
            for field in self.ast.expressions.match_fields(destructure.fields) {
                match &field.action {
                    MatchFieldAction::Bind(bound_ident) => {
                        self.local_bindings.push(LocalBindingEntry {
                            type_reference: TypeReferenceHandle::invalid(),
                            symbol_id: None,
                            name_text: bound_ident.as_str(self.ast),
                            type_id: TypeId::UNIT,
                            domain: None,
                            domain_unknown: true,
                            is_parameter: false,
                        });
                    }
                    MatchFieldAction::Equal(value) => {
                        let _ = self.type_expression(*value, None);
                    }
                    MatchFieldAction::Waive => {}
                }
            }
        }
        if destructure.guard.is_valid() {
            self.check_bool_condition(destructure.guard);
        }
    }

    pub(super) fn check_record_pattern_lifetimes(
        &mut self,
        pattern_head: TypeReferenceHandle,
        subject_expression: ExpressionHandle,
        expected_carrier: TypeId,
    ) {
        let Some((_, expected_map)) = self.data_field_type_ref_and_lifetime_map(pattern_head)
        else {
            return;
        };
        let actual_type_ref = match self.ast.expressions.expression(subject_expression) {
            ExpressionNode::Name { members, .. } => {
                let path = self.ast.expressions.identifier_path_members(*members);
                if path.len() == 1 {
                    let name = path[0].as_str(self.ast);
                    self.state_binding_type_refs
                        .iter()
                        .rev()
                        .find(|(binding_name, _)| *binding_name == name)
                        .map(|(_, type_ref)| *type_ref)
                } else {
                    None
                }
            }
            ExpressionNode::Match(_)
            | ExpressionNode::Block(_)
            | ExpressionNode::SavedSubject(_)
            | ExpressionNode::ArrayLiteral(_)
            | ExpressionNode::Atomic(_)
            | ExpressionNode::Binary(_)
            | ExpressionNode::Boolean(_)
            | ExpressionNode::Cast(_)
            | ExpressionNode::Call(_)
            | ExpressionNode::Float(_)
            | ExpressionNode::UndeterminedNaN(_)
            | ExpressionNode::Indexed(_)
            | ExpressionNode::Integer(_)
            | ExpressionNode::Membership(_)
            | ExpressionNode::Member(_)
            | ExpressionNode::Borrow(_)
            | ExpressionNode::Range(_)
            | ExpressionNode::RequirementBinding(_)
            | ExpressionNode::StructLiteral(_)
            | ExpressionNode::String(_)
            | ExpressionNode::Unary(_)
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::ZeroValue(_) => None,
        };
        let Some(mut actual_tr) = actual_type_ref else {
            return;
        };
        while let TypeReferenceNode::Reference { referee, .. }
        | TypeReferenceNode::Constrained {
            base_type: referee, ..
        } = self.ast.type_references.type_reference(actual_tr)
        {
            actual_tr = *referee;
        }
        let Some((_, actual_map)) = self.data_field_type_ref_and_lifetime_map(actual_tr) else {
            return;
        };
        for (lt_param, exp_binding) in &expected_map {
            let Some((_, act_binding)) = actual_map.iter().find(|(param, _)| param == lt_param)
            else {
                continue;
            };
            if let (LifetimeBinding::Parameter(exp_idx), LifetimeBinding::Parameter(act_idx)) =
                (exp_binding, act_binding)
                && exp_idx != act_idx
            {
                self.record_diagnostic(
                    TypeRefusalKind::PatternMismatch,
                    self.ast.expressions.source_span(subject_expression),
                    Some(expected_carrier),
                    Some(expected_carrier),
                    "this view is of the region of another lifetime of the machine than the record pattern names: nothing relates two lifetimes of one machine".to_owned(),
                );
                return;
            }
        }
    }

    pub(super) fn format_pattern_subject(&self, expression: ExpressionHandle) -> String {
        match self.ast.expressions.expression(expression) {
            ExpressionNode::Name { members, .. } => self
                .ast
                .expressions
                .identifier_path_members(*members)
                .iter()
                .map(|ident| ident.as_str(self.ast))
                .collect::<Vec<_>>()
                .join("::"),
            ExpressionNode::Member(member_handle) => {
                let member = self.ast.expressions.member(*member_handle);
                format!(
                    "{}.{}",
                    self.format_pattern_subject(member.receiver),
                    member.member.as_str(self.ast)
                )
            }
            ExpressionNode::Match(_)
            | ExpressionNode::Block(_)
            | ExpressionNode::SavedSubject(_)
            | ExpressionNode::ArrayLiteral(_)
            | ExpressionNode::Atomic(_)
            | ExpressionNode::Binary(_)
            | ExpressionNode::Boolean(_)
            | ExpressionNode::Cast(_)
            | ExpressionNode::Call(_)
            | ExpressionNode::Float(_)
            | ExpressionNode::UndeterminedNaN(_)
            | ExpressionNode::Indexed(_)
            | ExpressionNode::Integer(_)
            | ExpressionNode::Membership(_)
            | ExpressionNode::Borrow(_)
            | ExpressionNode::Range(_)
            | ExpressionNode::RequirementBinding(_)
            | ExpressionNode::StructLiteral(_)
            | ExpressionNode::String(_)
            | ExpressionNode::Unary(_)
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::ZeroValue(_) => "this subject".to_owned(),
        }
    }

    pub(super) fn check_positional_pattern_fields(
        &mut self,
        target_type: TypeId,
        fields_span: arena::HandleSpan<syntax_trees::expression::TableMatchField>,
        subject_expression: Option<ExpressionHandle>,
        has_rest_flag: bool,
    ) -> bool {
        let written_fields = self.ast.expressions.match_fields(fields_span);
        let has_positional = written_fields
            .iter()
            .any(|field| matches!(field.selector, language_core::PatternSelector::Position(_)));
        if !has_positional {
            return false;
        }
        let has_rest = has_rest_flag
            || written_fields
                .iter()
                .any(|field| matches!(field.selector, language_core::PatternSelector::Rest));
        let first_span = written_fields
            .first()
            .map(|field| field.member.source_span())
            .unwrap_or_default();
        let subject_desc = subject_expression
            .map(|expr| self.format_pattern_subject(expr))
            .unwrap_or_else(|| "this subject".to_owned());
        let peeled = self.typed.type_pool.peel_references(target_type);
        let carrier = self
            .unwrap_layout_storage_value_type(peeled)
            .unwrap_or(peeled);
        let owner_symbol = match self.typed.type_pool.row(carrier) {
            Some(row) if matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance) => {
                row.data_first
            }
            _ => {
                self.record_diagnostic(
                    TypeRefusalKind::PatternMismatch,
                    first_span,
                    Some(carrier),
                    None,
                    format!(
                        "a positional pattern decomposes a record into its fields, and `{subject_desc}` is not a record"
                    ),
                );
                return true;
            }
        };
        let type_name = self
            .type_description(carrier, 0, None)
            .unwrap_or_else(|| "record".to_owned());
        let has_variants = self
            .data_variant_counts
            .get(owner_symbol)
            .copied()
            .unwrap_or(0)
            > 0;
        let field_count = self
            .data_fields
            .iter()
            .filter(|field| field.owner_symbol == owner_symbol)
            .count();
        if has_variants && field_count == 0 {
            self.record_diagnostic(
                TypeRefusalKind::PatternMismatch,
                first_span,
                Some(carrier),
                None,
                format!(
                    "a positional pattern decomposes a record into its fields, and `{subject_desc}` is the sum `{type_name}`: match its cases instead"
                ),
            );
            return true;
        }
        let component_count = written_fields
            .iter()
            .filter(|field| matches!(field.selector, language_core::PatternSelector::Position(_)))
            .count();
        if component_count > field_count {
            let extra_span = written_fields
                .iter()
                .find(|field| {
                    matches!(
                        field.selector,
                        language_core::PatternSelector::Position(pos) if pos as usize >= field_count
                    )
                })
                .map(|field| field.member.source_span())
                .unwrap_or(first_span);
            self.record_diagnostic(
                TypeRefusalKind::PatternMismatch,
                extra_span,
                Some(carrier),
                None,
                format!(
                    "this pattern has {component_count} components, but `{type_name}` has only {field_count} fields"
                ),
            );
            return true;
        }
        if !has_rest && component_count < field_count {
            let comp_word = if component_count == 1 {
                "component"
            } else {
                "components"
            };
            self.record_diagnostic(
                TypeRefusalKind::PatternMismatch,
                first_span,
                Some(carrier),
                None,
                format!(
                    "this pattern has {component_count} {comp_word}, but `{type_name}` has {field_count} fields: give every field a place in declaration order, or end the pattern with `..` to waive the rest"
                ),
            );
            return true;
        }
        false
    }

    pub(super) fn check_destructure_field_completeness(
        &mut self,
        target_type: TypeId,
        variant_name: Option<&str>,
        destructure: TableDestructurePattern,
    ) {
        let written_fields = self.ast.expressions.match_fields(destructure.fields);
        if written_fields
            .iter()
            .any(|field| matches!(field.selector, language_core::PatternSelector::Rest))
        {
            return;
        }
        let peeled = self.typed.type_pool.peel_references(target_type);
        let carrier = self
            .unwrap_layout_storage_value_type(peeled)
            .unwrap_or(peeled);
        let owner_symbol = match self.typed.type_pool.row(carrier) {
            Some(row) if matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance) => {
                row.data_first
            }
            _ => return,
        };
        let span = if destructure.head.is_valid() {
            self.ast.expressions.source_span(destructure.head)
        } else {
            written_fields
                .first()
                .map(|field| field.member.source_span())
                .unwrap_or_default()
        };
        if let Some(var_name) = variant_name {
            let Some(variant) = self.lookup_variant_by_owner_and_name(owner_symbol, var_name)
            else {
                return;
            };
            let missing_field = variant
                .fields
                .iter()
                .find(|declared| {
                    !written_fields.iter().enumerate().any(|(position, field)| {
                        let member = field.member.as_str(self.ast);
                        let matched = match field.selector {
                            language_core::PatternSelector::Name => member == declared.field_name,
                            language_core::PatternSelector::Position(field_position) => {
                                field_position == declared.field_index
                            }
                            language_core::PatternSelector::Rest => true,
                        };
                        matched || (member.is_empty() && position as u32 == declared.field_index)
                    })
                })
                .map(|declared| declared.field_name.to_owned());
            if let Some(missing) = missing_field {
                self.record_diagnostic(
                    TypeRefusalKind::PatternMismatch,
                    span,
                    Some(carrier),
                    None,
                    format!("pattern omits payload field `{missing}` without `..`"),
                );
            }
        } else {
            let missing_field = self
                .data_fields
                .iter()
                .filter(|declared| declared.owner_symbol == owner_symbol)
                .find(|declared| {
                    !written_fields.iter().enumerate().any(|(position, field)| {
                        let member = field.member.as_str(self.ast);
                        let matched = match field.selector {
                            language_core::PatternSelector::Name => member == declared.field_name,
                            language_core::PatternSelector::Position(field_position) => {
                                field_position == declared.field_index
                            }
                            language_core::PatternSelector::Rest => true,
                        };
                        matched || (member.is_empty() && position as u32 == declared.field_index)
                    })
                })
                .map(|declared| declared.field_name.to_owned());
            if let Some(missing) = missing_field {
                self.record_diagnostic(
                    TypeRefusalKind::PatternMismatch,
                    span,
                    Some(carrier),
                    None,
                    format!("pattern omits field `{missing}` without `..`"),
                );
            }
        }
    }

    pub(super) fn bind_pattern_fields(
        &mut self,
        target_type: TypeId,
        variant_name: Option<&str>,
        fields: arena::HandleSpan<syntax_trees::expression::TableMatchField>,
    ) {
        let peeled = self.typed.type_pool.peel_references(target_type);
        let carrier = self
            .unwrap_layout_storage_value_type(peeled)
            .unwrap_or(peeled);
        let (owner_symbol, bindings) = match self.typed.type_pool.row(carrier) {
            Some(row) if row.kind == TypeKind::Data => (Some(row.data_first), Vec::new()),
            Some(row) if row.kind == TypeKind::GenericInstance => {
                let type_arguments = self
                    .typed
                    .type_pool
                    .arguments_slice(row.data_second, row.data_third)
                    .to_vec();
                let bindings = generic_bindings_for_owner(
                    &self.generic_params,
                    row.data_first,
                    &type_arguments,
                );
                (Some(row.data_first), bindings)
            }
            _ => (None, Vec::new()),
        };

        for (position, field) in self.ast.expressions.match_fields(fields).iter().enumerate() {
            let field_name = field.member.as_str(self.ast);
            let field_declaration = owner_symbol.and_then(|owner| {
                if let Some(var_name) = variant_name
                    && let Some(variant) = self.lookup_variant_by_owner_and_name(owner, var_name)
                {
                    return variant
                        .fields
                        .iter()
                        .find(|pf| {
                            (!field_name.is_empty() && pf.field_name == field_name)
                                || (field_name.is_empty() && pf.field_index == position as u32)
                        })
                        .map(|payload| (payload.field_type, payload.field_type_ref));
                }
                let position = field_name.is_empty().then_some(position as u32);
                let declaration = self.data_field(owner, field_name, position)?;
                Some((declaration.field_type, declaration.field_type_ref))
            });
            let field_reference = field_declaration
                .map_or(TypeReferenceHandle::invalid(), |(_, reference)| reference);
            let raw_field_type = field_declaration.map(|(ty, _)| ty);
            let field_domain = self.binding_domain(field_reference).or_else(|| {
                self.binding_domain(self.unwrap_transparent_alias_ref(field_reference))
            });
            let field_domain_unknown = field_domain.is_none()
                && field_declaration
                    .is_none_or(|(ty, reference)| self.field_domain_unresolved(ty, reference));
            let mut field_type =
                raw_field_type.map(|ty| substitute_type(&mut self.typed.type_pool, ty, &bindings));
            let target_is_mutable_ref = self.typed.type_pool.row(target_type).is_some_and(|row| {
                row.kind == TypeKind::Reference && row.data_second == REFERENCE_ACCESS_MUTABLE
            });
            if target_is_mutable_ref
                && let Some(ft) = field_type
                && matches!(
                    self.typed.type_pool.kind(ft),
                    Some(TypeKind::Data | TypeKind::GenericInstance | TypeKind::Array)
                )
            {
                field_type = Some(
                    self.typed
                        .type_pool
                        .intern_reference(ft, REFERENCE_ACCESS_MUTABLE),
                );
            }
            match &field.action {
                MatchFieldAction::Bind(bound_ident) => {
                    let bound_name = bound_ident.as_str(self.ast);
                    let bound_type = field_type.unwrap_or(TypeId::UNIT);
                    self.check_callable_binding_machine_collision(
                        bound_name,
                        bound_type,
                        bound_ident.source_span(),
                    );
                    if variant_name.is_none() && field_reference.is_valid() {
                        self.state_binding_type_refs
                            .push((bound_name, field_reference));
                    }
                    self.local_bindings.push(LocalBindingEntry {
                        type_reference: field_reference,
                        symbol_id: None,
                        name_text: bound_name,
                        type_id: bound_type,
                        domain: field_domain,
                        domain_unknown: field_domain_unknown,
                        is_parameter: false,
                    });
                }
                MatchFieldAction::Equal(value) => {
                    let _ = self.type_expression_with_expected(*value, field_type);
                }
                MatchFieldAction::Waive => {}
            }
        }
    }
}
