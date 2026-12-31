// Statement typing, transition targets, boolean conditions, and opened-package witness tracking.
// Supporting domain, lifetime, and pattern helpers live in sibling modules:
// `binding_domains`, `domain_accounting`, `reference_lifetimes`, and `patterns`.

use super::*;

impl<'input> SideTableTyper<'input> {
    pub(super) fn type_statement(&mut self, handle: StatementHandle, return_type: TypeId) {
        match self.ast.statements.statement(handle) {
            StatementNode::LocalData(local_handle) => {
                let local = self.ast.statements.local_data(*local_handle);
                let local_name = local.name.as_str(self.ast);
                if local.pattern_fields.is_empty()
                    && self
                        .active_generic_params
                        .iter()
                        .any(|gp| gp.is_const && gp.param_name.as_ref() == local_name)
                {
                    self.record_diagnostic(
                        TypeRefusalKind::ContractMismatch,
                        local.name.source_span(),
                        None,
                        None,
                        format!(
                            "binding `{local_name}` conflicts with an existing name: a static value with this name is still visible"
                        ),
                    );
                }
                let is_record_pattern =
                    local.role == language_core::LocalBindingRole::RecordPattern;
                let mut pattern_variant_name: Option<String> = None;
                let mut annotated_type = if local.type_reference.is_valid() {
                    if is_record_pattern
                        && let Some(resolved_sym) = self
                            .resolved
                            .type_symbol(self.dense_index, local.type_reference)
                        && let Some((owner_sym, ordinal)) =
                            self.resolved.variant_owner(resolved_sym)
                        && let Some(&variant_index) =
                            self.data_variant_by_ordinal.get((owner_sym.raw(), ordinal))
                        && let Some(variant_entry) = self.data_variants.get(variant_index)
                    {
                        pattern_variant_name = Some(variant_entry.variant_name.to_owned());
                        match self
                            .ast
                            .type_references
                            .type_reference(local.type_reference)
                        {
                            TypeReferenceNode::Generic { arguments, .. } => {
                                let lowered_arguments: Option<Vec<u32>> = self
                                    .ast
                                    .type_references
                                    .type_reference_handles(*arguments)
                                    .iter()
                                    .map(|&arg| {
                                        self.lower_type_reference(arg, local.name.source_span())
                                            .map(TypeId::raw)
                                    })
                                    .collect();
                                lowered_arguments.map(|args| {
                                    self.typed
                                        .type_pool
                                        .intern_generic_instance(owner_sym.raw(), &args)
                                })
                            }
                            TypeReferenceNode::Named(_)
                            | TypeReferenceNode::Reference { .. }
                            | TypeReferenceNode::Constrained { .. }
                            | TypeReferenceNode::FixedArray { .. }
                            | TypeReferenceNode::Slice { .. }
                            | TypeReferenceNode::StaticSelection(_)
                            | TypeReferenceNode::ConstructorCarrier(_)
                            | TypeReferenceNode::Callable { .. }
                            | TypeReferenceNode::ConstExpression(_)
                            | TypeReferenceNode::SomeOpening(_)
                            | TypeReferenceNode::Unit => {
                                Some(self.typed.type_pool.intern_data(owner_sym.raw()))
                            }
                        }
                    } else {
                        self.lower_type_reference(local.type_reference, local.name.source_span())
                    }
                } else {
                    None
                };
                let outer = self.receiving.local;
                let initializer_type = if local.initial_value.is_valid() {
                    self.receiving.local = Some(local.name.as_str(self.ast));
                    let let_dest = if is_record_pattern || !local.pattern_fields.is_empty() {
                        Destination::RecordPattern
                    } else {
                        Destination::Local(local.type_reference)
                    };
                    if pattern_variant_name.is_some() {
                        // A case-headed `let` pattern may destructure either an owned sum
                        // value (`Shape`) or a borrowed sum (`@Shape` / `@mutable Shape`).
                        let init_type = self.type_expression(local.initial_value, None);
                        if let (Some(expected_carrier), Some(actual_ty)) =
                            (annotated_type, init_type)
                        {
                            let peeled = self.typed.type_pool.peel_references(actual_ty);
                            if peeled == expected_carrier {
                                annotated_type = Some(actual_ty);
                                Some(actual_ty)
                            } else {
                                self.apply_at_destination(
                                    local.initial_value,
                                    expected_carrier,
                                    actual_ty,
                                    let_dest,
                                )
                            }
                        } else {
                            init_type
                        }
                    } else if is_record_pattern && annotated_type.is_some() {
                        let init_type = self.type_expression(local.initial_value, None);
                        if let (Some(expected), Some(actual)) = (annotated_type, init_type) {
                            let expected_carrier = self.typed.type_pool.peel_references(expected);
                            let actual_carrier = self.typed.type_pool.peel_references(actual);
                            let expected_owner = self
                                .typed
                                .type_pool
                                .row(expected_carrier)
                                .filter(|row| {
                                    matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance)
                                })
                                .map(|row| row.data_first);
                            let actual_owner = self
                                .typed
                                .type_pool
                                .row(actual_carrier)
                                .filter(|row| {
                                    matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance)
                                })
                                .map(|row| row.data_first);
                            if let (Some(exp_sym), Some(act_sym)) = (expected_owner, actual_owner)
                                && exp_sym != act_sym
                            {
                                let exp_name = self
                                    .type_description(expected_carrier, 0, None)
                                    .unwrap_or_else(|| "record".to_owned());
                                let act_name = self
                                    .type_description(actual_carrier, 0, None)
                                    .unwrap_or_else(|| "record".to_owned());
                                let subject_desc = self.format_pattern_subject(local.initial_value);
                                let head_span = match self
                                    .ast
                                    .type_references
                                    .type_reference(local.type_reference)
                                {
                                    TypeReferenceNode::Named(ident)
                                    | TypeReferenceNode::Generic {
                                        base_name: ident, ..
                                    } => ident.source_span(),
                                    TypeReferenceNode::Reference { .. }
                                    | TypeReferenceNode::Constrained { .. }
                                    | TypeReferenceNode::FixedArray { .. }
                                    | TypeReferenceNode::Slice { .. }
                                    | TypeReferenceNode::StaticSelection(_)
                                    | TypeReferenceNode::ConstructorCarrier(_)
                                    | TypeReferenceNode::Callable { .. }
                                    | TypeReferenceNode::ConstExpression(_)
                                    | TypeReferenceNode::SomeOpening(_)
                                    | TypeReferenceNode::Unit => local.name.source_span(),
                                };
                                self.record_diagnostic(
                                    TypeRefusalKind::PatternMismatch,
                                    head_span,
                                    Some(expected_carrier),
                                    Some(actual_carrier),
                                    format!(
                                        "this pattern names `{exp_name}`, but `{subject_desc}` is a `{act_name}`"
                                    ),
                                );
                                Some(actual)
                            } else if expected_carrier == actual_carrier {
                                self.check_record_pattern_lifetimes(
                                    local.type_reference,
                                    local.initial_value,
                                    expected_carrier,
                                );
                                annotated_type = Some(actual);
                                Some(actual)
                            } else {
                                self.apply_at_destination(
                                    local.initial_value,
                                    expected,
                                    actual,
                                    let_dest,
                                )
                            }
                        } else {
                            init_type
                        }
                    } else {
                        self.type_at_destination(local.initial_value, annotated_type, let_dest)
                    }
                } else {
                    None
                };
                let resolved_local_type = match (annotated_type, initializer_type) {
                    (Some(annotated), _) => Some(annotated),
                    (None, Some(inferred)) => Some(inferred),
                    (None, None) => {
                        self.record_refusal(
                            TypeRefusalKind::MissingAnnotation,
                            local.name.source_span(),
                            None,
                            None,
                        );
                        None
                    }
                };
                if let Some(local_type) = resolved_local_type {
                    if is_record_pattern {
                        self.check_positional_pattern_fields(
                            local_type,
                            local.pattern_fields,
                            Some(local.initial_value),
                            false,
                        );
                    }
                    if let Some(statement_slot) = self.dense_index.statement_slot(handle) {
                        self.write_local_type(statement_slot, local_type);
                    }
                    // Destructuring expands to unannotated locals initialized
                    // from field reads. Carry the selected field declaration
                    // through those bindings just as for a written annotation.
                    let inferred_field =
                        if !local.type_reference.is_valid() && local.initial_value.is_valid() {
                            self.member_field(local.initial_value)
                        } else {
                            None
                        };
                    let binding_reference = if local.type_reference.is_valid() {
                        local.type_reference
                    } else {
                        self.dense_index
                            .expression_slot(local.initial_value)
                            .and_then(|slot| self.read_binding_reference(slot))
                            .and_then(|slot| {
                                self.dense_index.type_references.handle_at(slot as usize)
                            })
                            .or_else(|| inferred_field.map(|(_, reference)| reference))
                            .unwrap_or_default()
                    };
                    let domain = if local.type_reference.is_valid() {
                        let expected = self.binding_domain(local.type_reference);
                        if initializer_type.is_some() {
                            self.check_binding_domains(
                                local_type,
                                local.type_reference,
                                local.initial_value,
                                Destination::Local(local.type_reference),
                            );
                        }
                        expected
                    } else if binding_reference.is_valid() {
                        self.binding_domain(self.unwrap_transparent_alias_ref(binding_reference))
                    } else {
                        self.supplied_domain(local.initial_value)
                    };
                    if local.type_reference.is_valid() && local.initial_value.is_valid() {
                        self.check_struct_literal_field_lifetimes(
                            local.initial_value,
                            local.type_reference,
                            local_type,
                        );
                    }
                    let local_name = local.name.as_str(self.ast);
                    let local_lt = if local.type_reference.is_valid() {
                        self.state_binding_type_refs
                            .push((local_name, local.type_reference));
                        let init_opt = local
                            .initial_value
                            .is_valid()
                            .then_some(local.initial_value);
                        self.register_opened_package_binding(
                            local_name,
                            local.type_reference,
                            init_opt,
                        );
                        self.record_dependent_package_local(
                            local_name,
                            local.type_reference,
                            init_opt,
                        );
                        self.reference_lifetime(local.type_reference)
                    } else if local.initial_value.is_valid() {
                        if let Some((_, fref)) = inferred_field
                            && fref.is_valid()
                        {
                            self.state_binding_type_refs.push((local_name, fref));
                        }
                        self.expression_reference_lifetime(local.initial_value)
                    } else {
                        None
                    };
                    if local_lt.is_some() {
                        self.state_parameter_lifetimes.push((local_name, local_lt));
                    }
                    let local_symbol = self.resolved.local_symbol(self.dense_index, handle);
                    if let Some(symbol) = local_symbol {
                        self.bind_symbol_type(symbol, local_type);
                    }
                    let binding_index = self.local_bindings.len();
                    self.local_borrow_bindings
                        .retain(|(index, _)| *index < binding_index);
                    self.local_carried_lifetimes
                        .retain(|(index, _)| *index < binding_index);
                    let (borrows_local, carried_lifetimes) = self.initializer_custody(
                        local.initial_value,
                        local.type_reference,
                        local_type,
                    );
                    if local.type_reference.is_valid()
                        && local.initial_value.is_valid()
                        && !carried_lifetimes.is_empty()
                        && !matches!(
                            self.ast.expressions.expression(local.initial_value),
                            ExpressionNode::StructLiteral(_)
                        )
                    {
                        self.check_explicit_binding_carried_lifetimes(
                            local.type_reference,
                            local.initial_value,
                            local_type,
                            &carried_lifetimes,
                        );
                    }
                    let domain_unknown = !local.type_reference.is_valid()
                        && domain.is_none()
                        && match inferred_field {
                            Some((ty, reference)) => self.field_domain_unresolved(ty, reference),
                            None => {
                                !local.initial_value.is_valid()
                                    || self.known_supplied_domain(local.initial_value).is_none()
                            }
                        };
                    if local.pattern_fields.is_empty() {
                        self.check_callable_binding_machine_collision(
                            local_name,
                            local_type,
                            local.name.source_span(),
                        );
                    }
                    self.local_bindings.push(LocalBindingEntry {
                        type_reference: binding_reference,
                        symbol_id: local_symbol,
                        name_text: local_name,
                        type_id: local_type,
                        domain,
                        domain_unknown,
                        is_parameter: false,
                    });
                    if borrows_local {
                        self.local_borrow_bindings.push((binding_index, local_name));
                    }
                    if !carried_lifetimes.is_empty() {
                        self.local_carried_lifetimes
                            .push((binding_index, carried_lifetimes));
                    }
                    if !local.pattern_fields.is_empty() {
                        self.bind_pattern_fields(
                            local_type,
                            pattern_variant_name.as_deref(),
                            local.pattern_fields,
                        );
                    }
                    self.bump_local_bindings_indexed();
                }
                self.receiving.local = outer;
            }
            StatementNode::Assignment(assignment) => {
                self.invalidate_opened_packages_for_write(assignment.target);
                if self.is_discard_assignment_target(assignment.target) {
                    let _ = self.type_expression(assignment.value, None);
                } else {
                    let target_type = self.type_expression(assignment.target, None);
                    if let Some(carrier) = self.type_at_destination(
                        assignment.value,
                        target_type,
                        Destination::Assignment,
                    ) {
                        self.record_assignment_carried_lifetimes(
                            assignment.target,
                            assignment.value,
                            target_type,
                        );
                        if let Some(binding) = self.named_binding(assignment.target)
                            && !self.binding_has_compound_domain(binding)
                            && !binding
                                .domain
                                .is_some_and(|sym| self.is_compound_domain_symbol(sym))
                        {
                            self.check_binding_domain(
                                carrier,
                                binding.domain,
                                assignment.value,
                                Destination::Assignment,
                            );
                        }
                    }
                }
            }
            StatementNode::Call(call) => {
                let _ = self.type_expression(call.expression, None);
            }
            StatementNode::Expression(expression) => {
                let _ = self.type_expression(*expression, None);
            }
            StatementNode::Transition(transition_handle) => {
                let transition = self.ast.statements.transition(*transition_handle);
                let saved_scope_depth = self.local_bindings.len();
                let saved_equations = self.active_type_equations.len();
                let saved_secrecy = self.active_secrecy_refinements.len();
                let saved_variants = self.active_match_variants.len();
                for pattern in self.ast.statements.transition_patterns(transition.patterns) {
                    let subject_type = if pattern.subject.is_valid() {
                        let ty = self.type_expression(pattern.subject, None);
                        if let Some(subject_ty) = ty {
                            self.reject_classified_match_subject(pattern.subject, subject_ty);
                        }
                        ty
                    } else {
                        None
                    };
                    self.type_destructure_pattern(
                        pattern.pattern,
                        subject_type,
                        pattern.subject.is_valid().then_some(pattern.subject),
                    );
                    let mut seen_cases = (false, false);
                    self.push_secrecy_refinement_for_match_pattern(
                        pattern.subject,
                        MatchPattern::Destructure(pattern.pattern),
                        &mut seen_cases,
                    );
                }
                if let TransitionGuardNode::When(guard) = transition.guard {
                    self.check_bool_condition(guard);
                    self.push_secrecy_refinements_from_condition(guard);
                }
                for target_handle in transition.targets() {
                    self.type_transition_target(target_handle, return_type);
                }
                self.active_match_variants.truncate(saved_variants);
                self.active_secrecy_refinements.truncate(saved_secrecy);
                self.active_type_equations.truncate(saved_equations);
                self.local_bindings.truncate(saved_scope_depth);
            }
            StatementNode::Dispatch(dispatch_handle) => {
                // Only an authored dispatch restricts operator calls. The
                // parser also uses Transition for ordinary machine returns.
                let enclosing_transition = std::mem::replace(&mut self.in_transition, true);
                let dispatch = self.ast.statements.dispatch(*dispatch_handle);
                let mut subject_types = Vec::new();
                for &subject in self.ast.statements.expression_handles(dispatch.subjects) {
                    let subject_ty = self.type_expression(subject, None);
                    if let Some(ty) = subject_ty {
                        self.reject_classified_match_subject(subject, ty);
                    }
                    subject_types.push(subject_ty.map(|ty| (subject, ty)));
                }
                let mut seen_secrecy_cases = vec![(false, false); subject_types.len()];
                for arm in dispatch.arms.iter() {
                    let saved_scope_depth = self.local_bindings.len();
                    let saved_equations = self.active_type_equations.len();
                    let saved_secrecy = self.active_secrecy_refinements.len();
                    let saved_variants = self.active_match_variants.len();
                    if arm.patterns.is_empty() {
                        for (slot_index, subject_opt) in subject_types.iter().enumerate() {
                            if let Some((subject_handle, _)) = subject_opt
                                && let Some(seen) = seen_secrecy_cases.get_mut(slot_index)
                            {
                                self.push_secrecy_refinement_for_match_pattern(
                                    *subject_handle,
                                    MatchPattern::Wildcard,
                                    seen,
                                );
                            }
                        }
                    } else {
                        for (slot_index, slot) in arm.patterns.iter().enumerate() {
                            self.type_match_pattern(
                                slot.pattern,
                                subject_types.get(slot_index).copied().flatten(),
                            );
                            if let Some((subject_handle, _)) =
                                subject_types.get(slot_index).copied().flatten()
                                && let Some(seen) = seen_secrecy_cases.get_mut(slot_index)
                            {
                                self.push_secrecy_refinement_for_match_pattern(
                                    subject_handle,
                                    slot.pattern,
                                    seen,
                                );
                            }
                        }
                    }
                    if let TransitionGuardNode::When(guard) = arm.guard {
                        self.check_bool_condition(guard);
                        self.push_secrecy_refinements_from_condition(guard);
                    }
                    self.type_transition_target(arm.target, return_type);
                    self.active_match_variants.truncate(saved_variants);
                    self.active_secrecy_refinements.truncate(saved_secrecy);
                    self.active_type_equations.truncate(saved_equations);
                    self.local_bindings.truncate(saved_scope_depth);
                }
                self.in_transition = enclosing_transition;
            }
            StatementNode::AssemblyFact(fact) => {
                self.check_bool_condition(fact.expression);
            }
            StatementNode::ProofOutputBindingStatement(binding) => {
                let _ = self.type_expression(binding.call, None);
            }
            StatementNode::RootBinding(binding_handle) => {
                let binding = self.ast.statements.root_binding(*binding_handle);
                if binding.receiver.is_valid() {
                    let _ = self.type_expression(binding.receiver, None);
                }
                if binding.implementation_operand.is_valid() {
                    let _ = self.type_expression(binding.implementation_operand, None);
                }
            }
            StatementNode::Assembly(asm_handle) => {
                let graph = self.ast.statements.assembly(*asm_handle);
                for block in self.ast.statements.assembly_blocks(graph.blocks) {
                    for &instruction in self
                        .ast
                        .statements
                        .assembly_instructions(block.instructions)
                    {
                        self.type_statement(instruction, return_type);
                    }
                }
            }
            StatementNode::AuthoredAssembly(_) => {}
        }
    }

    pub(super) fn type_transition_target(
        &mut self,
        target_handle: syntax_trees::statement::TransitionTargetHandle,
        return_type: TypeId,
    ) {
        match self.ast.statements.transition_target(target_handle) {
            TransitionTargetNode::Value(expression) => {
                let expected_return = self.refine_type_with_active_secrecy(return_type);
                let _ = self.type_at_destination(
                    *expression,
                    Some(expected_return),
                    Destination::Result,
                );
                self.check_return_reference_lifetime(*expression, expected_return);
                if self.state_return_type_ref.is_valid() {
                    self.check_binding_domains(
                        expected_return,
                        self.state_return_type_ref,
                        *expression,
                        Destination::Result,
                    );
                }
            }
            TransitionTargetNode::Named(expression) => {
                let _ = self.type_expression(*expression, None);
            }
            TransitionTargetNode::Terminal => {}
        }
    }

    pub(super) fn check_bool_condition(&mut self, expression: ExpressionHandle) {
        // A condition needs truth, not a fixed storage width. Passing legacy
        // `bool` here forces nested `match` arms to reject sized booleans.
        let Some(raw_condition_type) = self.type_expression(expression, None) else {
            return;
        };
        let condition_type = self.refine_type_with_active_secrecy(raw_condition_type);
        if let Some((carrier, _)) = self.typed.type_pool.classified_scalar_parts(condition_type) {
            if (self.in_contract || self.in_mathematical_definition)
                && self.is_boolean_carrier(carrier)
            {
                return;
            }
            self.record_diagnostic(
                TypeRefusalKind::NonBoolCondition,
                self.ast.expressions.source_span(expression),
                Some(TypeId::BOOL),
                Some(condition_type),
                "control condition or short-circuit decision cannot depend on a classified Boolean; use `select` or explicit `declassify`".to_owned(),
            );
            return;
        }
        let peeled = self.typed.type_pool.peel_references(condition_type);
        let expected_boolean = if self.is_boolean_carrier(peeled) {
            peeled
        } else {
            TypeId::BOOL
        };
        if !self.is_boolean_carrier(condition_type)
            && condition_type != TypeId::NEVER
            && !self.refuse_implicit_read(expression, condition_type, expected_boolean)
        {
            self.record_refusal(
                TypeRefusalKind::NonBoolCondition,
                self.ast.expressions.source_span(expression),
                Some(TypeId::BOOL),
                Some(condition_type),
            );
        }
    }

    pub(super) fn collect_some_openings_in_type_ref(
        &self,
        handle: TypeReferenceHandle,
        names: &mut Vec<&'input str>,
        symbols: &mut Vec<SymbolId>,
        depth: u8,
    ) {
        if !handle.is_valid() || depth > 12 {
            return;
        }
        match self.ast.type_references.type_reference(handle) {
            TypeReferenceNode::SomeOpening(ident) => {
                names.push(ident.as_str(self.ast));
                if let Some(sym) = self.resolved.type_symbol(self.dense_index, handle) {
                    symbols.push(sym);
                }
            }
            TypeReferenceNode::Reference { referee, .. } => {
                self.collect_some_openings_in_type_ref(*referee, names, symbols, depth + 1);
            }
            TypeReferenceNode::Constrained { base_type, .. } => {
                self.collect_some_openings_in_type_ref(*base_type, names, symbols, depth + 1);
            }
            TypeReferenceNode::FixedArray { element_type, .. }
            | TypeReferenceNode::Slice { element_type } => {
                self.collect_some_openings_in_type_ref(*element_type, names, symbols, depth + 1);
            }
            TypeReferenceNode::Generic { arguments, .. } => {
                for &arg in self.ast.type_references.type_reference_handles(*arguments) {
                    self.collect_some_openings_in_type_ref(arg, names, symbols, depth + 1);
                }
            }
            TypeReferenceNode::StaticSelection(_)
            | TypeReferenceNode::ConstructorCarrier(_)
            | TypeReferenceNode::Callable { .. }
            | TypeReferenceNode::ConstExpression(_)
            | TypeReferenceNode::Named(_)
            | TypeReferenceNode::Unit => {}
        }
    }

    pub(super) fn type_ref_mentions_any_witness(
        &self,
        handle: TypeReferenceHandle,
        names: &[&str],
        symbols: &[SymbolId],
        depth: u8,
    ) -> bool {
        if !handle.is_valid() || depth > 12 {
            return false;
        }
        match self.ast.type_references.type_reference(handle) {
            TypeReferenceNode::Named(ident) => {
                let text = ident.as_str(self.ast);
                names.contains(&text)
                    || self
                        .resolved
                        .type_symbol(self.dense_index, handle)
                        .is_some_and(|sym| symbols.contains(&sym))
            }
            TypeReferenceNode::Reference { referee, .. } => {
                self.type_ref_mentions_any_witness(*referee, names, symbols, depth + 1)
            }
            TypeReferenceNode::Constrained { base_type, .. } => {
                self.type_ref_mentions_any_witness(*base_type, names, symbols, depth + 1)
            }
            TypeReferenceNode::FixedArray { element_type, .. }
            | TypeReferenceNode::Slice { element_type } => {
                self.type_ref_mentions_any_witness(*element_type, names, symbols, depth + 1)
            }
            TypeReferenceNode::Generic { arguments, .. } => self
                .ast
                .type_references
                .type_reference_handles(*arguments)
                .iter()
                .any(|&arg| self.type_ref_mentions_any_witness(arg, names, symbols, depth + 1)),
            TypeReferenceNode::StaticSelection(_)
            | TypeReferenceNode::ConstructorCarrier(_)
            | TypeReferenceNode::Callable { .. }
            | TypeReferenceNode::ConstExpression(_)
            | TypeReferenceNode::SomeOpening(_)
            | TypeReferenceNode::Unit => false,
        }
    }

    pub(super) fn type_ref_mentions_opened_witness(&self, handle: TypeReferenceHandle) -> bool {
        self.state_opened_packages.iter().any(|pkg| {
            self.type_ref_mentions_any_witness(handle, &pkg.witness_names, &pkg.witness_symbols, 0)
        })
    }

    pub(super) fn register_opened_package_binding(
        &mut self,
        binder_name: &'input str,
        type_ref: TypeReferenceHandle,
        initializer: Option<ExpressionHandle>,
    ) {
        let mut witness_names = Vec::new();
        let mut witness_symbols = Vec::new();
        self.collect_some_openings_in_type_ref(
            type_ref,
            &mut witness_names,
            &mut witness_symbols,
            0,
        );
        if witness_names.is_empty() && witness_symbols.is_empty() {
            return;
        }
        let collection_root = initializer.and_then(|mut expr| {
            for _ in 0..4 {
                match self.ast.expressions.expression(expr) {
                    ExpressionNode::Borrow(borrow) => expr = borrow.target,
                    ExpressionNode::Indexed(indexed) => {
                        if let ExpressionNode::Name { members, .. } =
                            self.ast.expressions.expression(indexed.collection)
                        {
                            let path = self.ast.expressions.identifier_path_members(*members);
                            if path.len() == 1 {
                                return Some(path[0].as_str(self.ast));
                            }
                        }
                        return None;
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
                    | ExpressionNode::Integer(_)
                    | ExpressionNode::Membership(_)
                    | ExpressionNode::Member(_)
                    | ExpressionNode::Name { .. }
                    | ExpressionNode::Range(_)
                    | ExpressionNode::RequirementBinding(_)
                    | ExpressionNode::StructLiteral(_)
                    | ExpressionNode::String(_)
                    | ExpressionNode::Unary(_)
                    | ExpressionNode::TypeExpression(_)
                    | ExpressionNode::ZeroValue(_) => return None,
                }
            }
            None
        });
        self.state_opened_packages.push(super::OpenedPackageState {
            binder_name,
            witness_names,
            witness_symbols,
            collection_root,
            dependent_locals: Vec::new(),
            invalidated: false,
        });
    }

    pub(super) fn record_dependent_package_local(
        &mut self,
        local_name: &'input str,
        type_ref: TypeReferenceHandle,
        initializer: Option<ExpressionHandle>,
    ) {
        if self.state_opened_packages.is_empty() {
            return;
        }
        let recv_name = initializer.and_then(|expr| {
            if let ExpressionNode::Member(member_handle) = self.ast.expressions.expression(expr)
                && let ExpressionNode::Name { members, .. } = self
                    .ast
                    .expressions
                    .expression(self.ast.expressions.member(*member_handle).receiver)
            {
                let path = self.ast.expressions.identifier_path_members(*members);
                if path.len() == 1 {
                    return Some(path[0].as_str(self.ast));
                }
            }
            None
        });
        for package_index in 0..self.state_opened_packages.len() {
            let pkg_binder = self.state_opened_packages[package_index].binder_name;
            let mentions = {
                let pkg = &self.state_opened_packages[package_index];
                self.type_ref_mentions_any_witness(
                    type_ref,
                    &pkg.witness_names,
                    &pkg.witness_symbols,
                    0,
                )
            };
            if mentions || recv_name == Some(pkg_binder) {
                self.state_opened_packages[package_index]
                    .dependent_locals
                    .push(local_name);
            }
        }
    }

    pub(super) fn invalidate_opened_packages_for_write(&mut self, target: ExpressionHandle) {
        if self.state_opened_packages.is_empty() || !target.is_valid() {
            return;
        }
        match self.ast.expressions.expression(target) {
            ExpressionNode::Unary(unary)
                if unary.operator == syntax_trees::expression::UnaryOperator::Dereference =>
            {
                if let ExpressionNode::Name { members, .. } =
                    self.ast.expressions.expression(unary.operand)
                {
                    let path = self.ast.expressions.identifier_path_members(*members);
                    if path.len() == 1 {
                        let name = path[0].as_str(self.ast);
                        for package in &mut self.state_opened_packages {
                            if package.binder_name == name {
                                package.invalidated = true;
                            }
                        }
                    }
                }
            }
            ExpressionNode::Indexed(indexed) => {
                if let ExpressionNode::Name { members, .. } =
                    self.ast.expressions.expression(indexed.collection)
                {
                    let path = self.ast.expressions.identifier_path_members(*members);
                    if path.len() == 1 {
                        let name = path[0].as_str(self.ast);
                        for package in &mut self.state_opened_packages {
                            if package.collection_root == Some(name) {
                                package.invalidated = true;
                            }
                        }
                    }
                }
            }
            ExpressionNode::Name { members, .. } => {
                let path = self.ast.expressions.identifier_path_members(*members);
                if path.len() == 1 {
                    let name = path[0].as_str(self.ast);
                    for package in &mut self.state_opened_packages {
                        if package.binder_name == name || package.collection_root == Some(name) {
                            package.invalidated = true;
                        }
                    }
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
            | ExpressionNode::ZeroValue(_) => {}
        }
    }
}
