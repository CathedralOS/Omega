use super::*;
use syntax_trees::expression::{MatchFieldAction, MatchPattern};
use syntax_trees::item::MachineBody;
use syntax_trees::statement::StatementHandle;

// =============================================================================
// Pass 3: Specialization closure & per-specialization dense slice population
// =============================================================================

fn collect_machine_expressions<'a>(
    syntax: &'a SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    machine: &Machine,
    default_body: Option<MachineBody>,
    guard_value: Option<&(impl Fn(ExpressionHandle) -> Option<bool> + ?Sized)>,
    out: &mut Vec<(ExpressionHandle, u32, &'a ExpressionNode)>,
    minimum_slot: &mut u32,
    maximum_slot: &mut u32,
) {
    if let Some(body) = default_body {
        for &statement in syntax.items.statements(body.statements) {
            collect_statement_expressions(
                syntax,
                dense_index,
                statement,
                guard_value,
                out,
                minimum_slot,
                maximum_slot,
            );
        }
    }
    for &state_handle in syntax.items.state_handles(machine.states) {
        let state = syntax.items.state(state_handle);
        for &statement_handle in syntax.items.statements(state.statements) {
            collect_statement_expressions(
                syntax,
                dense_index,
                statement_handle,
                guard_value,
                out,
                minimum_slot,
                maximum_slot,
            );
        }
    }
}

fn collect_statement_expressions<'a>(
    syntax: &'a SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    statement_handle: StatementHandle,
    guard_value: Option<&(impl Fn(ExpressionHandle) -> Option<bool> + ?Sized)>,
    out: &mut Vec<(ExpressionHandle, u32, &'a ExpressionNode)>,
    minimum_slot: &mut u32,
    maximum_slot: &mut u32,
) {
    if !statement_handle.is_valid() {
        return;
    }
    match syntax.statements.statement(statement_handle) {
        StatementNode::Expression(expression) => {
            collect_expression_tree(
                syntax,
                dense_index,
                *expression,
                out,
                minimum_slot,
                maximum_slot,
            );
        }
        StatementNode::Assignment(assignment) => {
            collect_expression_tree(
                syntax,
                dense_index,
                assignment.target,
                out,
                minimum_slot,
                maximum_slot,
            );
            collect_expression_tree(
                syntax,
                dense_index,
                assignment.value,
                out,
                minimum_slot,
                maximum_slot,
            );
        }
        StatementNode::Call(call) => {
            collect_expression_tree(
                syntax,
                dense_index,
                call.expression,
                out,
                minimum_slot,
                maximum_slot,
            );
        }
        StatementNode::LocalData(local_handle) => {
            let local = syntax.statements.local_data(*local_handle);
            collect_expression_tree(
                syntax,
                dense_index,
                local.initial_value,
                out,
                minimum_slot,
                maximum_slot,
            );
        }
        StatementNode::AssemblyFact(fact) => {
            collect_expression_tree(
                syntax,
                dense_index,
                fact.expression,
                out,
                minimum_slot,
                maximum_slot,
            );
        }
        StatementNode::ProofOutputBindingStatement(binding) => {
            collect_expression_tree(
                syntax,
                dense_index,
                binding.call,
                out,
                minimum_slot,
                maximum_slot,
            );
        }
        StatementNode::RootBinding(binding_handle) => {
            let binding = syntax.statements.root_binding(*binding_handle);
            collect_expression_tree(
                syntax,
                dense_index,
                binding.receiver,
                out,
                minimum_slot,
                maximum_slot,
            );
            collect_expression_tree(
                syntax,
                dense_index,
                binding.implementation_operand,
                out,
                minimum_slot,
                maximum_slot,
            );
        }
        StatementNode::Transition(transition_handle) => {
            let transition = syntax.statements.transition(*transition_handle);
            for pattern in syntax.statements.transition_patterns(transition.patterns) {
                collect_expression_tree(
                    syntax,
                    dense_index,
                    pattern.subject,
                    out,
                    minimum_slot,
                    maximum_slot,
                );
                collect_expression_tree(
                    syntax,
                    dense_index,
                    pattern.pattern.head,
                    out,
                    minimum_slot,
                    maximum_slot,
                );
                for field in syntax.expressions.match_fields(pattern.pattern.fields) {
                    if let MatchFieldAction::Equal(value) = field.action {
                        collect_expression_tree(
                            syntax,
                            dense_index,
                            value,
                            out,
                            minimum_slot,
                            maximum_slot,
                        );
                    }
                }
                collect_expression_tree(
                    syntax,
                    dense_index,
                    pattern.pattern.guard,
                    out,
                    minimum_slot,
                    maximum_slot,
                );
            }
            if let TransitionGuardNode::When(guard) = transition.guard {
                collect_expression_tree(
                    syntax,
                    dense_index,
                    guard,
                    out,
                    minimum_slot,
                    maximum_slot,
                );
            }
            for target_handle in transition.targets() {
                if let Some(target_expression) = syntax
                    .statements
                    .transition_target(target_handle)
                    .expression()
                {
                    collect_expression_tree(
                        syntax,
                        dense_index,
                        target_expression,
                        out,
                        minimum_slot,
                        maximum_slot,
                    );
                }
            }
        }
        StatementNode::Dispatch(dispatch_handle) => {
            let dispatch = syntax.statements.dispatch(*dispatch_handle);
            if dispatch.subjects.is_empty() {
                for arm in &dispatch.arms {
                    let selected = match arm.guard {
                        TransitionGuardNode::Always => Some(true),
                        TransitionGuardNode::When(guard) => {
                            collect_expression_tree(
                                syntax,
                                dense_index,
                                guard,
                                out,
                                minimum_slot,
                                maximum_slot,
                            );
                            guard_value.and_then(|eval| eval(guard))
                        }
                    };
                    if selected != Some(false)
                        && let Some(target) =
                            syntax.statements.transition_target(arm.target).expression()
                    {
                        collect_expression_tree(
                            syntax,
                            dense_index,
                            target,
                            out,
                            minimum_slot,
                            maximum_slot,
                        );
                    }
                    if selected == Some(true) {
                        break;
                    }
                }
                return;
            }
            dispatch.visit_operands(syntax, |operand| {
                collect_expression_tree(
                    syntax,
                    dense_index,
                    operand,
                    out,
                    minimum_slot,
                    maximum_slot,
                );
            });
        }
        StatementNode::Assembly(_) | StatementNode::AuthoredAssembly(_) => {}
    }
}

fn collect_expression_tree<'a>(
    syntax: &'a SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    expression: ExpressionHandle,
    out: &mut Vec<(ExpressionHandle, u32, &'a ExpressionNode)>,
    minimum_slot: &mut u32,
    maximum_slot: &mut u32,
) {
    if !expression.is_valid() {
        return;
    }
    let node = syntax.expressions.expression(expression);
    if let Some(global_slot) = dense_index.expression_slot(expression) {
        if global_slot < *minimum_slot {
            *minimum_slot = global_slot;
        }
        if global_slot > *maximum_slot {
            *maximum_slot = global_slot;
        }
        out.push((expression, global_slot, node));
    }
    match node {
        ExpressionNode::Boolean(_)
        | ExpressionNode::Integer(_)
        | ExpressionNode::Float(_)
        | ExpressionNode::UndeterminedNaN(_)
        | ExpressionNode::String(_)
        | ExpressionNode::Name { .. }
        | ExpressionNode::TypeExpression(_)
        | ExpressionNode::ZeroValue(_) => {}
        ExpressionNode::Unary(unary) => {
            collect_expression_tree(
                syntax,
                dense_index,
                unary.operand,
                out,
                minimum_slot,
                maximum_slot,
            );
        }
        ExpressionNode::Binary(binary) => {
            collect_expression_tree(
                syntax,
                dense_index,
                binary.left,
                out,
                minimum_slot,
                maximum_slot,
            );
            collect_expression_tree(
                syntax,
                dense_index,
                binary.right,
                out,
                minimum_slot,
                maximum_slot,
            );
        }
        ExpressionNode::Cast(cast_handle) => {
            let cast = syntax.expressions.cast(*cast_handle);
            collect_expression_tree(
                syntax,
                dense_index,
                cast.value,
                out,
                minimum_slot,
                maximum_slot,
            );
        }
        ExpressionNode::Borrow(borrow) => {
            collect_expression_tree(
                syntax,
                dense_index,
                borrow.target,
                out,
                minimum_slot,
                maximum_slot,
            );
        }
        ExpressionNode::Indexed(indexed) => {
            collect_expression_tree(
                syntax,
                dense_index,
                indexed.collection,
                out,
                minimum_slot,
                maximum_slot,
            );
            collect_expression_tree(
                syntax,
                dense_index,
                indexed.index,
                out,
                minimum_slot,
                maximum_slot,
            );
        }
        ExpressionNode::Range(range) => {
            collect_expression_tree(
                syntax,
                dense_index,
                range.start,
                out,
                minimum_slot,
                maximum_slot,
            );
            collect_expression_tree(
                syntax,
                dense_index,
                range.end,
                out,
                minimum_slot,
                maximum_slot,
            );
        }
        ExpressionNode::Membership(membership_handle) => {
            let membership = syntax.expressions.membership(*membership_handle);
            collect_expression_tree(
                syntax,
                dense_index,
                membership.value,
                out,
                minimum_slot,
                maximum_slot,
            );
        }
        ExpressionNode::Member(member_handle) => {
            let member = syntax.expressions.member(*member_handle);
            collect_expression_tree(
                syntax,
                dense_index,
                member.receiver,
                out,
                minimum_slot,
                maximum_slot,
            );
        }
        ExpressionNode::Atomic(atomic) => {
            collect_expression_tree(
                syntax,
                dense_index,
                atomic.value,
                out,
                minimum_slot,
                maximum_slot,
            );
            collect_expression_tree(
                syntax,
                dense_index,
                atomic.result,
                out,
                minimum_slot,
                maximum_slot,
            );
        }
        ExpressionNode::RequirementBinding(binding) => {
            collect_expression_tree(
                syntax,
                dense_index,
                binding.machine,
                out,
                minimum_slot,
                maximum_slot,
            );
        }
        ExpressionNode::SavedSubject(saved) => {
            collect_expression_tree(
                syntax,
                dense_index,
                saved.pattern_head,
                out,
                minimum_slot,
                maximum_slot,
            );
        }
        ExpressionNode::ArrayLiteral(elements) => {
            for &element in syntax.expressions.expression_handles(*elements) {
                collect_expression_tree(
                    syntax,
                    dense_index,
                    element,
                    out,
                    minimum_slot,
                    maximum_slot,
                );
            }
        }
        ExpressionNode::StructLiteral(literal_handle) => {
            let literal = syntax.expressions.struct_literal(*literal_handle);
            for field in syntax.expressions.struct_fields(literal.fields) {
                collect_expression_tree(
                    syntax,
                    dense_index,
                    field.value,
                    out,
                    minimum_slot,
                    maximum_slot,
                );
            }
        }
        ExpressionNode::Call(call) => {
            collect_expression_tree(
                syntax,
                dense_index,
                call.callee,
                out,
                minimum_slot,
                maximum_slot,
            );
            collect_expression_tree(
                syntax,
                dense_index,
                call.receiver,
                out,
                minimum_slot,
                maximum_slot,
            );
            for &argument in syntax.expressions.expression_handles(call.arguments) {
                collect_expression_tree(
                    syntax,
                    dense_index,
                    argument,
                    out,
                    minimum_slot,
                    maximum_slot,
                );
            }
        }
        ExpressionNode::Block(block) => {
            // Block statements do not inherit outer dispatch-guard pruning.
            for &statement in syntax.statements.block_statements(block.statements) {
                collect_statement_expressions(
                    syntax,
                    dense_index,
                    statement,
                    None::<&fn(ExpressionHandle) -> Option<bool>>,
                    out,
                    minimum_slot,
                    maximum_slot,
                );
            }
            collect_expression_tree(
                syntax,
                dense_index,
                block.tail,
                out,
                minimum_slot,
                maximum_slot,
            );
        }
        ExpressionNode::Match(dispatch) => {
            for &capture_handle in syntax.expressions.match_captures(*dispatch) {
                let subject = syntax.expressions.match_subject(capture_handle).subject;
                collect_expression_tree(
                    syntax,
                    dense_index,
                    subject,
                    out,
                    minimum_slot,
                    maximum_slot,
                );
            }
            for arm in syntax.expressions.match_arms(dispatch.arms) {
                for pattern in syntax.expressions.match_patterns(arm.patterns) {
                    match pattern {
                        MatchPattern::Wildcard => {}
                        MatchPattern::Value(value) => {
                            collect_expression_tree(
                                syntax,
                                dense_index,
                                *value,
                                out,
                                minimum_slot,
                                maximum_slot,
                            );
                        }
                        MatchPattern::Destructure(destructure) => {
                            collect_expression_tree(
                                syntax,
                                dense_index,
                                destructure.head,
                                out,
                                minimum_slot,
                                maximum_slot,
                            );
                            for field in syntax.expressions.match_fields(destructure.fields) {
                                if let MatchFieldAction::Equal(value) = field.action {
                                    collect_expression_tree(
                                        syntax,
                                        dense_index,
                                        value,
                                        out,
                                        minimum_slot,
                                        maximum_slot,
                                    );
                                }
                            }
                            collect_expression_tree(
                                syntax,
                                dense_index,
                                destructure.guard,
                                out,
                                minimum_slot,
                                maximum_slot,
                            );
                        }
                    }
                }
                collect_expression_tree(
                    syntax,
                    dense_index,
                    arm.guard,
                    out,
                    minimum_slot,
                    maximum_slot,
                );
                collect_expression_tree(
                    syntax,
                    dense_index,
                    arm.value,
                    out,
                    minimum_slot,
                    maximum_slot,
                );
            }
        }
    }
}

pub(super) fn close_specializations(
    inputs: PreparationInputs<'_>,
    index: &mut DeclarationIndex,
    prepared: &mut PreparedSideTable,
    worklist: &mut SpecializationWorklist,
    coercion_base: usize,
    coercion_start: usize,
) {
    let PreparationInputs {
        syntax,
        dense_index,
        resolved,
        typed,
    } = inputs;
    let mut spec_const_env = Vec::new();
    let mut active_spec_args: Vec<u32> = Vec::new();
    let mut call_type_args: Vec<u32> = Vec::new();
    let mut effective_caller_type_params: Vec<TypeParameter> = Vec::new();
    let mut effective_args: Vec<u32> = Vec::new();
    let mut call_arg_refs = Vec::new();
    let mut compound_types = CompoundTypeIndex::default();
    // Each visit needs only the kind. Scatter the sparse entries once in
    // insertion order, preserving the last coercion at a repeated slot.
    let total_expressions = dense_index.table_counts().expression_count;
    let coercion_len = total_expressions.saturating_sub(coercion_base);
    let mut coercions = vec![None; coercion_len];
    let start_entry = if coercion_start <= typed.coercions.len() {
        coercion_start
    } else {
        0
    };
    for entry in &typed.coercions[start_entry..] {
        if let Some(offset) = (entry.expression_slot as usize).checked_sub(coercion_base)
            && let Some(slot) = coercions.get_mut(offset)
        {
            *slot = Some(entry.kind);
        }
    }
    let has_trait_defaults =
        !typed.trait_default_calls.is_empty() || !typed.inherited_conformance_defaults.is_empty();
    let mut machine_expressions: Vec<(ExpressionHandle, u32, &ExpressionNode)> = Vec::new();

    while let Some(next) = worklist.pop() {
        let caller_spec = match next {
            Ok(id) => id,
            Err(refusal) => {
                prepared.record_refusal(refusal);
                break;
            }
        };

        let Some(spec_header) = prepared.specialization(caller_spec).copied() else {
            continue;
        };
        let caller_conformance_owner =
            prepared_source::side_table::decode_conformance_method_symbol(
                spec_header.declaration_symbol_id,
            )
            .or_else(|| {
                spec_header
                    .enclosing_method
                    .and_then(|method| prepared.specialization(method))
                    .and_then(|enclosing| {
                        prepared_source::side_table::decode_conformance_method_symbol(
                            enclosing.declaration_symbol_id,
                        )
                    })
            })
            .map_or(0, |(conf_sym, _)| conf_sym);
        let Some(template_record) = index.machine_by_symbol(spec_header.declaration_symbol_id)
        else {
            continue;
        };
        let Some(machine) = index.machine_syntax(syntax, template_record) else {
            continue;
        };

        // Copy active specialization type arguments into a reused scratch buffer so
        // `prepared` can be mutated freely while visiting the frozen body.
        active_spec_args.clear();
        active_spec_args.extend_from_slice(prepared.specialization_type_args(caller_spec));
        let enclosing_conf_params: &[TypeParameter] =
            if template_record.enclosing_type_params_len > 0 {
                let start = template_record.enclosing_type_params_start as usize;
                let end = start + template_record.enclosing_type_params_len as usize;
                &index.catalog().enclosing_type_params[start..end]
            } else {
                match template_record.body_source {
                    MachineBodySource::ConformanceMember {
                        conformance_item, ..
                    } => match syntax.items.item(conformance_item) {
                        Item::Conformance(conformance) => {
                            syntax.items.type_parameters(conformance.type_parameters)
                        }
                        Item::Capability(_)
                        | Item::Const(_)
                        | Item::Data(_)
                        | Item::Domain(_)
                        | Item::Measure(_)
                        | Item::Package(_)
                        | Item::Use(_)
                        | Item::Machine(_)
                        | Item::Trait(_)
                        | Item::TypeAlias(_) => &[],
                    },
                    MachineBodySource::TraitDefault { trait_item, .. } => {
                        match syntax.items.item(trait_item) {
                            Item::Trait(definition) => {
                                syntax.items.type_parameters(definition.type_parameters)
                            }
                            Item::Capability(_)
                            | Item::Conformance(_)
                            | Item::Const(_)
                            | Item::Data(_)
                            | Item::Domain(_)
                            | Item::Measure(_)
                            | Item::Package(_)
                            | Item::Use(_)
                            | Item::Machine(_)
                            | Item::TypeAlias(_) => &[],
                        }
                    }
                    MachineBodySource::RootItem(_) => &[],
                }
            };
        let machine_type_params = syntax.items.type_parameters(machine.type_parameters);
        effective_caller_type_params.clear();
        effective_caller_type_params.extend_from_slice(enclosing_conf_params);
        effective_caller_type_params.extend_from_slice(machine_type_params);
        build_spec_const_env(
            &mut spec_const_env,
            resolved,
            typed,
            prepared,
            enclosing_conf_params,
            machine_type_params,
            &active_spec_args,
        );

        // Walk the frozen template body once to collect `(expression, global_slot, node)` and
        // compute its dense `[base, base + count)` span, then iterate flat in memory.
        let default_body = match template_record.body_source {
            MachineBodySource::TraitDefault { signature, .. } => {
                syntax.items.state_signature(signature).default_body
            }
            MachineBodySource::RootItem(_) | MachineBodySource::ConformanceMember { .. } => None,
        };
        machine_expressions.clear();
        let mut minimum_slot = u32::MAX;
        let mut maximum_slot = 0u32;
        if active_spec_args.is_empty() {
            collect_machine_expressions(
                syntax,
                dense_index,
                machine,
                default_body,
                None::<&fn(ExpressionHandle) -> Option<bool>>,
                &mut machine_expressions,
                &mut minimum_slot,
                &mut maximum_slot,
            );
        } else {
            let guard_value = |guard| {
                specialized_type_guard(
                    inputs,
                    guard,
                    &effective_caller_type_params,
                    &active_spec_args,
                )
            };
            collect_machine_expressions(
                syntax,
                dense_index,
                machine,
                default_body,
                Some(&guard_value),
                &mut machine_expressions,
                &mut minimum_slot,
                &mut maximum_slot,
            );
        }
        if machine_expressions.is_empty() {
            continue;
        }
        let body_expression_base = minimum_slot;
        let body_expression_count = maximum_slot - minimum_slot + 1;
        let Some(spec_header) = prepared.initialize_specialization_body_span(
            caller_spec,
            body_expression_base,
            body_expression_count,
        ) else {
            continue;
        };
        let spec_base = spec_header.body_expression_base;
        let spec_count = spec_header.body_expression_count;
        let types_offset = spec_header.specialized_types.offset as usize;
        let symbols_offset = spec_header.specialized_symbols.offset as usize;
        let coercions_offset = spec_header.specialized_coercions.offset as usize;
        let consts_offset = spec_header.specialized_consts.offset as usize;

        // Pass A (reverse pre-order: children before parents): fold constant expressions
        // directly into this specialization's L1-hot `spec_expr_consts` slice.
        {
            let indexed_inputs = inputs.with_index(index);
            for &(expression, global_slot, expr_node) in machine_expressions.iter().rev() {
                let Some(local_index) = global_slot
                    .checked_sub(spec_base)
                    .filter(|&local| local < spec_count)
                else {
                    continue;
                };
                if let Some(const_id) = fold_body_expression_const(
                    indexed_inputs,
                    prepared,
                    expression,
                    global_slot,
                    expr_node,
                    spec_base,
                    spec_count,
                    consts_offset,
                    spec_header.declaration_symbol_id,
                    &spec_const_env,
                ) {
                    prepared.spec_expr_consts[consts_offset + local_index as usize] =
                        const_id.raw();
                }
            }
        }

        // Pass B (forward pre-order): populate specialized type/symbol/coercion slices
        // and close call targets in deterministic discovery order.
        for &(expression, global_slot, expr_node) in &machine_expressions {
            let Some(local_index) = global_slot
                .checked_sub(spec_base)
                .filter(|&local| local < spec_count)
            else {
                continue;
            };
            let local_usize = local_index as usize;

            // 1. Specialized type (substitute GenericParam when present).
            let specialized_type =
                typed
                    .expression_type(global_slot)
                    .map_or(NONE_SENTINEL, |raw| {
                        if active_spec_args.is_empty() {
                            raw.raw()
                        } else {
                            substitute_type_id_with_params(
                                raw,
                                Some(resolved),
                                typed,
                                &effective_caller_type_params,
                                &active_spec_args,
                                Some(&mut compound_types),
                            )
                        }
                    });
            if specialized_type != NONE_SENTINEL {
                prepared.spec_expr_types[types_offset + local_usize] = specialized_type;
            }

            // 2. Specialized resolved symbol (overloaded call target or resolved expr symbol).
            let specialized_symbol = if matches!(expr_node, ExpressionNode::Call(_)) {
                typed
                    .call_target_for_expression(global_slot)
                    .or_else(|| resolved_expression_symbol_by_slot(resolved, global_slot))
                    .unwrap_or(NONE_SENTINEL)
            } else {
                resolved_expression_symbol_by_slot(resolved, global_slot).unwrap_or(NONE_SENTINEL)
            };
            if specialized_symbol != NONE_SENTINEL {
                prepared.spec_expr_symbols[symbols_offset + local_usize] = specialized_symbol;
            }

            // 3. Specialized coercion.
            let specialized_coercion = (global_slot as usize)
                .checked_sub(coercion_base)
                .and_then(|offset| coercions.get(offset).copied().flatten())
                .map_or(NONE_SENTINEL, |kind| kind as u32);
            if specialized_coercion != NONE_SENTINEL {
                prepared.spec_expr_coercions[coercions_offset + local_usize] = specialized_coercion;
            }

            // 4. Call site target closure and generic specialization discovery.
            if let ExpressionNode::Call(call) = expr_node {
                if let Some(route) = resolved.call_route_for_slot(global_slot)
                    && route.is_selection()
                {
                    prepared.record_closed_call(
                        caller_spec,
                        local_index,
                        PreparedCallTarget::Selection {
                            request_id: u32::from(route.operation),
                        },
                    );
                    continue;
                }

                let mut pre_resolved_direct: Option<MachineTemplateRecord> = None;
                let inherited = if has_trait_defaults {
                    typed.trait_default_call(global_slot).or_else(|| {
                        // A bare requirement inside a default's lexical subtree uses
                        // the selected conformance, including inherited defaults.
                        if call.receiver.is_valid()
                            || !call.callee.is_valid()
                            || typed.inherited_conformance_defaults.is_empty()
                        {
                            return None;
                        }
                        if specialized_symbol != NONE_SENTINEL {
                            pre_resolved_direct = index.machine_by_symbol(specialized_symbol);
                            if pre_resolved_direct.is_some() {
                                return None;
                            }
                        }
                        let ExpressionNode::Name { members, .. } =
                            syntax.expressions.expression(call.callee)
                        else {
                            return None;
                        };
                        let [name] = syntax.expressions.identifier_path_members(*members) else {
                            return None;
                        };
                        let owner = spec_header.enclosing_method.unwrap_or(caller_spec);
                        let (conformance, _) =
                            prepared_source::side_table::decode_conformance_method_symbol(
                                prepared.specialization(owner)?.declaration_symbol_id,
                            )?;
                        let mut candidates =
                            typed
                                .inherited_conformance_defaults
                                .iter()
                                .filter(|default| {
                                    if default.conformance_symbol != conformance {
                                        return false;
                                    }
                                    let symbol = synthesized_conformance_method_symbol(
                                        conformance,
                                        default.member_index as usize,
                                    );
                                    index
                                        .machine_by_symbol(symbol)
                                        .and_then(|method| index.machine_syntax(syntax, method))
                                        .is_some_and(|candidate| {
                                            candidate.name.as_str(syntax) == name.as_str(syntax)
                                        })
                                });
                        let selected = candidates.next()?;
                        candidates.next().is_none().then_some(selected)
                    })
                } else {
                    None
                };
                let mut callee_symbol_id = inherited
                    .map(|call| {
                        synthesized_conformance_method_symbol(
                            call.conformance_symbol,
                            call.member_index as usize,
                        )
                    })
                    .or_else(|| (specialized_symbol != NONE_SENTINEL).then_some(specialized_symbol))
                    .or_else(|| {
                        call.callee
                            .is_valid()
                            .then(|| resolved.expression_symbol(dense_index, call.callee))
                            .flatten()
                            .map(|symbol| symbol.raw())
                    })
                    .unwrap_or(NONE_SENTINEL);

                if !active_spec_args.is_empty()
                    && !call.receiver.is_valid()
                    && call.callee.is_valid()
                    && let ExpressionNode::Name { members, .. } =
                        syntax.expressions.expression(call.callee)
                    && let [ident] = syntax.expressions.identifier_path_members(*members)
                    && let Some(param_idx) = effective_caller_type_params
                        .iter()
                        .position(|tp| tp.name.as_str(syntax) == ident.as_str(syntax))
                    && let Some(&raw_bound) = active_spec_args.get(param_idx)
                {
                    if let Some(target_spec) =
                        prepared_source::side_table::decode_spec_callable(raw_bound)
                    {
                        prepared.record_closed_call(
                            caller_spec,
                            local_index,
                            PreparedCallTarget::Machine {
                                spec_id: target_spec,
                            },
                        );
                        continue;
                    }
                    if let Some(poly_sym) =
                        prepared_source::side_table::decode_spec_symbol(raw_bound).or_else(|| {
                            if let Some(
                            prepared_source::side_table::StaticSyntaxArgument::RequirementBinding {
                                machine_symbol,
                                ..
                            },
                        ) = prepared.decode_syntax_argument(raw_bound)
                        {
                            Some(machine_symbol)
                        } else {
                            None
                        }
                        })
                        && let Some(poly_template) = index.machine_by_symbol(poly_sym)
                    {
                        callee_symbol_id = poly_sym;
                        pre_resolved_direct = Some(poly_template);
                    }
                }

                if callee_symbol_id == NONE_SENTINEL {
                    if call.callee.is_valid()
                        && let Some(callee_slot) = dense_index.expression_slot(call.callee)
                        && let Some(callee_type) = typed.expression_type(callee_slot)
                    {
                        let specialized_callee =
                            substitute_type_id(callee_type, typed, &active_spec_args);
                        if is_callable_type(specialized_callee, typed) {
                            prepared.record_closed_call(
                                caller_spec,
                                local_index,
                                PreparedCallTarget::Boundary { application_id: 0 },
                            );
                            continue;
                        }
                    }
                    if call.receiver.is_valid() {
                        if call.target_is_static {
                            // Applied trait requirement call (e.g. `Identity::<Value>::identity(v)`):
                            // dispatched at the trait boundary rather than as a direct machine symbol.
                            prepared.record_closed_call(
                                caller_spec,
                                local_index,
                                PreparedCallTarget::Boundary { application_id: 0 },
                            );
                            continue;
                        }
                        let method_name = call.target.as_str(syntax);
                        let receiver_type = dense_index
                            .expression_slot(call.receiver)
                            .and_then(|slot| typed.expression_type(slot))
                            .map(|raw_type| substitute_type_id(raw_type, typed, &active_spec_args))
                            .and_then(|ty| unwrap_reference_carrier(ty, typed));
                        if let Some(carrier_type) = receiver_type
                            && let Some(carrier_row) = typed.type_pool.row(carrier_type)
                        {
                            let is_builtin_slice_len =
                                matches!(carrier_row.kind, TypeKind::Slice | TypeKind::Array)
                                    && method_name == "len"
                                    && syntax
                                        .expressions
                                        .expression_handles(call.arguments)
                                        .is_empty();
                            let is_data_carrier = matches!(
                                carrier_row.kind,
                                TypeKind::Data | TypeKind::GenericInstance
                            );
                            if is_builtin_slice_len
                                || (is_data_carrier
                                    && ((index.is_atomic_type_symbol(carrier_row.data_first)
                                        && is_builtin_atomic_method(method_name))
                                        || typed.build_method(global_slot).is_some()
                                        || data_symbol_has_callable_field(
                                            syntax,
                                            dense_index,
                                            typed,
                                            index,
                                            carrier_row.data_first,
                                            method_name,
                                        )
                                        || trait_symbol_has_method(
                                            syntax,
                                            dense_index,
                                            resolved,
                                            index,
                                            carrier_row.data_first,
                                            method_name,
                                        )))
                            {
                                prepared.record_closed_call(
                                    caller_spec,
                                    local_index,
                                    PreparedCallTarget::Boundary { application_id: 0 },
                                );
                                continue;
                            }
                        }
                    }
                    let (span_start, span_end) = expression_span_bounds(syntax, expression);
                    prepared.record_refusal(PrepareRefusal {
                        kind: PrepareRefusalKind::UnresolvedCallTarget,
                        span_start,
                        span_end,
                        related_symbol_id: spec_header.declaration_symbol_id,
                        specialization: Some(caller_spec),
                    });
                    continue;
                }

                // Collect explicit static type/const arguments from `call.machine_arguments`
                // and (if present) from an applied `call.callee` name.
                let caller_type_params: &[TypeParameter] = &effective_caller_type_params;
                let explicit_static_args: &[StaticMachineArgument] =
                    if !call.machine_arguments.is_empty() {
                        &call.machine_arguments
                    } else if call.callee.is_valid()
                        && let ExpressionNode::Name {
                            application: Some(application),
                            ..
                        } = syntax.expressions.expression(call.callee)
                    {
                        &application.arguments
                    } else {
                        &[]
                    };
                let direct_template = if let Some(found) = pre_resolved_direct
                    && found.symbol_id == callee_symbol_id
                {
                    Some(found)
                } else {
                    index.machine_by_symbol(callee_symbol_id)
                };

                // Fast path: monomorphic direct call with no explicit static arguments,
                // no inherited trait default, and an already-registered monomorphic SpecId.
                if explicit_static_args.is_empty()
                    && inherited.is_none()
                    && let Some(callee_template) = direct_template
                    && !callee_template.is_bodyless
                    && callee_template.generic_param_count == 0
                    && callee_template.enclosing_generic_param_count == 0
                    && let Some(callee_spec_id) = callee_template.monomorphic_spec_id
                    && !(callee_template.is_nested
                        && matches!(callee_template.body_source, MachineBodySource::RootItem(_))
                        && (matches!(
                            template_record.body_source,
                            MachineBodySource::TraitDefault { .. }
                                | MachineBodySource::ConformanceMember { .. }
                        ) || spec_header.enclosing_method.is_some()))
                {
                    if matches!(
                        callee_template.body_source,
                        MachineBodySource::ConformanceMember { .. }
                    ) {
                        prepared.metrics.conformance_checks_count =
                            prepared.metrics.conformance_checks_count.saturating_add(1);
                    }
                    prepared.record_closed_call(
                        caller_spec,
                        local_index,
                        PreparedCallTarget::Machine {
                            spec_id: callee_spec_id,
                        },
                    );
                    continue;
                }

                let specialization_scope = ActiveSpecializationScope {
                    caller_type_params,
                    active_spec_args: &active_spec_args,
                    spec_const_env: &spec_const_env,
                    owner_symbol_id: spec_header.declaration_symbol_id,
                };
                call_type_args.clear();
                if !explicit_static_args.is_empty() {
                    collect_static_call_args(
                        inputs.with_index(index),
                        prepared,
                        StaticCallArguments {
                            arguments: explicit_static_args,
                            call_slot: Some(global_slot),
                        },
                        specialization_scope,
                        &mut call_type_args,
                    );
                }
                if !explicit_static_args.is_empty()
                    && let Some(callee_template) = direct_template
                    && let Some(callee_decl) = index.machine_syntax(syntax, callee_template)
                {
                    let callee_tparams = syntax.items.type_parameters(callee_decl.type_parameters);
                    for ((argument, encoded), callee_tp) in explicit_static_args
                        .iter()
                        .zip(&mut call_type_args)
                        .zip(callee_tparams.iter())
                    {
                        if matches!(callee_tp.kind, TypeParameterKind::Const { .. })
                            && prepared_source::side_table::decode_spec_symbol(*encoded).is_none()
                            && decode_spec_const_value(*encoded).is_none()
                            && prepared.decode_syntax_argument(*encoded).is_none()
                            && let Some(symbol) =
                                resolved.static_argument_symbol(dense_index, argument)
                            && index.machine_by_symbol(symbol.raw()).is_some()
                            && let Some(spec_sym) =
                                prepared_source::side_table::encode_spec_symbol(symbol.raw())
                        {
                            *encoded = spec_sym;
                        }
                    }
                }

                // An applied machine argument must carry its own specialization.
                // Its enclosing call can have no type arguments at all, or a
                // different ordering, so reconstructing the target there loses information.
                for (argument, encoded) in explicit_static_args.iter().zip(&mut call_type_args) {
                    let Some(template) = resolved
                        .static_argument_symbol(dense_index, argument)
                        .and_then(|symbol| index.machine_by_symbol(symbol.raw()))
                    else {
                        continue;
                    };
                    if template.is_bodyless {
                        continue;
                    }
                    let enclosing_count = template.enclosing_generic_param_count;
                    let has_enclosing =
                        enclosing_count > 0 && active_spec_args.len() >= enclosing_count;
                    if let Some(application) = argument.application.as_ref() {
                        if application.arguments.is_empty()
                            || template.generic_param_count != application.arguments.len()
                        {
                            continue;
                        }
                        effective_args.clear();
                        if has_enclosing {
                            effective_args.extend_from_slice(&active_spec_args[..enclosing_count]);
                        }
                        collect_static_call_args(
                            inputs.with_index(index),
                            prepared,
                            StaticCallArguments {
                                arguments: &application.arguments,
                                call_slot: None,
                            },
                            specialization_scope,
                            &mut effective_args,
                        );
                        let expected_len = template.generic_param_count
                            + if has_enclosing { enclosing_count } else { 0 };
                        if effective_args.len() != expected_len {
                            continue;
                        }
                    } else if has_enclosing && template.generic_param_count == 0 {
                        effective_args.clear();
                        effective_args.extend_from_slice(&active_spec_args[..enclosing_count]);
                    } else {
                        continue;
                    }
                    let before = prepared.specialization_count();
                    if let Some(target) = prepared.register_specialization(
                        template.symbol_id,
                        template.declaration_index,
                        template.is_nested,
                        &effective_args,
                        0,
                        0,
                    ) {
                        if prepared.specialization_count() > before {
                            worklist.push(target);
                        }
                        *encoded = prepared_source::side_table::encode_spec_callable(target);
                    }
                }

                if matches!(
                    resolved.intrinsic(callee_symbol_id),
                    Some(
                        symbol_resolved_trees::side_table::IntrinsicDeclaration::CodeLayout
                            | symbol_resolved_trees::side_table::IntrinsicDeclaration::Address
                    )
                ) && call_type_args.len() == 1
                {
                    let target_spec =
                        prepared_source::side_table::decode_spec_callable(call_type_args[0])
                            .or_else(|| {
                                let symbol = prepared_source::side_table::decode_spec_symbol(
                                    call_type_args[0],
                                )?;
                                let template = index.machine_by_symbol(symbol)?;
                                if template.is_bodyless || template.generic_param_count != 0 {
                                    return None;
                                }
                                let before = prepared.specialization_count();
                                let spec = prepared.register_specialization(
                                    template.symbol_id,
                                    template.declaration_index,
                                    template.is_nested,
                                    &[],
                                    0,
                                    0,
                                )?;
                                if prepared.specialization_count() > before {
                                    worklist.push(spec);
                                }
                                Some(spec)
                            });
                    if let Some(target_spec) = target_spec {
                        prepared.record_closed_call(
                            caller_spec,
                            local_index,
                            PreparedCallTarget::Machine {
                                spec_id: target_spec,
                            },
                        );
                        continue;
                    }
                }

                if let Some(default) = inherited {
                    let template = direct_template;
                    let application = typed.type_pool.row(default.trait_application);
                    if let (Some(template), Some(application)) = (template, application)
                        && matches!(template.body_source, MachineBodySource::TraitDefault { .. })
                        && prepared_source::side_table::decode_conformance_method_symbol(
                            callee_symbol_id,
                        ) == Some((default.conformance_symbol, default.member_index as usize))
                        && template.generic_param_count
                            == application.data_third as usize + call_type_args.len()
                    {
                        let captured = typed
                            .type_pool
                            .arguments_slice(application.data_second, application.data_third);
                        call_type_args.splice(
                            0..0,
                            captured.iter().map(|&raw| {
                                TypeId::new(raw).map_or(NONE_SENTINEL, |ty| {
                                    substitute_type_id(ty, typed, &active_spec_args)
                                })
                            }),
                        );
                    } else {
                        let (span_start, span_end) = expression_span_bounds(syntax, expression);
                        prepared.record_refusal(PrepareRefusal {
                            kind: PrepareRefusalKind::ConformanceMismatch,
                            span_start,
                            span_end,
                            related_symbol_id: default.conformance_symbol,
                            specialization: Some(caller_spec),
                        });
                        continue;
                    }
                }
                // A trait call with an explicit witness (Trait::method::<I>)
                // selects a member of I. The witness is consumed by dispatch,
                // before applying the remaining arguments to the member itself.
                let traits = ResolvedTraits {
                    syntax,
                    dense_index,
                    resolved,
                    declarations: index,
                };
                let witness = if inherited.is_none()
                    && !explicit_static_args.is_empty()
                    && explicit_static_args.len() == call_type_args.len()
                {
                    typed.trait_method(global_slot).and_then(|method| {
                        let argument = *call_type_args.first()?;
                        let implementation = prepared_source::side_table::decode_spec_symbol(
                            argument,
                        )
                        .or_else(|| {
                            let descriptor = typed.type_pool.row(TypeId::new(argument)?)?;
                            (descriptor.kind == TypeKind::Data).then_some(descriptor.data_first)
                        })?;
                        let symbol =
                            symbol_resolved_trees::side_table::SymbolId::new(implementation)?;
                        let implemented = resolved.conformance_trait(symbol)?;
                        if !traits.satisfies(implemented.raw(), method.trait_symbol) {
                            return None;
                        }
                        let definition = traits.definition(method.trait_symbol)?;
                        let signature = *syntax
                            .items
                            .state_signatures(definition.machines)
                            .get(method.signature_index as usize)?;
                        let member_name =
                            syntax.items.state_signature(signature).name.as_str(syntax);
                        let (template, _) = index.find_conformance_method_for_argument(
                            syntax,
                            typed,
                            argument,
                            member_name,
                        )?;
                        Some(template)
                    })
                } else {
                    None
                };
                let explicit_static_args = if witness.is_some() {
                    call_type_args.remove(0);
                    &explicit_static_args[1..]
                } else {
                    explicit_static_args
                };

                let mut direct_or_conformance_template =
                    witness.or(direct_template).or_else(|| {
                        if !call.receiver.is_valid() {
                            return None;
                        }
                        let receiver_specialized_type = dense_index
                            .expression_slot(call.receiver)
                            .and_then(|slot| typed.expression_type(slot))
                            .map(|raw_type| substitute_type_id(raw_type, typed, &active_spec_args))
                            .unwrap_or(NONE_SENTINEL);
                        let method_name = call.target.as_str(syntax);
                        index.find_conformance_method(
                            syntax,
                            receiver_specialized_type,
                            method_name,
                        )
                    });

                // Inside a copied trait default or its nested helper, a bare call to a sibling
                // trait requirement (e.g. `next(7u64)`) dispatches to the owning conformance.
                if direct_or_conformance_template.is_none()
                    && caller_conformance_owner != 0
                    && !call.receiver.is_valid()
                {
                    let bare_name = if !call.target.as_str(syntax).is_empty() {
                        Some(call.target.as_str(syntax))
                    } else if call.callee.is_valid()
                        && let ExpressionNode::Name { members, .. } =
                            syntax.expressions.expression(call.callee)
                        && let [single] = syntax.expressions.identifier_path_members(*members)
                    {
                        Some(single.as_str(syntax))
                    } else {
                        None
                    };
                    if let Some(method_name) = bare_name
                        && let Some(encoded_owner) = prepared_source::side_table::encode_spec_symbol(
                            caller_conformance_owner,
                        )
                        && let Some((sibling_tmpl, _)) = index.find_conformance_method_for_argument(
                            syntax,
                            typed,
                            encoded_owner,
                            method_name,
                        )
                    {
                        if sibling_tmpl.generic_param_count > 0
                            && call_type_args.is_empty()
                            && active_spec_args.len() >= sibling_tmpl.generic_param_count
                        {
                            call_type_args.extend_from_slice(
                                &active_spec_args[..sibling_tmpl.generic_param_count],
                            );
                        }
                        direct_or_conformance_template = Some(sibling_tmpl);
                    }
                }

                // Resolve static calls on a named conformance (`TraversalCode::traverse::<quiet>`)
                // or on a `const` generic trait parameter (`Implementation::read()`,
                // `Implementation::value::<7>(7)`) to their concrete conformance member template.
                if direct_or_conformance_template.is_none() {
                    let static_qualifier: Option<(&str, &str)> = if call.receiver.is_valid()
                        && call.target_is_static
                        && let ExpressionNode::Name { members, .. } =
                            syntax.expressions.expression(call.receiver)
                        && let Some(recv_ident) =
                            syntax.expressions.identifier_path_members(*members).last()
                    {
                        Some((recv_ident.as_str(syntax), call.target.as_str(syntax)))
                    } else if call.callee.is_valid()
                        && let ExpressionNode::Name { members, .. } =
                            syntax.expressions.expression(call.callee)
                    {
                        let idents = syntax.expressions.identifier_path_members(*members);
                        if idents.len() >= 2 {
                            Some((
                                idents[idents.len() - 2].as_str(syntax),
                                idents[idents.len() - 1].as_str(syntax),
                            ))
                        } else {
                            None
                        }
                    } else {
                        None
                    };
                    if let Some((qualifier, method_name)) = static_qualifier {
                        let binder = caller_type_params
                            .iter()
                            .enumerate()
                            .find(|(_, parameter)| parameter.name.as_str(syntax) == qualifier);
                        if let Some((param_idx, caller_param)) = binder
                            && let Some(&raw_tag) = active_spec_args.get(param_idx)
                            && let Some((template, conf_item)) = index
                                .find_conformance_method_for_argument(
                                    syntax,
                                    typed,
                                    raw_tag,
                                    method_name,
                                )
                        {
                            // Match conformance header type/const parameters from the caller's
                            // `const Implementation: Trait<Args...>` constraint against
                            // `Conformance<Params...> satisfies Trait<TraitArgs...>`.
                            effective_args.clear();
                            if let Item::Conformance(conformance) = syntax.items.item(conf_item) {
                                let conf_tparams =
                                    syntax.items.type_parameters(conformance.type_parameters);
                                if !conf_tparams.is_empty()
                                    && let Some(tag_ty) = TypeId::new(raw_tag)
                                    && let Some(tag_row) = typed.type_pool.row(tag_ty)
                                    && tag_row.kind == TypeKind::GenericInstance
                                {
                                    let applied = typed
                                        .type_pool
                                        .arguments_slice(tag_row.data_second, tag_row.data_third);
                                    if applied.len() == conf_tparams.len() {
                                        // Only accept pre-applied conformance arguments when every
                                        // parameter is already closed. When an outer generic
                                        // forwards an open expression such as `Selected<Base + 4>`
                                        // or `Selected<([Base, Base + 4])>`, Stage 03 leaves the
                                        // operand's raw `TypeId` on the `GenericInstance`; copying
                                        // it here leaks a type index as a constant value instead of
                                        // matching against the specialized trait arguments below.
                                        let all_closed =
                                            conf_tparams.iter().zip(applied.iter()).all(
                                                |(conf_tp, &arg)| match conf_tp.kind {
                                                    TypeParameterKind::Const { .. }
                                                    | TypeParameterKind::Value { .. } => {
                                                        prepared_source::side_table::decode_spec_const_value(arg)
                                                            .is_some()
                                                            || TypeId::new(arg)
                                                                .and_then(|ty| {
                                                                    typed.type_pool.row(ty)
                                                                })
                                                                .is_some_and(|row| {
                                                                    row.kind
                                                                        == TypeKind::ConstInteger
                                                                })
                                                    }
                                                    TypeParameterKind::Type => TypeId::new(arg)
                                                        .and_then(|ty| typed.type_pool.row(ty))
                                                        .is_some_and(|row| {
                                                            row.kind != TypeKind::GenericParam
                                                        }),
                                                    TypeParameterKind::Implementation
                                                    | TypeParameterKind::Proof { .. }
                                                    | TypeParameterKind::Machine { .. }
                                                    | TypeParameterKind::Proposition { .. }
                                                    | TypeParameterKind::SomeType => true,
                                                },
                                            );
                                        if all_closed {
                                            effective_args.extend_from_slice(applied);
                                        }
                                    }
                                }
                                if !conf_tparams.is_empty() && effective_args.is_empty() {
                                    let conf_trait_args = syntax
                                        .type_references
                                        .type_reference_handles(conformance.trait_arguments);
                                    let param_trait_args: &[TypeReferenceHandle] =
                                        match caller_param.kind {
                                            TypeParameterKind::Const { type_reference }
                                                if type_reference.is_valid() =>
                                            {
                                                match syntax
                                                    .type_references
                                                    .type_reference(type_reference)
                                                {
                                                    TypeReferenceNode::Generic {
                                                        arguments,
                                                        ..
                                                    } => syntax
                                                        .type_references
                                                        .type_reference_handles(*arguments),
                                                    TypeReferenceNode::Reference { .. }
                                                    | TypeReferenceNode::Constrained { .. }
                                                    | TypeReferenceNode::FixedArray { .. }
                                                    | TypeReferenceNode::Slice { .. }
                                                    | TypeReferenceNode::StaticSelection(_)
                                                    | TypeReferenceNode::ConstructorCarrier(_)
                                                    | TypeReferenceNode::Callable { .. }
                                                    | TypeReferenceNode::ConstExpression(_)
                                                    | TypeReferenceNode::Named(_)
                                                    | TypeReferenceNode::SomeOpening(_)
                                                    | TypeReferenceNode::Unit => &[],
                                                }
                                            }
                                            TypeParameterKind::Type
                                            | TypeParameterKind::Implementation
                                            | TypeParameterKind::Const { .. }
                                            | TypeParameterKind::Value { .. }
                                            | TypeParameterKind::Proof { .. }
                                            | TypeParameterKind::Machine { .. }
                                            | TypeParameterKind::Proposition { .. }
                                            | TypeParameterKind::SomeType => &[],
                                        };
                                    for conf_tp in conf_tparams {
                                        let conf_tp_name = conf_tp.name.as_str(syntax);
                                        let matched_arg = conf_trait_args
                                            .iter()
                                            .zip(param_trait_args.iter())
                                            .find_map(|(&c_arg, &p_arg)| {
                                                let concrete_param_arg = match syntax
                                                    .type_references
                                                    .type_reference(p_arg)
                                                {
                                                    TypeReferenceNode::Named(ident) => {
                                                        let p_name = ident.as_str(syntax);
                                                        caller_type_params
                                                            .iter()
                                                            .position(|tp| {
                                                                tp.name.as_str(syntax) == p_name
                                                            })
                                                            .and_then(|idx| {
                                                                active_spec_args.get(idx)
                                                            })
                                                            .copied()
                                                            .or_else(|| {
                                                                let const_val = syntax
                                                                    .root_item_handles()
                                                                    .iter()
                                                                    .find_map(|&h| {
                                                                        let Item::Const(c) =
                                                                            syntax.items.item(h)
                                                                        else {
                                                                            return None;
                                                                        };
                                                                        if c.name.as_str(syntax)
                                                                            != p_name
                                                                        {
                                                                            return None;
                                                                        }
                                                                        let sym = resolved
                                                                            .item_symbol(
                                                                                dense_index,
                                                                                h,
                                                                            )?;
                                                                        prepared.symbol_const_value(
                                                                            sym.raw(),
                                                                        )
                                                                    })?;
                                                                let cid = prepared
                                                                    .push_const_value(const_val);
                                                                Some(
                                                                    prepared_source::side_table::encode_spec_const_value(
                                                                        cid,
                                                                    ),
                                                                )
                                                            })
                                                    }
                                                    TypeReferenceNode::Reference { .. } | TypeReferenceNode::Constrained { .. } | TypeReferenceNode::FixedArray { .. } | TypeReferenceNode::Slice { .. } | TypeReferenceNode::Generic { .. } | TypeReferenceNode::StaticSelection(_) | TypeReferenceNode::ConstructorCarrier(_) | TypeReferenceNode::Callable { .. } | TypeReferenceNode::ConstExpression(_) | TypeReferenceNode::SomeOpening(_) | TypeReferenceNode::Unit => None,
                                                }
                                                .or_else(|| {
                                                    dense_index
                                                        .type_reference_slot(p_arg)
                                                        .and_then(|slot| {
                                                            typed.type_reference_type(slot)
                                                        })
                                                        .map(|raw_ty| {
                                                            substitute_type_id(
                                                                raw_ty,
                                                                typed,
                                                                &active_spec_args,
                                                            )
                                                        })
                                                        .filter(|&ty| ty != NONE_SENTINEL)
                                                })?;
                                                match_conformance_trait_arg_pattern(
                                                    syntax,
                                                    typed,
                                                    c_arg,
                                                    concrete_param_arg,
                                                    conf_tp_name,
                                                )
                                            });
                                        if let Some(arg_val) = matched_arg {
                                            effective_args.push(arg_val);
                                        }
                                    }
                                }
                            }
                            if !effective_args.is_empty() {
                                effective_args.extend_from_slice(&call_type_args);
                                std::mem::swap(&mut call_type_args, &mut effective_args);
                            }
                            direct_or_conformance_template = Some(template);
                        } else if binder.is_none()
                            && let Some((template, _)) = index.find_conformance_method_by_name(
                                syntax,
                                qualifier,
                                method_name,
                            )
                        {
                            direct_or_conformance_template = Some(template);
                        }
                    }
                }

                if let Some(callee_template) = direct_or_conformance_template {
                    let callee_machine = index.machine_syntax(syntax, callee_template);
                    let enclosing_method = if callee_template.is_nested
                        && matches!(callee_template.body_source, MachineBodySource::RootItem(_))
                    {
                        match template_record.body_source {
                            MachineBodySource::TraitDefault { .. }
                            | MachineBodySource::ConformanceMember { .. } => Some(caller_spec),
                            MachineBodySource::RootItem(_) => spec_header.enclosing_method,
                        }
                    } else {
                        None
                    };
                    if let Some(callee_machine) = callee_machine
                        && let Some((refusal_kind, detail)) = validate_call_static_binder_contracts(
                            ResolvedTraits {
                                syntax,
                                dense_index,
                                resolved,
                                declarations: index,
                            },
                            prepared,
                            caller_type_params,
                            &active_spec_args,
                            callee_machine,
                            callee_symbol_id,
                            explicit_static_args,
                        )
                        .map(|kind| (kind, None))
                        .or_else(|| {
                            let detail = validate_applied_conformance_const_arguments(
                                inputs.with_index(index),
                                prepared,
                                callee_machine,
                                explicit_static_args,
                                &call_type_args,
                                &spec_const_env,
                                spec_header.declaration_symbol_id,
                            )?;
                            Some((PrepareRefusalKind::ConformanceMismatch, Some(detail)))
                        })
                    {
                        let (span_start, span_end) = expression_span_bounds(syntax, expression);
                        let refusal = PrepareRefusal {
                            kind: refusal_kind,
                            span_start,
                            span_end,
                            related_symbol_id: callee_symbol_id,
                            specialization: Some(caller_spec),
                        };
                        if let Some(detail) = detail {
                            prepared.record_detailed_refusal(refusal, detail);
                        } else {
                            prepared.record_refusal(refusal);
                        }
                        continue;
                    }
                    let visitors = if callee_machine.is_some() {
                        seed_reflection_visitor_specializations(
                            inputs.with_index(index),
                            callee_symbol_id,
                            global_slot,
                            call_type_args.first().copied(),
                            explicit_static_args,
                            prepared,
                            worklist,
                        )
                    } else {
                        Vec::new()
                    };
                    if matches!(
                        callee_template.body_source,
                        MachineBodySource::ConformanceMember { .. }
                    ) {
                        prepared.metrics.conformance_checks_count =
                            prepared.metrics.conformance_checks_count.saturating_add(1);
                    }
                    let is_layout_private_field_slot_intrinsic =
                        callee_template.generic_param_count == 0
                            && explicit_static_args.len() == 1
                            && callee_machine.is_some_and(|machine| {
                                machine.name.as_str(syntax) == "layout_plan_place_private_field"
                            });
                    if callee_template.is_bodyless {
                        prepared.record_closed_call(
                            caller_spec,
                            local_index,
                            PreparedCallTarget::Boundary {
                                application_id: callee_symbol_id,
                            },
                        );
                    } else if is_layout_private_field_slot_intrinsic {
                        let before_count = prepared.specialization_count();
                        if let Some(callee_spec_id) = prepared.register_specialization(
                            callee_template.symbol_id,
                            callee_template.declaration_index,
                            callee_template.is_nested,
                            &[],
                            0,
                            0,
                        ) {
                            if prepared.specialization_count() > before_count {
                                worklist.push(callee_spec_id);
                            }
                            prepared.record_closed_call(
                                caller_spec,
                                local_index,
                                PreparedCallTarget::Machine {
                                    spec_id: callee_spec_id,
                                },
                            );
                        }
                    } else if callee_template.generic_param_count != call_type_args.len() {
                        let arg_handles = syntax.expressions.expression_handles(call.arguments);
                        let can_infer_all =
                            explicit_static_args.is_empty() && call_type_args.is_empty();
                        let can_infer_trailing = call_type_args.len()
                            < callee_template.generic_param_count
                            && call_type_args.len() == explicit_static_args.len()
                            && !arg_handles.is_empty();
                        let requires_inferred_trailing: Option<Vec<u32>> = if !can_infer_all
                            && !can_infer_trailing
                            && call_type_args.len() < callee_template.generic_param_count
                            && call_type_args.len() == explicit_static_args.len()
                            && let Some(callee) = callee_machine
                        {
                            let mut probe = call_type_args.clone();
                            let callee_params =
                                syntax.items.type_parameters(callee.type_parameters);
                            let mut all_ok = true;
                            for param_index in
                                call_type_args.len()..callee_template.generic_param_count
                            {
                                let Some(param_name) = callee_params
                                    .get(param_index)
                                    .map(|p| p.name.as_str(syntax))
                                else {
                                    all_ok = false;
                                    break;
                                };
                                if let Some(inferred) =
                                    infer_generic_argument_from_requires_equations(
                                        syntax, typed, prepared, callee, param_name, &probe,
                                    )
                                {
                                    let inferred = named_const_index(typed, prepared, inferred)
                                        .map(encode_spec_const_value)
                                        .unwrap_or(inferred);
                                    probe.push(inferred);
                                } else {
                                    all_ok = false;
                                    break;
                                }
                            }
                            all_ok.then_some(probe)
                        } else {
                            None
                        };
                        if let Some(inferred_args) = requires_inferred_trailing {
                            call_type_args = inferred_args;
                            effective_args.clear();
                            if callee_template.enclosing_generic_param_count > 0
                                && active_spec_args.len()
                                    >= callee_template.enclosing_generic_param_count
                            {
                                effective_args.extend_from_slice(
                                    &active_spec_args
                                        [..callee_template.enclosing_generic_param_count],
                                );
                            }
                            effective_args.extend_from_slice(&call_type_args);
                            let before_count = prepared.specialization_count();
                            if let Some(callee_spec_id) = prepared.register_method_specialization(
                                enclosing_method,
                                callee_template.symbol_id,
                                callee_template.declaration_index,
                                callee_template.is_nested,
                                &effective_args,
                                &[],
                                0,
                                0,
                            ) {
                                if prepared.specialization_count() > before_count {
                                    worklist.push(callee_spec_id);
                                }
                                prepared.record_closed_call(
                                    caller_spec,
                                    local_index,
                                    PreparedCallTarget::Machine {
                                        spec_id: callee_spec_id,
                                    },
                                );
                            }
                        } else if can_infer_all || can_infer_trailing {
                            // Generic call with inferred static arguments (all omitted, or trailing
                            // type parameters inferred from value operands such as
                            // `inspect_record_fields::<Subject, describe>(once(@mutable counts))` or
                            // `visit_runtime_fields::<T, Visitor>(@value, @mutable ctx)`).
                            let start_param = call_type_args.len();
                            let mut inferred_arg_refs: Vec<u64> = vec![
                                0;
                                callee_template.enclosing_generic_param_count
                                    + start_param
                            ];
                            let mut has_inferred_ref = false;
                            for param_index in start_param..callee_template.generic_param_count {
                                let inferred = callee_machine
                                    .and_then(|callee| {
                                        infer_domain_const_index_from_call(
                                            syntax,
                                            dense_index,
                                            resolved,
                                            typed,
                                            index,
                                            prepared,
                                            machine,
                                            callee,
                                            param_index,
                                            arg_handles,
                                        )
                                    })
                                    .or_else(|| {
                                        callee_machine.and_then(|callee| {
                                            infer_generic_argument_from_call(
                                                syntax,
                                                dense_index,
                                                typed,
                                                prepared,
                                                callee,
                                                param_index,
                                                arg_handles,
                                                &active_spec_args,
                                                &call_type_args,
                                            )
                                        })
                                    })
                                    .or_else(|| {
                                        arg_handles
                                            .get(param_index)
                                            .or_else(|| arg_handles.last())
                                            .and_then(|&arg_expr| {
                                                dense_index.expression_slot(arg_expr)
                                            })
                                            .and_then(|slot| typed.expression_type(slot))
                                            .map(|raw_ty| {
                                                substitute_type_id(raw_ty, typed, &active_spec_args)
                                            })
                                            .filter(|&ty| ty != NONE_SENTINEL)
                                    })
                                    .unwrap_or(1);
                                let inferred = named_const_index(typed, prepared, inferred)
                                    .map(encode_spec_const_value)
                                    .unwrap_or(inferred);
                                call_type_args.push(inferred);
                                let packed_ref = callee_machine
                                    .and_then(|callee| {
                                        let tparam = syntax
                                            .items
                                            .type_parameters(callee.type_parameters)
                                            .get(param_index)?;
                                        if !matches!(tparam.kind, TypeParameterKind::Type) {
                                            return None;
                                        }
                                        let tp_name = tparam.name.as_str(syntax);
                                        let first_state =
                                            *syntax.items.state_handles(callee.states).first()?;
                                        let formals = syntax.items.state_parameters(
                                            syntax.items.state(first_state).parameters,
                                        );
                                        for (&formal_h, &arg_expr) in
                                            formals.iter().zip(arg_handles.iter())
                                        {
                                            let formal = syntax.items.state_parameter(formal_h);
                                            if formal.type_reference.is_valid()
                                                && matches!(
                                                    syntax
                                                        .type_references
                                                        .type_reference(formal.type_reference),
                                                    TypeReferenceNode::Named(id)
                                                        if id.as_str(syntax) == tp_name
                                                )
                                                && let Some(arg_ref) = expression_declared_type_ref(
                                                    syntax,
                                                    dense_index,
                                                    resolved,
                                                    typed,
                                                    index,
                                                    machine,
                                                    arg_expr,
                                                )
                                                && prep_type_reference_has_constrained_descendant_indexed(
                                                    syntax,
                                                    Some(index),
                                                    arg_ref,
                                                )
                                            {
                                                return Some(pack_type_reference_handle(arg_ref));
                                            }
                                        }
                                        None
                                    })
                                    .unwrap_or(0);
                                if packed_ref != 0 {
                                    has_inferred_ref = true;
                                }
                                inferred_arg_refs.push(packed_ref);
                            }
                            effective_args.clear();
                            if callee_template.enclosing_generic_param_count > 0
                                && active_spec_args.len()
                                    >= callee_template.enclosing_generic_param_count
                            {
                                effective_args.extend_from_slice(
                                    &active_spec_args
                                        [..callee_template.enclosing_generic_param_count],
                                );
                            }
                            effective_args.extend_from_slice(&call_type_args);
                            let arg_refs_slice = if has_inferred_ref
                                && inferred_arg_refs.len() == effective_args.len()
                            {
                                inferred_arg_refs.as_slice()
                            } else {
                                &[]
                            };
                            let before_count = prepared.specialization_count();
                            if let Some(callee_spec_id) = prepared
                                .register_specialization_with_arg_refs(
                                    callee_template.symbol_id,
                                    callee_template.declaration_index,
                                    callee_template.is_nested,
                                    &effective_args,
                                    arg_refs_slice,
                                    0,
                                    0,
                                )
                            {
                                if prepared.specialization_count() > before_count {
                                    worklist.push(callee_spec_id);
                                }
                                prepared.record_closed_call(
                                    caller_spec,
                                    local_index,
                                    PreparedCallTarget::Machine {
                                        spec_id: callee_spec_id,
                                    },
                                );
                            }
                        } else if !call_type_args.is_empty()
                            && let Some(callee_m) = callee_machine
                            && {
                                let callee_tparams =
                                    syntax.items.type_parameters(callee_m.type_parameters);
                                call_type_args.len() < callee_tparams.len()
                                    && callee_tparams[call_type_args.len()..].iter().all(|param| {
                                        matches!(param.kind, TypeParameterKind::Const { .. })
                                    })
                                    && !callee_m.contracts.is_empty()
                            }
                        {
                            // A call like `size::<bool>()` omitted a trailing const index whose
                            // `requires` type-equation (`T == First::<N> || T == Second::<N>`)
                            // did not match `T`. Supply a sentinel `0u64` so Stage 05/06 lowers
                            // the `requires` predicate and emits the exact contract refusal.
                            let callee_tparams_len =
                                syntax.items.type_parameters(callee_m.type_parameters).len();
                            let zero_id = prepared.push_const_value(PreparedConstValue::Uint(0));
                            let zero_arg = encode_spec_const_value(zero_id);
                            while call_type_args.len() < callee_tparams_len {
                                call_type_args.push(zero_arg);
                            }
                            effective_args.clear();
                            if callee_template.enclosing_generic_param_count > 0
                                && active_spec_args.len()
                                    >= callee_template.enclosing_generic_param_count
                            {
                                effective_args.extend_from_slice(
                                    &active_spec_args
                                        [..callee_template.enclosing_generic_param_count],
                                );
                            }
                            effective_args.extend_from_slice(&call_type_args);
                            let before_count = prepared.specialization_count();
                            if let Some(callee_spec_id) = prepared
                                .register_specialization_with_arg_refs(
                                    callee_template.symbol_id,
                                    callee_template.declaration_index,
                                    callee_template.is_nested,
                                    &effective_args,
                                    &[],
                                    0,
                                    0,
                                )
                            {
                                if prepared.specialization_count() > before_count {
                                    worklist.push(callee_spec_id);
                                }
                                prepared.record_closed_call(
                                    caller_spec,
                                    local_index,
                                    PreparedCallTarget::Machine {
                                        spec_id: callee_spec_id,
                                    },
                                );
                            }
                        } else {
                            let (span_start, span_end) = expression_span_bounds(syntax, expression);
                            prepared.record_refusal(PrepareRefusal {
                                kind: PrepareRefusalKind::StaticArityMismatch,
                                span_start,
                                span_end,
                                related_symbol_id: callee_symbol_id,
                                specialization: Some(caller_spec),
                            });
                        }
                    } else {
                        let callee_spec_args: &[u32] = if callee_template
                            .enclosing_generic_param_count
                            > 0
                            && active_spec_args.len()
                                >= callee_template.enclosing_generic_param_count
                        {
                            effective_args.clear();
                            effective_args.extend_from_slice(
                                &active_spec_args[..callee_template.enclosing_generic_param_count],
                            );
                            effective_args.extend_from_slice(&call_type_args);
                            &effective_args
                        } else {
                            &call_type_args
                        };
                        call_arg_refs.clear();
                        if !explicit_static_args.is_empty() {
                            let caller_arg_refs =
                                prepared.specialization_type_arg_refs(caller_spec);
                            call_arg_refs.resize(callee_template.enclosing_generic_param_count, 0);
                            let mut has_any_ref = false;
                            for arg in explicit_static_args {
                                let packed = if arg.type_reference.is_valid()
                                    && prep_type_reference_has_constrained_descendant_indexed(
                                        syntax,
                                        Some(index),
                                        arg.type_reference,
                                    ) {
                                    pack_type_reference_handle(arg.type_reference)
                                } else if let [single] = arg.path.as_ref()
                                    && arg.application.is_none()
                                    && let Some(pos) =
                                        effective_caller_type_params.iter().position(|tp| {
                                            tp.name.as_str(syntax) == single.as_str(syntax)
                                        })
                                    && let Some(&forwarded) = caller_arg_refs.get(pos)
                                    && forwarded != 0
                                {
                                    forwarded
                                } else if !arg.type_reference.is_valid()
                                    && let [single] = arg.path.as_ref()
                                    && arg.application.is_none()
                                    && let Some(alias_target) =
                                        index.local_alias_targets(syntax, single).find(|&target| {
                                            target.is_valid()
                                                && prep_type_reference_has_constrained_descendant_indexed(
                                                    syntax,
                                                    Some(index),
                                                    target,
                                                )
                                        })
                                {
                                    pack_type_reference_handle(alias_target)
                                } else {
                                    0
                                };
                                if packed != 0 {
                                    has_any_ref = true;
                                }
                                call_arg_refs.push(packed);
                            }
                            if !has_any_ref {
                                call_arg_refs.clear();
                            }
                        }
                        let arg_refs_slice = if call_arg_refs.len() == callee_spec_args.len() {
                            call_arg_refs.as_slice()
                        } else {
                            &[]
                        };
                        let before_count = prepared.specialization_count();
                        if let Some(callee_spec_id) = prepared.register_method_specialization(
                            enclosing_method,
                            callee_template.symbol_id,
                            callee_template.declaration_index,
                            callee_template.is_nested,
                            callee_spec_args,
                            arg_refs_slice,
                            0,
                            0,
                        ) {
                            if prepared.specialization_count() > before_count {
                                worklist.push(callee_spec_id);
                            }
                            prepared.record_closed_call(
                                caller_spec,
                                local_index,
                                PreparedCallTarget::Machine {
                                    spec_id: callee_spec_id,
                                },
                            );
                        }
                    }
                    if !visitors.is_empty()
                        && let Some(PreparedCallTarget::Machine { spec_id }) =
                            prepared.closed_call_target(caller_spec, local_index)
                    {
                        prepared
                            .record_visitors
                            .extend(visitors.into_iter().map(|visitor| (spec_id, visitor)));
                    }
                } else if let Some(binding) = prepared
                    .provider_binding(callee_symbol_id, Some(caller_spec))
                    .or_else(|| prepared.provider_binding(callee_symbol_id, None))
                {
                    // If the bound provider resolves to a concrete machine template, ensure
                    // its specialization is closed on the worklist as well.
                    if binding.provider_symbol_id != callee_symbol_id
                        && let Some(provider_template) =
                            index.machine_by_symbol(binding.provider_symbol_id)
                        && !provider_template.is_bodyless
                    {
                        let provider_conf_param_count = match provider_template.body_source {
                            MachineBodySource::ConformanceMember {
                                conformance_item, ..
                            } => match syntax.items.item(conformance_item) {
                                Item::Conformance(conformance) => syntax
                                    .items
                                    .type_parameters(conformance.type_parameters)
                                    .len(),
                                Item::Capability(_)
                                | Item::Const(_)
                                | Item::Data(_)
                                | Item::Domain(_)
                                | Item::Measure(_)
                                | Item::Package(_)
                                | Item::Use(_)
                                | Item::Machine(_)
                                | Item::Trait(_)
                                | Item::TypeAlias(_) => 0,
                            },
                            MachineBodySource::RootItem(_)
                            | MachineBodySource::TraitDefault { .. } => 0,
                        };
                        let provider_spec_args: Option<&[u32]> =
                            if provider_template.generic_param_count == call_type_args.len() {
                                Some(&call_type_args)
                            } else if provider_template.generic_param_count == 0 {
                                Some(&[])
                            } else if provider_conf_param_count > 0
                                && provider_template.generic_param_count
                                    == provider_conf_param_count + call_type_args.len()
                                && active_spec_args.len() >= provider_conf_param_count
                            {
                                effective_args.clear();
                                effective_args.extend_from_slice(
                                    &active_spec_args[..provider_conf_param_count],
                                );
                                effective_args.extend_from_slice(&call_type_args);
                                Some(&effective_args)
                            } else {
                                None
                            };
                        if let Some(provider_spec_args) = provider_spec_args {
                            let before_count = prepared.specialization_count();
                            if let Some(provider_spec_id) = prepared.register_specialization(
                                provider_template.symbol_id,
                                provider_template.declaration_index,
                                provider_template.is_nested,
                                provider_spec_args,
                                0,
                                0,
                            ) && prepared.specialization_count() > before_count
                            {
                                worklist.push(provider_spec_id);
                            }
                        }
                    }
                    prepared.record_closed_call(
                        caller_spec,
                        local_index,
                        PreparedCallTarget::Provider {
                            binding_index: binding.binding_slot,
                        },
                    );
                } else {
                    prepared.record_closed_call(
                        caller_spec,
                        local_index,
                        PreparedCallTarget::Boundary {
                            application_id: callee_symbol_id,
                        },
                    );
                }
            } else if let ExpressionNode::Name {
                members,
                application: Some(app),
            } = expr_node
                && !app.arguments.is_empty()
            {
                let template = if app.member.is_valid() {
                    syntax
                        .expressions
                        .static_member(app.member)
                        .and_then(|member| member.selected_members(syntax).last())
                        .and_then(|member_ident| {
                            let method_name = member_ident.as_str(syntax);
                            let qualifier = syntax
                                .expressions
                                .identifier_path_members(*members)
                                .last()?
                                .as_str(syntax);
                            index
                                .find_conformance_method_by_name(syntax, qualifier, method_name)
                                .map(|(template, _)| template)
                        })
                } else if specialized_symbol != NONE_SENTINEL {
                    index.machine_by_symbol(specialized_symbol)
                } else {
                    None
                };
                if let Some(template) = template
                    && !template.is_bodyless
                    && template.generic_param_count > 0
                {
                    let specialization_scope = ActiveSpecializationScope {
                        caller_type_params: &effective_caller_type_params,
                        active_spec_args: &active_spec_args,
                        spec_const_env: &spec_const_env,
                        owner_symbol_id: spec_header.declaration_symbol_id,
                    };
                    call_type_args.clear();
                    collect_static_call_args(
                        inputs.with_index(index),
                        prepared,
                        StaticCallArguments {
                            arguments: &app.arguments,
                            call_slot: Some(global_slot),
                        },
                        specialization_scope,
                        &mut call_type_args,
                    );
                    if call_type_args.len() == template.generic_param_count {
                        let before_count = prepared.specialization_count();
                        if let Some(target_spec_id) = prepared.register_specialization(
                            template.symbol_id,
                            template.declaration_index,
                            template.is_nested,
                            &call_type_args,
                            0,
                            0,
                        ) {
                            if prepared.specialization_count() > before_count {
                                worklist.push(target_spec_id);
                            }
                            prepared.record_closed_call(
                                caller_spec,
                                local_index,
                                PreparedCallTarget::Machine {
                                    spec_id: target_spec_id,
                                },
                            );
                        }
                    }
                }
            }
        }
    }
}

fn match_conformance_trait_arg_pattern(
    syntax: &SyntaxTrees,
    typed: &TypedSideTable,
    pattern: TypeReferenceHandle,
    concrete_raw: u32,
    target_param_name: &str,
) -> Option<u32> {
    match syntax.type_references.type_reference(pattern) {
        TypeReferenceNode::Named(ident) if ident.as_str(syntax) == target_param_name => {
            Some(concrete_raw)
        }
        TypeReferenceNode::Generic { arguments, .. } => {
            let concrete_ty = TypeId::new(concrete_raw)?;
            let concrete_row = typed.type_pool.row(concrete_ty)?;
            if concrete_row.kind != TypeKind::GenericInstance {
                return None;
            }
            let pattern_args = syntax.type_references.type_reference_handles(*arguments);
            let concrete_args = typed
                .type_pool
                .arguments_slice(concrete_row.data_second, concrete_row.data_third);
            for (&p_arg, &c_arg) in pattern_args.iter().zip(concrete_args.iter()) {
                if let Some(matched) = match_conformance_trait_arg_pattern(
                    syntax,
                    typed,
                    p_arg,
                    c_arg,
                    target_param_name,
                ) {
                    return Some(matched);
                }
            }
            None
        }
        TypeReferenceNode::Reference { referee, .. } => {
            let concrete_ty = TypeId::new(concrete_raw)?;
            let concrete_row = typed.type_pool.row(concrete_ty)?;
            if concrete_row.kind != TypeKind::Reference {
                return None;
            }
            match_conformance_trait_arg_pattern(
                syntax,
                typed,
                *referee,
                concrete_row.data_first,
                target_param_name,
            )
        }
        TypeReferenceNode::Slice { element_type }
        | TypeReferenceNode::FixedArray { element_type, .. } => {
            let concrete_ty = TypeId::new(concrete_raw)?;
            let concrete_row = typed.type_pool.row(concrete_ty)?;
            if !matches!(concrete_row.kind, TypeKind::Slice | TypeKind::Array) {
                return None;
            }
            match_conformance_trait_arg_pattern(
                syntax,
                typed,
                *element_type,
                concrete_row.data_first,
                target_param_name,
            )
        }
        TypeReferenceNode::Constrained { .. }
        | TypeReferenceNode::StaticSelection(_)
        | TypeReferenceNode::ConstructorCarrier(_)
        | TypeReferenceNode::Callable { .. }
        | TypeReferenceNode::ConstExpression(_)
        | TypeReferenceNode::Named(_)
        | TypeReferenceNode::SomeOpening(_)
        | TypeReferenceNode::Unit => None,
    }
}

fn pack_type_reference_handle(handle: TypeReferenceHandle) -> u64 {
    if !handle.is_valid() {
        return 0;
    }
    u64::from(handle.arena_index()) | (u64::from(handle.generation()) << 32)
}

fn prep_static_argument_has_constrained_descendant(
    syntax: &SyntaxTrees,
    index: Option<&DeclarationIndex>,
    argument: &syntax_trees::expression::StaticMachineArgument,
) -> bool {
    if argument.type_reference.is_valid()
        && prep_type_reference_has_constrained_descendant_indexed(
            syntax,
            index,
            argument.type_reference,
        )
    {
        return true;
    }
    let Some(application) = argument.application.as_deref() else {
        return false;
    };
    if application
        .arguments
        .iter()
        .any(|sub_arg| prep_static_argument_has_constrained_descendant(syntax, index, sub_arg))
    {
        return true;
    }
    application.member.is_valid()
        && syntax
            .expressions
            .static_member(application.member)
            .is_some_and(|member| {
                prep_static_argument_has_constrained_descendant(syntax, index, member)
            })
}

#[cfg(test)]
fn prep_type_reference_has_constrained_descendant(
    syntax: &SyntaxTrees,
    handle: TypeReferenceHandle,
) -> bool {
    prep_type_reference_has_constrained_descendant_depth(syntax, None, handle, 0)
}

fn prep_type_reference_has_constrained_descendant_indexed(
    syntax: &SyntaxTrees,
    index: Option<&DeclarationIndex>,
    handle: TypeReferenceHandle,
) -> bool {
    prep_type_reference_has_constrained_descendant_depth(syntax, index, handle, 0)
}

fn prep_type_reference_has_constrained_descendant_depth(
    syntax: &SyntaxTrees,
    index: Option<&DeclarationIndex>,
    handle: TypeReferenceHandle,
    depth: usize,
) -> bool {
    if !handle.is_valid() || depth >= 16 {
        return false;
    }
    match syntax.type_references.type_reference(handle) {
        TypeReferenceNode::Constrained { .. } => true,
        TypeReferenceNode::Named(ident) => {
            if let Some(index) = index {
                return index.local_alias_targets(syntax, ident).any(|target| {
                    target.is_valid()
                        && target != handle
                        && prep_type_reference_has_constrained_descendant_depth(
                            syntax,
                            Some(index),
                            target,
                            depth + 1,
                        )
                });
            }
            let source_id = ident.source_span().source_id;
            let name = ident.as_str(syntax);
            syntax.root_items().any(|item| {
                let syntax_trees::item::Item::TypeAlias(alias) = item else {
                    return false;
                };
                if !alias.type_parameters.is_empty()
                    || alias.name.source_span().source_id != source_id
                    || alias.name.as_str(syntax) != name
                {
                    return false;
                }
                let target = if alias.expansion.is_valid() {
                    alias.expansion
                } else {
                    alias.authored_expansion
                };
                target.is_valid()
                    && target != handle
                    && prep_type_reference_has_constrained_descendant_depth(
                        syntax,
                        None,
                        target,
                        depth + 1,
                    )
            })
        }
        TypeReferenceNode::Generic { arguments, .. } => syntax
            .type_references
            .type_reference_handles(*arguments)
            .iter()
            .any(|&arg| {
                prep_type_reference_has_constrained_descendant_depth(syntax, index, arg, depth + 1)
            }),
        TypeReferenceNode::Reference { referee, .. } => {
            prep_type_reference_has_constrained_descendant_depth(syntax, index, *referee, depth + 1)
        }
        TypeReferenceNode::Slice { element_type }
        | TypeReferenceNode::FixedArray { element_type, .. } => {
            prep_type_reference_has_constrained_descendant_depth(
                syntax,
                index,
                *element_type,
                depth + 1,
            )
        }
        TypeReferenceNode::StaticSelection(argument)
        | TypeReferenceNode::ConstructorCarrier(argument) => {
            prep_static_argument_has_constrained_descendant(syntax, index, argument)
        }
        TypeReferenceNode::Callable { signature } => {
            let signature = syntax.items.state_signature(*signature);
            syntax
                .items
                .state_parameters(signature.parameters)
                .iter()
                .any(|&param_handle| {
                    prep_type_reference_has_constrained_descendant_depth(
                        syntax,
                        index,
                        syntax.items.state_parameter(param_handle).type_reference,
                        depth + 1,
                    )
                })
                || prep_type_reference_has_constrained_descendant_depth(
                    syntax,
                    index,
                    signature.return_type,
                    depth + 1,
                )
        }
        TypeReferenceNode::ConstExpression(_)
        | TypeReferenceNode::SomeOpening(_)
        | TypeReferenceNode::Unit => false,
    }
}

#[cfg(test)]
mod constrained_descendant_tests {
    use super::prep_type_reference_has_constrained_descendant;
    use arena::{Handle, HandleSpan};
    use syntax_trees::{
        SyntaxTrees,
        expression::{StaticMachineArgument, StaticSymbolApplication},
        identifier::Identifier,
        item::{StateParameterNode, StateSignature},
        types::TypeReferenceNode,
    };

    #[test]
    fn detects_constrained_descendants_inside_static_selections_and_callables() {
        let mut syntax = SyntaxTrees::default();
        let plain_u64 = syntax
            .type_references
            .insert_named(Identifier::generated("u64"));
        let constrained_u64 = syntax
            .type_references
            .insert_constrained(plain_u64, HandleSpan::default());

        let qualified_constrained = syntax.type_references.insert_unit();
        syntax.type_references.replace_type_reference(
            qualified_constrained,
            TypeReferenceNode::StaticSelection(Box::new(StaticMachineArgument {
                application: Some(Box::new(StaticSymbolApplication {
                    member: Handle::invalid(),
                    lifetime_arguments: Box::new([]),
                    arguments: Box::new([StaticMachineArgument {
                        type_reference: constrained_u64,
                        ..StaticMachineArgument::default()
                    }]),
                })),
                ..StaticMachineArgument::default()
            })),
        );
        let qualified_plain = syntax.type_references.insert_unit();
        syntax.type_references.replace_type_reference(
            qualified_plain,
            TypeReferenceNode::StaticSelection(Box::new(StaticMachineArgument {
                application: Some(Box::new(StaticSymbolApplication {
                    member: Handle::invalid(),
                    lifetime_arguments: Box::new([]),
                    arguments: Box::new([StaticMachineArgument {
                        type_reference: plain_u64,
                        ..StaticMachineArgument::default()
                    }]),
                })),
                ..StaticMachineArgument::default()
            })),
        );
        assert!(prep_type_reference_has_constrained_descendant(
            &syntax,
            qualified_constrained
        ));
        assert!(!prep_type_reference_has_constrained_descendant(
            &syntax,
            qualified_plain
        ));

        let param_handle = syntax
            .items
            .insert_state_parameter_node(StateParameterNode {
                name: Identifier::generated("value"),
                type_reference: constrained_u64,
                is_const: false,
                is_mutable: false,
                relevance: Default::default(),
            });
        let param_list = syntax.items.append_state_parameter_handle(param_handle);
        let callable_signature = syntax.items.insert_state_signature(&StateSignature {
            parameters: HandleSpan::from_parts(param_list, 1),
            return_type: plain_u64,
            ..StateSignature::default()
        });
        let callable_constrained = syntax.type_references.insert_unit();
        syntax.type_references.replace_type_reference(
            callable_constrained,
            TypeReferenceNode::Callable {
                signature: callable_signature,
            },
        );
        assert!(prep_type_reference_has_constrained_descendant(
            &syntax,
            callable_constrained
        ));
    }
}
