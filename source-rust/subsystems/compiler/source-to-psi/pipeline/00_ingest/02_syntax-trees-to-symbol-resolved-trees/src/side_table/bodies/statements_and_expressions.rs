// Statement, pattern, expression, call, and struct-literal resolution
// for Stage 02 `side_table::bodies`.

use super::*;

fn is_discard_assignment_target(
    syntax: &syntax_trees::SyntaxTrees,
    target: ExpressionHandle,
) -> bool {
    if !target.is_valid() {
        return false;
    }
    let ExpressionNode::Name {
        members,
        application: None,
    } = syntax.expressions.expression(target)
    else {
        return false;
    };
    let path_members = syntax.expressions.identifier_path_members(*members);
    path_members.len() == 1 && path_members[0].as_str(syntax) == "_"
}

pub(super) fn resolve_statement(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    scope: SymbolId,
    source_id: SourceId,
    handle: StatementHandle,
) {
    if !handle.is_valid() {
        return;
    }
    if !sink.enter_depth(SourceSpan::new(source_id, source_text::Span::new(0, 0))) {
        return;
    }
    resolve_statement_inner(ast, sink, symbols, scope, source_id, handle);
    sink.leave_depth();
}

fn resolve_statement_inner(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    scope: SymbolId,
    source_id: SourceId,
    handle: StatementHandle,
) {
    match ast.statements.statement(handle) {
        StatementNode::LocalData(local_handle) => {
            let local = ast.statements.local_data(*local_handle);
            // Resolve type and initializer BEFORE introducing the local into scope.
            if local.type_reference.is_valid() {
                if local.role == language_core::LocalBindingRole::RecordPattern {
                    resolve_reference(
                        ast,
                        sink,
                        symbols,
                        scope,
                        source_id,
                        local.type_reference,
                        TypePosition::Pattern,
                    );
                } else {
                    resolve_type_reference(
                        ast,
                        sink,
                        symbols,
                        scope,
                        source_id,
                        local.type_reference,
                    );
                }
            }
            if local.initial_value.is_valid() {
                resolve_expression(
                    ast,
                    sink,
                    symbols,
                    scope,
                    source_id,
                    local.initial_value,
                    false,
                );
            }
            let local_name_text = local.name.as_str(ast);
            let local_name_id = symbols.intern_identifier(ast, &local.name);
            if !local_name_text.is_empty()
                && local_name_text != "_"
                && !local_name_text.starts_with("__")
                && !local.name.source_span().span.is_empty()
                && let Some(existing) = symbols.find_visible_runtime_binding(scope, local_name_id)
            {
                let shadows_static_value = symbols
                    .record(existing)
                    .is_some_and(|record| record.kind == SideTableSymbolKind::GenericConstParam);
                sink.side_table.record_refusal(ResolveRefusal {
                    kind: if shadows_static_value {
                        ResolveRefusalKind::BindingNameConflict
                    } else {
                        ResolveRefusalKind::DuplicateDeclaration
                    },
                    span: local.name.source_span(),
                    existing_symbol: Some(existing),
                    related_symbol: Some(scope),
                    type_lookup: Some(if shadows_static_value {
                        TypeLookup::StaticValueShadow(handle)
                    } else {
                        TypeLookup::DuplicateLocal(handle)
                    }),
                });
            }
            let local_symbol = symbols.insert_symbol(
                SideTableSymbolKind::Local,
                Some(scope),
                local_name_id,
                source_id,
                false,
                None,
            );
            sink.bind_local_symbol(handle, local_symbol);
        }
        StatementNode::Assignment(assign) => {
            if !is_discard_assignment_target(ast, assign.target) {
                resolve_expression(ast, sink, symbols, scope, source_id, assign.target, false);
            }
            resolve_expression(ast, sink, symbols, scope, source_id, assign.value, false);
        }
        StatementNode::Call(call) => {
            resolve_expression(ast, sink, symbols, scope, source_id, call.expression, false);
        }
        StatementNode::Expression(expr) => {
            resolve_expression(ast, sink, symbols, scope, source_id, *expr, false);
        }
        StatementNode::Transition(transition_handle) => {
            let transition = ast.statements.transition(*transition_handle);
            let patterns = ast.statements.transition_patterns(transition.patterns);
            let arm_scope = if patterns.is_empty() {
                scope
            } else {
                symbols.insert_symbol(
                    SideTableSymbolKind::BlockScope,
                    Some(scope),
                    0,
                    source_id,
                    false,
                    None,
                )
            };
            for pattern in patterns {
                if pattern.subject.is_valid() {
                    resolve_expression(
                        ast,
                        sink,
                        symbols,
                        scope,
                        source_id,
                        pattern.subject,
                        false,
                    );
                }
                resolve_destructure_pattern(
                    ast,
                    sink,
                    symbols,
                    arm_scope,
                    source_id,
                    &pattern.pattern,
                );
            }
            if let TransitionGuardNode::When(guard) = transition.guard {
                resolve_expression(ast, sink, symbols, arm_scope, source_id, guard, false);
            }
            for target_handle in transition.targets() {
                if let Some(target_expr) =
                    ast.statements.transition_target(target_handle).expression()
                {
                    resolve_expression(
                        ast,
                        sink,
                        symbols,
                        arm_scope,
                        source_id,
                        target_expr,
                        false,
                    );
                }
            }
            for selector in ast
                .statements
                .outcome_proof_selectors(transition.proof_selectors)
            {
                let binding_name = symbols.intern_identifier(ast, &selector.binding);
                symbols.insert_symbol(
                    SideTableSymbolKind::Local,
                    Some(arm_scope),
                    binding_name,
                    source_id,
                    false,
                    None,
                );
            }
        }
        StatementNode::Dispatch(dispatch_handle) => {
            let dispatch = ast.statements.dispatch(*dispatch_handle);
            let subjects = ast.statements.expression_handles(dispatch.subjects);
            for &subject in subjects {
                resolve_expression(ast, sink, symbols, scope, source_id, subject, false);
            }
            for arm in dispatch.arms.iter() {
                let arm_scope = symbols.insert_symbol(
                    SideTableSymbolKind::BlockScope,
                    Some(scope),
                    0,
                    source_id,
                    false,
                    None,
                );
                for slot in arm.patterns.iter() {
                    match &slot.pattern {
                        MatchPattern::Wildcard => {}
                        MatchPattern::Value(value_expr) => {
                            if subjects.is_empty() {
                                resolve_expression(
                                    ast,
                                    sink,
                                    symbols,
                                    arm_scope,
                                    source_id,
                                    *value_expr,
                                    false,
                                );
                            } else {
                                resolve_match_value_pattern(
                                    ast,
                                    sink,
                                    symbols,
                                    arm_scope,
                                    source_id,
                                    *value_expr,
                                );
                            }
                        }
                        MatchPattern::Destructure(pattern) => {
                            resolve_destructure_pattern(
                                ast, sink, symbols, arm_scope, source_id, pattern,
                            );
                        }
                    }
                }
                if let TransitionGuardNode::When(guard) = arm.guard {
                    resolve_expression(ast, sink, symbols, arm_scope, source_id, guard, false);
                }
                if let Some(target_expr) = ast.statements.transition_target(arm.target).expression()
                {
                    resolve_expression(
                        ast,
                        sink,
                        symbols,
                        arm_scope,
                        source_id,
                        target_expr,
                        false,
                    );
                }
            }
        }
        StatementNode::RootBinding(binding_handle) => {
            let binding = ast.statements.root_binding(*binding_handle);
            resolve_expression(
                ast,
                sink,
                symbols,
                scope,
                source_id,
                binding.receiver,
                false,
            );
            if binding.implementation_operand.is_valid() {
                resolve_expression(
                    ast,
                    sink,
                    symbols,
                    scope,
                    source_id,
                    binding.implementation_operand,
                    false,
                );
            }
        }
        StatementNode::ProofOutputBindingStatement(binding_stmt) => {
            resolve_expression(
                ast,
                sink,
                symbols,
                scope,
                source_id,
                binding_stmt.call,
                false,
            );
            for selector in ast.statements.proof_output_selectors(binding_stmt.bindings) {
                let binding_name = symbols.intern_identifier(ast, &selector.binding);
                symbols.insert_symbol(
                    SideTableSymbolKind::Local,
                    Some(scope),
                    binding_name,
                    source_id,
                    false,
                    None,
                );
            }
        }
        StatementNode::AssemblyFact(fact) => {
            resolve_expression(ast, sink, symbols, scope, source_id, fact.expression, false);
        }
        StatementNode::Assembly(asm_handle) => {
            let graph = ast.statements.assembly(*asm_handle);
            for block in ast.statements.assembly_blocks(graph.blocks) {
                for &instruction in ast.statements.assembly_instructions(block.instructions) {
                    resolve_statement(ast, sink, symbols, scope, source_id, instruction);
                }
            }
        }
        StatementNode::AuthoredAssembly(_) => {}
    }
}

fn resolve_destructure_pattern(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    arm_scope: SymbolId,
    source_id: SourceId,
    pattern: &TableDestructurePattern,
) {
    if pattern.application_type.is_valid() {
        resolve_reference(
            ast,
            sink,
            symbols,
            arm_scope,
            source_id,
            pattern.application_type,
            TypePosition::Pattern,
        );
    }
    if pattern.head.is_valid() {
        resolve_expression(
            ast,
            sink,
            symbols,
            arm_scope,
            source_id,
            pattern.head,
            false,
        );
    }
    if pattern.subject_binding.is_valid()
        && let ExpressionNode::Name { members, .. } =
            ast.expressions.expression(pattern.subject_binding)
        && let Some(ident) = ast.expressions.identifier_path_members(*members).first()
    {
        let binding_text = ident.as_str(ast);
        if binding_text != "_" {
            let binding_name = symbols.intern_identifier(ast, ident);
            if let Some(existing) = symbols.find_visible_runtime_binding(arm_scope, binding_name) {
                SideTableSymbolIndex::record_refusal(
                    sink.side_table,
                    ResolveRefusalKind::BindingNameConflict,
                    ident.source_span(),
                    Some(existing),
                    None,
                );
            } else {
                let sym = symbols.insert_symbol(
                    SideTableSymbolKind::PatternBinding,
                    Some(arm_scope),
                    binding_name,
                    source_id,
                    false,
                    None,
                );
                sink.bind_expression_symbol(pattern.subject_binding, sym);
            }
        }
    }
    for field in ast.expressions.match_fields(pattern.fields) {
        match &field.action {
            MatchFieldAction::Bind(bound_ident) => {
                let bound_text = bound_ident.as_str(ast);
                if bound_text == "_" {
                    continue;
                }
                let name_id = symbols.intern_identifier(ast, bound_ident);
                if let Some(existing) = symbols.find_visible_runtime_binding(arm_scope, name_id) {
                    SideTableSymbolIndex::record_refusal(
                        sink.side_table,
                        ResolveRefusalKind::BindingNameConflict,
                        bound_ident.source_span(),
                        Some(existing),
                        None,
                    );
                } else {
                    symbols.insert_symbol(
                        SideTableSymbolKind::PatternBinding,
                        Some(arm_scope),
                        name_id,
                        source_id,
                        false,
                        None,
                    );
                }
            }
            MatchFieldAction::Equal(equal_expr) => {
                resolve_expression(ast, sink, symbols, arm_scope, source_id, *equal_expr, false);
            }
            MatchFieldAction::Waive => {}
        }
    }
    if pattern.guard.is_valid() {
        resolve_expression(
            ast,
            sink,
            symbols,
            arm_scope,
            source_id,
            pattern.guard,
            false,
        );
    }
}

fn resolve_match_value_pattern(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    arm_scope: SymbolId,
    source_id: SourceId,
    value_expr: ExpressionHandle,
) {
    if value_expr.is_valid()
        && let ExpressionNode::Name {
            members,
            application: None,
        } = ast.expressions.expression(value_expr)
    {
        let member_idents = ast.expressions.identifier_path_members(*members);
        if member_idents.len() == 1 {
            let ident = &member_idents[0];
            let text = ident.as_str(ast);
            if !contains_double_colon(text) && !matches!(text, "_" | "true" | "false") {
                let name_id = symbols.names.intern(text);
                if let Some(existing) = symbols.find_visible_runtime_binding(arm_scope, name_id) {
                    SideTableSymbolIndex::record_refusal(
                        sink.side_table,
                        ResolveRefusalKind::BindingNameConflict,
                        ident.source_span(),
                        Some(existing),
                        None,
                    );
                    return;
                }
                let is_variant_or_domain = symbols
                    .lexical_candidate(arm_scope, text, NS_VALUE | NS_DOMAIN)
                    .and_then(|sym| symbols.record(sym))
                    .is_some_and(|record| {
                        matches!(
                            record.kind,
                            SideTableSymbolKind::Variant | SideTableSymbolKind::Domain
                        )
                    });
                if !is_variant_or_domain {
                    let sym = symbols.insert_symbol(
                        SideTableSymbolKind::PatternBinding,
                        Some(arm_scope),
                        name_id,
                        source_id,
                        false,
                        None,
                    );
                    sink.bind_expression_symbol(value_expr, sym);
                    return;
                }
            }
        }
    }
    resolve_expression(ast, sink, symbols, arm_scope, source_id, value_expr, false);
}

pub(super) fn resolve_expression(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    scope: SymbolId,
    source_id: SourceId,
    handle: ExpressionHandle,
    in_call_callee_position: bool,
) -> Option<SymbolId> {
    if !handle.is_valid() {
        return None;
    }
    // Iteratively resolve `Binary` and `Unary` expression spines on a heap worklist
    // so deep valid arithmetic/boolean chains (e.g. 250-1,000 levels) never grow the
    // Rust call stack while deeper adversarial chains fail closed at `MAX_ITERATIVE_DEPTH`.
    if matches!(
        ast.expressions.expression(handle),
        ExpressionNode::Binary(_) | ExpressionNode::Unary(_)
    ) {
        // A leaf can recurse through a call argument into another chain. Leave
        // the enclosing chain's pending right operands below this frame.
        let base = sink.pending_expressions.len();
        sink.pending_expressions.push((handle, 0));
        while sink.pending_expressions.len() > base {
            let (current, depth) = sink.pending_expressions.pop().expect("nonempty frame");
            if !current.is_valid() {
                continue;
            }
            if depth >= ResolveSink::MAX_ITERATIVE_DEPTH {
                sink.record_depth_limit(ast.expressions.source_span(current));
                continue;
            }
            if let ExpressionNode::Binary(binary) = ast.expressions.expression(current) {
                sink.pending_expressions.push((binary.right, depth + 1));
                sink.pending_expressions.push((binary.left, depth + 1));
            } else if let ExpressionNode::Unary(unary) = ast.expressions.expression(current) {
                sink.pending_expressions.push((unary.operand, depth + 1));
            } else if sink.enter_depth(ast.expressions.source_span(current)) {
                resolve_expression_inner(ast, sink, symbols, scope, source_id, current, false);
                sink.leave_depth();
            }
        }
        return None;
    }
    if !sink.enter_depth(ast.expressions.source_span(handle)) {
        return None;
    }
    let resolved = resolve_expression_inner(
        ast,
        sink,
        symbols,
        scope,
        source_id,
        handle,
        in_call_callee_position,
    );
    sink.leave_depth();
    resolved
}

fn resolve_expression_inner(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    scope: SymbolId,
    source_id: SourceId,
    handle: ExpressionHandle,
    in_call_callee_position: bool,
) -> Option<SymbolId> {
    match ast.expressions.expression(handle) {
        ExpressionNode::Name {
            members,
            application,
        } => {
            if let Some(app) = application {
                for arg in app.arguments.iter() {
                    resolve_static_machine_argument(
                        ast,
                        sink,
                        symbols,
                        scope,
                        source_id,
                        arg,
                        NS_TYPE | NS_VALUE,
                    );
                }
            }
            let member_idents = ast.expressions.identifier_path_members(*members);
            if member_idents.is_empty() {
                return None;
            }
            if member_idents.len() == 1 {
                let ident = &member_idents[0];
                let text = ident.as_str(ast);
                let bytes = text.as_bytes();
                if !bytes.is_empty() {
                    let (hash_low, has_sep) = hash_and_check_sep(bytes);
                    if !has_sep {
                        let lookup_mask =
                            NS_VALUE | NS_TYPE | NS_MATHEMATICAL | NS_DOMAIN | NS_CONFORMANCE;
                        return match symbols.resolve_single_segment_hashed(
                            sink.read_side_table(),
                            scope,
                            source_id,
                            text,
                            hash_low,
                            lookup_mask,
                        ) {
                            QualifiedNameLookup::Resolved { symbol, .. } => {
                                let symbol = resolve_applied_member(
                                    ast,
                                    sink,
                                    symbols,
                                    symbol,
                                    ident.source_span(),
                                    application.as_ref().and_then(|application| {
                                        ast.expressions.static_member(application.member)
                                    }),
                                )?;
                                if !in_call_callee_position && symbols.is_overloaded_machine(symbol)
                                {
                                    SideTableSymbolIndex::record_refusal(
                                        sink.side_table,
                                        ResolveRefusalKind::AmbiguousName,
                                        ident.source_span(),
                                        Some(symbol),
                                        None,
                                    );
                                    return None;
                                }
                                sink.bind_expression_symbol(handle, symbol);
                                Some(symbol)
                            }
                            QualifiedNameLookup::UnknownMember { .. }
                            | QualifiedNameLookup::NotFound => {
                                let captured = symbols.enclosing_runtime_binding(scope, text);
                                let type_lookup = if captured.is_some() {
                                    Some(TypeLookup::CapturedRuntimeBinding(handle))
                                } else {
                                    Some(TypeLookup::ValueLookup(sink.current_item))
                                };
                                sink.side_table.record_refusal(ResolveRefusal {
                                    kind: ResolveRefusalKind::UndeclaredIdentifier,
                                    span: ident.source_span(),
                                    existing_symbol: captured,
                                    related_symbol: None,
                                    type_lookup,
                                });
                                None
                            }
                        };
                    }
                }
            }
            with_identifier_path_segments(ast, member_idents, |segments| {
                let lookup_mask = if segments.len() >= 2 {
                    NS_VALUE | NS_TYPE | NS_MATHEMATICAL | NS_DOMAIN | NS_CONFORMANCE | NS_FIELD
                } else {
                    NS_VALUE | NS_TYPE | NS_MATHEMATICAL | NS_DOMAIN | NS_CONFORMANCE
                };
                match symbols.resolve_qualified_path(
                    sink.read_side_table(),
                    scope,
                    source_id,
                    segments,
                    lookup_mask,
                ) {
                    QualifiedNameLookup::Resolved { symbol, .. } => {
                        let symbol = resolve_applied_member(
                            ast,
                            sink,
                            symbols,
                            symbol,
                            member_idents[0].source_span(),
                            application.as_ref().and_then(|application| {
                                ast.expressions.static_member(application.member)
                            }),
                        )?;
                        if !in_call_callee_position && symbols.is_overloaded_machine(symbol) {
                            SideTableSymbolIndex::record_refusal(
                                sink.side_table,
                                ResolveRefusalKind::AmbiguousName,
                                member_idents[0].source_span(),
                                Some(symbol),
                                None,
                            );
                            return None;
                        }
                        sink.bind_expression_symbol(handle, symbol);
                        Some(symbol)
                    }
                    QualifiedNameLookup::UnknownMember { parent } => {
                        let span = member_idents
                            .last()
                            .map_or(SourceSpan::default(), |ident| ident.source_span());
                        let type_lookup = symbols
                            .record(parent)
                            .is_some_and(|record| record.kind == SideTableSymbolKind::Data)
                            .then_some(TypeLookup::DataMember(handle));
                        sink.side_table.record_refusal(ResolveRefusal {
                            kind: ResolveRefusalKind::UndeclaredIdentifier,
                            span,
                            existing_symbol: None,
                            related_symbol: Some(parent),
                            type_lookup,
                        });
                        None
                    }
                    QualifiedNameLookup::NotFound => {
                        if let Some(refusal) = private_import(
                            sink,
                            symbols,
                            source_id,
                            segments,
                            member_idents[0].source_span(),
                        ) {
                            sink.side_table.record_refusal(refusal);
                            return None;
                        }
                        let captured = if member_idents.len() == 1 {
                            symbols.enclosing_runtime_binding(scope, member_idents[0].as_str(ast))
                        } else {
                            None
                        };
                        let type_lookup = if captured.is_some() {
                            Some(TypeLookup::CapturedRuntimeBinding(handle))
                        } else {
                            Some(TypeLookup::ValueLookup(sink.current_item))
                        };
                        sink.side_table.record_refusal(ResolveRefusal {
                            kind: ResolveRefusalKind::UndeclaredIdentifier,
                            span: member_idents[0].source_span(),
                            existing_symbol: captured,
                            related_symbol: None,
                            type_lookup,
                        });
                        None
                    }
                }
            })
        }
        ExpressionNode::Call(call) => {
            resolve_call_expression(ast, sink, symbols, scope, source_id, handle, call)
        }
        ExpressionNode::StructLiteral(literal_handle) => {
            let literal = ast.expressions.struct_literal(*literal_handle);
            resolve_struct_literal(ast, sink, symbols, scope, source_id, handle, literal)
        }
        ExpressionNode::Block(block) => {
            let block_scope = symbols.insert_symbol(
                SideTableSymbolKind::BlockScope,
                Some(scope),
                0,
                source_id,
                false,
                None,
            );
            for &stmt in ast.statements.block_statements(block.statements) {
                resolve_statement(ast, sink, symbols, block_scope, source_id, stmt);
            }
            if block.tail.is_valid() {
                resolve_expression(
                    ast,
                    sink,
                    symbols,
                    block_scope,
                    source_id,
                    block.tail,
                    false,
                )
            } else {
                None
            }
        }
        ExpressionNode::Match(match_expr) => {
            for subject in ast.expressions.match_subject_values(*match_expr) {
                resolve_expression(ast, sink, symbols, scope, source_id, subject, false);
            }
            for arm in ast.expressions.match_arms(match_expr.arms) {
                let arm_scope = symbols.insert_symbol(
                    SideTableSymbolKind::BlockScope,
                    Some(scope),
                    0,
                    source_id,
                    false,
                    None,
                );
                for pattern in ast.expressions.match_patterns(arm.patterns) {
                    match pattern {
                        MatchPattern::Wildcard => {}
                        MatchPattern::Value(value_expr) => {
                            resolve_match_value_pattern(
                                ast,
                                sink,
                                symbols,
                                arm_scope,
                                source_id,
                                *value_expr,
                            );
                        }
                        MatchPattern::Destructure(destructure) => {
                            resolve_destructure_pattern(
                                ast,
                                sink,
                                symbols,
                                arm_scope,
                                source_id,
                                destructure,
                            );
                        }
                    }
                }
                if arm.guard.is_valid() {
                    resolve_expression(ast, sink, symbols, arm_scope, source_id, arm.guard, false);
                }
                if arm.value.is_valid() {
                    resolve_expression(ast, sink, symbols, arm_scope, source_id, arm.value, false);
                }
            }
            None
        }
        ExpressionNode::Binary(binary) => {
            let mut rights = vec![binary.right];
            let mut cursor = binary.left;
            while let ExpressionNode::Binary(inner) = ast.expressions.expression(cursor) {
                rights.push(inner.right);
                cursor = inner.left;
            }
            resolve_expression(ast, sink, symbols, scope, source_id, cursor, false);
            for right in rights.into_iter().rev() {
                resolve_expression(ast, sink, symbols, scope, source_id, right, false);
            }
            None
        }
        ExpressionNode::Unary(unary) => {
            resolve_expression(ast, sink, symbols, scope, source_id, unary.operand, false);
            None
        }
        ExpressionNode::Cast(cast_handle) => {
            let cast = ast.expressions.cast(*cast_handle);
            resolve_expression(ast, sink, symbols, scope, source_id, cast.value, false);
            if cast.target_type.is_valid() {
                resolve_type_reference(ast, sink, symbols, scope, source_id, cast.target_type);
            }
            let domain_idents = ast
                .expressions
                .identifier_path_members(cast.semantic_domain);
            if !domain_idents.is_empty() {
                with_identifier_path_segments(ast, domain_idents, |segments| {
                    match symbols.resolve_qualified_path(
                        sink.read_side_table(),
                        scope,
                        source_id,
                        segments,
                        NS_DOMAIN,
                    ) {
                        QualifiedNameLookup::Resolved { symbol, .. } => {
                            if segments.len() > 1 || symbols.unique_domain_declaration(symbol) {
                                sink.bind_expression_symbol(handle, symbol);
                                if let Some(name) = domain_idents.last() {
                                    sink.side_table
                                        .cast_domains
                                        .push((name.source_span(), symbol));
                                }
                            }
                        }
                        QualifiedNameLookup::UnknownMember { .. } => {
                            SideTableSymbolIndex::record_refusal(
                                sink.side_table,
                                ResolveRefusalKind::UndeclaredType,
                                domain_idents[0].source_span(),
                                None,
                                None,
                            );
                        }
                        QualifiedNameLookup::NotFound => {
                            if segments.len() > 1 {
                                SideTableSymbolIndex::record_refusal(
                                    sink.side_table,
                                    ResolveRefusalKind::UndeclaredType,
                                    domain_idents[0].source_span(),
                                    None,
                                    None,
                                );
                            }
                        }
                    }
                });
            }
            for &arg in ast
                .type_references
                .type_reference_handles(cast.semantic_domain_arguments)
            {
                resolve_generic_argument_type_reference(ast, sink, symbols, scope, source_id, arg);
            }
            None
        }
        ExpressionNode::Indexed(indexed) => {
            resolve_expression(
                ast,
                sink,
                symbols,
                scope,
                source_id,
                indexed.collection,
                false,
            );
            resolve_expression(ast, sink, symbols, scope, source_id, indexed.index, false);
            None
        }
        ExpressionNode::Range(range) => {
            resolve_expression(ast, sink, symbols, scope, source_id, range.start, false);
            resolve_expression(ast, sink, symbols, scope, source_id, range.end, false);
            None
        }
        ExpressionNode::Membership(membership_handle) => {
            let membership = ast.expressions.membership(*membership_handle);
            resolve_expression(
                ast,
                sink,
                symbols,
                scope,
                source_id,
                membership.value,
                false,
            );
            let domain_idents = ast.expressions.identifier_path_members(membership.domain);
            if !domain_idents.is_empty() {
                let first_span = domain_idents[0].source_span();
                let last_span = domain_idents.last().unwrap().source_span();
                let full_span = SourceSpan::new(
                    first_span.source_id,
                    source_text::Span::new(first_span.span.start, last_span.span.end),
                );
                with_identifier_path_segments(ast, domain_idents, |segments| {
                    if !check_ambiguous_case_domain_membership(
                        ast, sink, symbols, scope, segments, full_span,
                    ) {
                        match symbols.resolve_qualified_path(
                            sink.read_side_table(),
                            scope,
                            source_id,
                            segments,
                            NS_DOMAIN | NS_TYPE | NS_VALUE,
                        ) {
                            QualifiedNameLookup::Resolved { symbol, .. } => {
                                sink.bind_expression_symbol(handle, symbol);
                            }
                            QualifiedNameLookup::UnknownMember { parent } => {
                                SideTableSymbolIndex::record_refusal(
                                    sink.side_table,
                                    ResolveRefusalKind::UndeclaredType,
                                    domain_idents.last().unwrap().source_span(),
                                    None,
                                    Some(parent),
                                );
                            }
                            QualifiedNameLookup::NotFound => {
                                SideTableSymbolIndex::record_refusal(
                                    sink.side_table,
                                    ResolveRefusalKind::UndeclaredType,
                                    domain_idents[0].source_span(),
                                    None,
                                    None,
                                );
                            }
                        }
                    }
                });
            }
            for &arg in ast
                .type_references
                .type_reference_handles(membership.domain_arguments)
            {
                resolve_type_reference(ast, sink, symbols, scope, source_id, arg);
            }
            sink.expression_symbol(handle)
        }
        ExpressionNode::Member(member_handle) => {
            let member = ast.expressions.member(*member_handle);
            let receiver_sym =
                resolve_expression(ast, sink, symbols, scope, source_id, member.receiver, false);
            if let Some(receiver_symbol) = receiver_sym {
                let owner = symbols.follow_alias_target(receiver_symbol);
                if symbols.has_children(owner) {
                    let member_name = member.member.as_str(ast);
                    if !member_name.is_empty()
                        && let Some(member_name_id) = symbols.names.lookup(member_name)
                        && let Some(resolved_member) = symbols.find_direct_child_in_namespace(
                            owner,
                            member_name_id,
                            NS_VALUE | NS_TYPE,
                        )
                    {
                        sink.bind_expression_symbol(handle, resolved_member);
                        return Some(resolved_member);
                    }
                }
            }
            None
        }
        ExpressionNode::Borrow(borrow) => {
            resolve_expression(ast, sink, symbols, scope, source_id, borrow.target, false);
            None
        }
        ExpressionNode::ArrayLiteral(elements) => {
            for &element in ast.expressions.expression_handles(*elements) {
                resolve_expression(ast, sink, symbols, scope, source_id, element, false);
            }
            None
        }
        ExpressionNode::Atomic(atomic) => {
            resolve_expression(ast, sink, symbols, scope, source_id, atomic.value, false);
            if atomic.result.is_valid() {
                resolve_expression(ast, sink, symbols, scope, source_id, atomic.result, false);
            }
            None
        }
        ExpressionNode::RequirementBinding(binding) => {
            resolve_expression(ast, sink, symbols, scope, source_id, binding.machine, false);
            for &arg in ast
                .type_references
                .type_reference_handles(binding.trait_arguments)
            {
                resolve_type_reference(ast, sink, symbols, scope, source_id, arg);
            }
            if let QualifiedNameLookup::Resolved { symbol, .. } = symbols.resolve_path_str(
                sink.read_side_table(),
                scope,
                source_id,
                binding.trait_name.as_str(ast),
                NS_TYPE,
            ) && symbols
                .record(symbol)
                .is_some_and(|record| record.kind == SideTableSymbolKind::Trait)
            {
                sink.bind_expression_symbol(handle, symbol);
                return Some(symbol);
            }
            None
        }
        ExpressionNode::TypeExpression(type_ref) => {
            let symbol = resolve_generic_argument_type_reference(
                ast, sink, symbols, scope, source_id, *type_ref,
            )?;
            sink.bind_expression_symbol(handle, symbol);
            Some(symbol)
        }
        ExpressionNode::ZeroValue(type_ref) => {
            resolve_type_reference(ast, sink, symbols, scope, source_id, *type_ref)
        }
        ExpressionNode::SavedSubject(_)
        | ExpressionNode::Boolean(_)
        | ExpressionNode::Float(_)
        | ExpressionNode::UndeterminedNaN(_)
        | ExpressionNode::Integer(_)
        | ExpressionNode::String(_) => None,
    }
}

/// Product declarations have no Build value. Only a selected core query can
/// defer the original, unapplied name to lookup in the Product source graph.
fn product_description_operation(
    ast: &SyntaxTrees,
    sink: &ResolveSink<'_>,
    symbols: &SideTableSymbolIndex,
    source_id: SourceId,
    call: &TableCallExpression,
    target: SymbolId,
    operand: ExpressionHandle,
) -> Option<BuildOperation> {
    use language_core::bundled_files::BundledFile;
    use language_core::core_vocabulary::{
        CoreVocabulary, CoreVocabularyCatalog, ReflectionDeclaration,
    };

    if !symbols.is_build_scope_source(source_id)
        || !call.target_is_static
        || !call.callee.is_valid()
        || call.receiver.is_valid()
        || !call.machine_arguments.is_empty()
        || !call.lifetime_arguments.is_empty()
        || !call.evidence_arguments.is_empty()
        || !operand.is_valid()
    {
        return None;
    }
    let target_symbol = target;
    let record = symbols.record(target_symbol)?;
    let module = record.parent()?;
    if record.kind != SideTableSymbolKind::Machine
        || !record.is_public()
        || symbols.is_overloaded_machine(target_symbol)
        || !symbols.is_build_reflection_module(module)
    {
        return None;
    }
    let target = call.target.as_str(ast);
    if !names_file_alias(target) {
        return None;
    }
    let alias = semantic_vocabulary::SourceLocator::parse(target)?.alias?;
    if symbols
        .lookup_file_alias(sink.read_side_table(), source_id, alias)?
        .target_scope
        != module
    {
        return None;
    }
    let Item::Machine(machine) = ast.root_item(symbols.item_handle(target_symbol)?) else {
        return None;
    };
    let CoreVocabulary::Reflection(query) = CoreVocabularyCatalog::classify_bundled(
        BundledFile::CoreReflect,
        machine.name.as_str(ast),
    )?
    else {
        return None;
    };
    let operation = match query {
        ReflectionDeclaration::Parameter => BuildOperation::ParameterDescription,
        ReflectionDeclaration::Field => BuildOperation::FieldDescription,
        ReflectionDeclaration::CaseOf => BuildOperation::CaseDescription,
        ReflectionDeclaration::Schema
        | ReflectionDeclaration::Fields
        | ReflectionDeclaration::FieldCollection
        | ReflectionDeclaration::Callable
        | ReflectionDeclaration::CallableInfo
        | ReflectionDeclaration::TypeSchema
        | ReflectionDeclaration::CaseInfo
        | ReflectionDeclaration::FieldInfo
        | ReflectionDeclaration::ParameterInfo
        | ReflectionDeclaration::VisitRuntimeFields
        | ReflectionDeclaration::VisitRuntimeFieldsMut
        | ReflectionDeclaration::InspectRecordFields
        | ReflectionDeclaration::VisitActiveFields
        | ReflectionDeclaration::VisitActiveFieldsMut => return None,
    };
    let ExpressionNode::Name {
        members,
        application,
    } = ast.expressions.expression(operand)
    else {
        return None;
    };
    let members = ast.expressions.identifier_path_members(*members);
    if (members.len() < 2 && application.is_none())
        || members.is_empty()
        || members
            .iter()
            .any(|name| name.source_span().source_id != source_id)
    {
        return None;
    }
    let first_text = members.first()?.as_str(ast);
    if names_file_alias(first_text)
        && let Some(alias) =
            semantic_vocabulary::SourceLocator::parse(first_text).and_then(|locator| locator.alias)
    {
        if let Some(binding) = symbols.lookup_file_alias(sink.read_side_table(), source_id, alias)
            && symbols.is_build_scope_source(symbols.record(binding.target_scope)?.source_id())
        {
            return None;
        }
        return Some(operation);
    }
    // Also allow bare package-alias product selectors such as `api::Status::Ready`
    // when the leading segment does not refer to a Build-scope file alias.
    if let Some(binding) = symbols.lookup_file_alias(sink.read_side_table(), source_id, first_text)
        && symbols.is_build_scope_source(symbols.record(binding.target_scope)?.source_id())
    {
        return None;
    }
    if members.len() >= 2 {
        return Some(operation);
    }
    None
}

/// Only a case of the resolved machine's own hardware module establishes
/// a feature fact. Aliases can vary independently at the two use sites.
fn cpu_feature_for_call(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &SideTableSymbolIndex,
    call: &TableCallExpression,
    target: SymbolId,
    operand: ExpressionHandle,
) -> Option<language_core::cpu_features::CpuFeature> {
    use language_core::cpu_features::CpuFeature;
    use language_core::sealed_intrinsics::{
        CompilerPrimitive, SealedIntrinsic, SealedIntrinsicCatalog,
    };

    if !call.target_is_static
        || call.receiver.is_valid()
        || !call.callee.is_valid()
        || !call.machine_arguments.is_empty()
        || !call.lifetime_arguments.is_empty()
        || !call.evidence_arguments.is_empty()
        || !operand.is_valid()
    {
        return None;
    }
    let callee = symbols.record(target)?;
    let module = callee.parent()?;
    let hardware = symbols.cpu_feature_module_for(module)?;
    if callee.kind != SideTableSymbolKind::Machine
        || !callee.is_public()
        || symbols.is_overloaded_machine(target)
        || sink.expression_symbol(call.callee) != Some(target)
    {
        return None;
    }
    let Item::Machine(machine) = ast.root_item(symbols.item_handle(target)?) else {
        return None;
    };
    if !machine.bodyless {
        return None;
    }
    let SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::CpuSupports(architecture)) =
        SealedIntrinsicCatalog::classify_bundled(hardware, machine.name.as_str(ast))?
    else {
        return None;
    };
    let ExpressionNode::Name {
        application: None, ..
    } = ast.expressions.expression(operand)
    else {
        return None;
    };
    let variant = symbols.record(sink.expression_symbol(operand)?)?;
    let owner = symbols.record(variant.parent()?)?;
    if variant.kind != SideTableSymbolKind::Variant
        || owner.kind != SideTableSymbolKind::Data
        || owner.parent() != Some(module)
        || owner.name_id != symbols.names.lookup("Feature")?
        || owner.source_id() != callee.source_id()
        || variant.source_id() != callee.source_id()
    {
        return None;
    }
    CpuFeature::from_source_case(architecture, symbols.names.spelling(variant.name_id)?)
}

fn resolve_call_expression(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    scope: SymbolId,
    source_id: SourceId,
    handle: ExpressionHandle,
    call: &TableCallExpression,
) -> Option<SymbolId> {
    let missing_call = |sink: &mut ResolveSink<'_>, span, related_symbol| {
        sink.side_table.record_refusal(ResolveRefusal {
            kind: ResolveRefusalKind::UndeclaredIdentifier,
            span,
            existing_symbol: None,
            related_symbol,
            type_lookup: Some(TypeLookup::Call(sink.current_item)),
        });
    };
    let receiver_symbol = if call.receiver.is_valid() {
        resolve_expression(ast, sink, symbols, scope, source_id, call.receiver, false)
    } else {
        None
    };
    // Only designated declarations take product operands. Ordinary helpers in
    // the Build namespace must be resolved and executed like any other call.
    let build_call = if call.target_is_static
        && symbols.is_build_scope_source(source_id)
        && let Some(owner) = receiver_symbol
        && let Some(name) = symbols.names.lookup(call.target.as_str(ast))
    {
        symbols.find_build_member_for_owner(owner, name)
    } else {
        None
    };
    if build_call == Some(symbol_resolved_trees::side_table::BuildCall::Bind)
        && !call.machine_arguments.is_empty()
    {
        missing_call(sink, call.target.source_span(), receiver_symbol);
        return None;
    }
    let designated_build_operation = build_call
        .and_then(|operation| operation.selection())
        .or_else(|| {
            // Test operands belong to the Product graph. Typing authenticates the
            // receiver before recording the operation on this expression.
            (symbols.is_build_scope_source(source_id)
                && call.receiver.is_valid()
                && !call.target_is_static
                && !call.machine_arguments.is_empty()
                && language_core::build_operations::BuildFacet::BuildTests
                    .method(call.target.as_str(ast))
                    == Some(language_core::build_operations::BuildFacetMethod::Group))
            .then_some(BuildOperation::TestGroupRegistration)
        });
    let arg_handles = ast.expressions.expression_handles(call.arguments);
    let argument_count = arg_handles.len();
    let is_root_binding_call = syntax_trees::root_bindings::is_root_binding_candidate(ast, call);
    let possible_query = argument_count == 1
        && call.target_is_static
        && !call.receiver.is_valid()
        && symbols.has_build_reflection_modules()
        && names_file_alias(call.target.as_str(ast))
        && semantic_vocabulary::SourceLocator::parse(call.target.as_str(ast))
            .is_some_and(|locator| locator.alias.is_some());
    if !possible_query {
        for (position, &argument) in arg_handles.iter().enumerate() {
            if is_root_binding_call
                && (position == 1
                    || (position == 2
                        && matches!(
                            ast.expressions.expression(argument),
                            ExpressionNode::Name { .. }
                        )))
            {
                continue;
            }
            resolve_expression(ast, sink, symbols, scope, source_id, argument, false);
        }
    }

    let mut route = CallRoute {
        kind: CallRouteKind::Ordinary,
        operation: 0,
    };
    if call.receiver.is_valid() {
        let method_name = call.target.as_str(ast);
        if let ExpressionNode::Name { members, .. } = ast.expressions.expression(call.receiver)
            && let Some(receiver_ident) = ast.expressions.identifier_path_members(*members).last()
        {
            match (receiver_ident.as_str(ast), method_name) {
                ("root", "file" | "directory" | "package" | "source" | "sources") => {
                    route.kind = CallRouteKind::RootPath;
                }
                ("root", "description" | "project" | "metadata") => {
                    route.kind = CallRouteKind::RootDescription;
                }
                ("product", "executable" | "library" | "test" | "artifact") => {
                    route.kind = CallRouteKind::Product;
                }
                _ => {}
            }
        }
    }

    let mut callee_application = None;
    let resolved_callee = if call.callee.is_valid() {
        if let ExpressionNode::Name {
            members,
            application,
        } = ast.expressions.expression(call.callee)
        {
            callee_application = application.as_deref();
            let member_idents = ast.expressions.identifier_path_members(*members);
            if member_idents.len() == 2 {
                let owner_name = member_idents[0].as_str(ast);
                if let Some(local_owner) = symbols.lexical_candidate(
                    scope,
                    owner_name,
                    NS_TYPE | NS_VALUE | NS_CONFORMANCE,
                ) && let Some(record) = symbols.record(local_owner)
                    && record.kind == SideTableSymbolKind::GenericConstParam
                    && let Some(enclosing_parent) = record.parent().and_then(|parent| {
                        symbols
                            .record(parent)
                            .and_then(|parent_rec| parent_rec.parent())
                    })
                    && let Some(existing_conf) =
                        symbols.lexical_candidate(enclosing_parent, owner_name, NS_CONFORMANCE)
                {
                    sink.side_table.record_refusal(ResolveRefusal {
                        kind: ResolveRefusalKind::AmbiguousName,
                        span: member_idents[0].source_span(),
                        existing_symbol: Some(existing_conf),
                        related_symbol: Some(local_owner),
                        type_lookup: Some(TypeLookup::AmbiguousStaticCallOwner(call.callee)),
                    });
                    return None;
                }
            }
            if !call.is_runtime_invoke
                && member_idents.len() == 1
                && let head_text = member_idents[0].as_str(ast)
                && !names_file_alias(head_text)
                && let Some(static_sym) = symbols.lexical_static_candidate(
                    scope,
                    head_text,
                    NS_VALUE | NS_TYPE | NS_MATHEMATICAL | NS_DOMAIN | NS_CONFORMANCE,
                )
            {
                let selected = if symbols.is_overloaded_machine(static_sym) {
                    symbols
                        .select_overload_by_arity(static_sym, argument_count)
                        .unwrap_or(static_sym)
                } else {
                    static_sym
                };
                sink.bind_expression_symbol(call.callee, selected);
                Some(selected)
            } else {
                with_identifier_path_segments(ast, member_idents, |segments| {
                    match symbols.resolve_qualified_path(
                        sink.read_side_table(),
                        scope,
                        source_id,
                        segments,
                        NS_VALUE | NS_TYPE | NS_MATHEMATICAL | NS_DOMAIN | NS_CONFORMANCE,
                    ) {
                        QualifiedNameLookup::Resolved {
                            symbol,
                            public_only,
                            call_route,
                        } => {
                            if let Some(selected_route) = call_route {
                                route.kind = selected_route;
                            } else if public_only {
                                route.kind = CallRouteKind::PublicOnly;
                            }
                            let selected = if symbols.is_overloaded_machine(symbol) {
                                symbols
                                    .select_overload_by_arity(symbol, argument_count)
                                    .unwrap_or(symbol)
                            } else {
                                symbol
                            };
                            sink.bind_expression_symbol(call.callee, selected);
                            Some(selected)
                        }
                        QualifiedNameLookup::UnknownMember { parent } => {
                            if symbols.record(parent).is_some_and(|record| {
                                record.kind == SideTableSymbolKind::Conformance
                            }) && let [.., owner, _] = member_idents
                            {
                                sink.side_table.record_refusal(ResolveRefusal {
                                    kind: ResolveRefusalKind::UndeclaredIdentifier,
                                    span: owner.source_span(),
                                    existing_symbol: None,
                                    related_symbol: Some(parent),
                                    type_lookup: Some(TypeLookup::ImplementationOperation(
                                        call.callee,
                                    )),
                                });
                                return None;
                            }
                            let span = member_idents
                                .first()
                                .map_or(SourceSpan::default(), |ident| ident.source_span());
                            missing_call(sink, span, Some(parent));
                            None
                        }
                        QualifiedNameLookup::NotFound => {
                            let span = member_idents
                                .first()
                                .map_or(SourceSpan::default(), |ident| ident.source_span());
                            missing_call(sink, span, None);
                            None
                        }
                    }
                })
            }
        } else {
            resolve_expression(ast, sink, symbols, scope, source_id, call.callee, true)
        }
    } else {
        let target_text = call.target.as_str(ast);
        if target_text.is_empty() {
            None
        } else if call.target_is_static
            && let Some(owner) =
                receiver_symbol.map(|receiver| symbols.follow_alias_target(receiver))
            && symbols.record(owner).is_some_and(|record| {
                matches!(
                    record.kind,
                    SideTableSymbolKind::Trait | SideTableSymbolKind::Conformance
                )
            })
        {
            symbols
                .names
                .lookup(target_text)
                .and_then(|name| symbols.find_direct_child_in_namespace(owner, name, NS_VALUE))
        } else if receiver_symbol.is_some_and(|sym| {
            symbols.record(sym).is_some_and(|record| {
                record.kind == SideTableSymbolKind::Module
                    || (record.kind == SideTableSymbolKind::Data
                        && symbols
                            .build_prelude_module()
                            .is_some_and(|prelude_module| record.parent() == Some(prelude_module)))
            })
        }) && let ExpressionNode::Name { members, .. } =
            ast.expressions.expression(call.receiver)
            && let Some(receiver_ident) = ast.expressions.identifier_path_members(*members).last()
        {
            // Namespace-qualified call parsed with a module receiver (e.g. `Build::bind(...)`,
            // `Build::dependency(...)`, `Optimizations::enable(...)`). Resolve through the
            // module alias so `public` visibility and unknown-member refusals fail closed.
            let receiver_text = receiver_ident.as_str(ast);
            with_prefix_and_str_path_segments(receiver_text, target_text, |segments| match symbols
                .resolve_qualified_path(
                    sink.read_side_table(),
                    scope,
                    source_id,
                    segments,
                    NS_VALUE | NS_TYPE | NS_MATHEMATICAL | NS_DOMAIN | NS_CONFORMANCE,
                ) {
                QualifiedNameLookup::Resolved {
                    symbol,
                    public_only,
                    call_route,
                } => {
                    if let Some(selected_route) = call_route {
                        route.kind = selected_route;
                    } else if public_only {
                        route.kind = CallRouteKind::PublicOnly;
                    }
                    let selected = if symbols.is_overloaded_machine(symbol) {
                        symbols
                            .select_overload_by_arity(symbol, argument_count)
                            .unwrap_or(symbol)
                    } else {
                        symbol
                    };
                    Some(selected)
                }
                QualifiedNameLookup::UnknownMember { parent } => {
                    missing_call(sink, call.target.source_span(), Some(parent));
                    None
                }
                QualifiedNameLookup::NotFound => {
                    missing_call(sink, call.target.source_span(), None);
                    None
                }
            })
        } else {
            match symbols.resolve_path_str(
                sink.read_side_table(),
                scope,
                source_id,
                target_text,
                NS_VALUE | NS_TYPE | NS_MATHEMATICAL | NS_DOMAIN | NS_CONFORMANCE,
            ) {
                QualifiedNameLookup::Resolved {
                    symbol,
                    public_only,
                    call_route,
                } => {
                    if let Some(selected_route) = call_route {
                        route.kind = selected_route;
                    } else if public_only {
                        route.kind = CallRouteKind::PublicOnly;
                    }
                    let selected = if symbols.is_overloaded_machine(symbol) {
                        symbols
                            .select_overload_by_arity(symbol, argument_count)
                            .unwrap_or(symbol)
                    } else {
                        symbol
                    };
                    Some(selected)
                }
                QualifiedNameLookup::UnknownMember { parent } => {
                    missing_call(sink, call.target.source_span(), Some(parent));
                    None
                }
                QualifiedNameLookup::NotFound => {
                    // Receiver method calls (`value.method(...)`) are resolved during typing
                    // once the receiver's type is known.
                    if !call.receiver.is_valid() {
                        missing_call(sink, call.target.source_span(), None);
                    }
                    None
                }
            }
        }
    };

    if possible_query {
        let operand = arg_handles[0];
        if let Some(operation) = resolved_callee.and_then(|target| {
            product_description_operation(ast, sink, symbols, source_id, call, target, operand)
        }) {
            route.kind = CallRouteKind::InstalledBuild(operation);
        } else {
            resolve_expression(ast, sink, symbols, scope, source_id, operand, false);
        }
    }
    if symbols.has_cpu_feature_modules()
        && let [operand] = arg_handles
        && let Some(target) = resolved_callee
        && let Some(feature) = cpu_feature_for_call(ast, sink, symbols, call, target, *operand)
    {
        route.kind = CallRouteKind::CpuSupports(feature);
    }
    if !call.receiver.is_valid()
        && let Some(record) = resolved_callee.and_then(|symbol| symbols.record(symbol))
        && record.kind == SideTableSymbolKind::BuiltinFunction
        && record.parent() == Some(SymbolId::ROOT)
        && let Some(query) = symbols
            .names
            .spelling(record.name_id)
            .and_then(language_core::data_layout_queries::DataLayoutQueryKind::from_target_name)
    {
        route.kind = CallRouteKind::DataLayout(query);
    }
    // Data layout queries (`size_of::<T>()`, `align_of::<T>()`) take a type
    // operand, so value-only declarations (such as `const u13`) never shadow
    // builtin integer types there.
    let static_arg_namespaces = if matches!(route.kind, CallRouteKind::DataLayout(_)) {
        NS_TYPE
    } else {
        NS_TYPE | NS_VALUE
    };
    for (position, static_arg) in call.machine_arguments.iter().enumerate() {
        // Designated Build product operands (e.g. `builder.tests.group::<|tests|::Suite::run>()`,
        // `Build::select::<...>`, `Build::bind_native::<...>`) name Product declarations that are
        // resolved against the Product stage after Build runs, not Build-stage values.
        if designated_build_operation.is_some_and(|operation| {
            operation == BuildOperation::TestGroupRegistration
                // Readiness names a service in this Build invocation. Only
                // its supplied backing belongs to the separate library.
                || (operation.product_operand_role(position).is_some()
                    && !(operation == BuildOperation::ProviderReadiness && position == 0))
        }) {
            continue;
        }
        resolve_static_machine_argument(
            ast,
            sink,
            symbols,
            scope,
            source_id,
            static_arg,
            static_arg_namespaces,
        );
    }
    if let Some(app) = callee_application {
        for arg in app.arguments.iter() {
            resolve_static_machine_argument(
                ast,
                sink,
                symbols,
                scope,
                source_id,
                arg,
                static_arg_namespaces,
            );
        }
    }
    // Path callees and static receivers use the same declaration chosen at
    // prelude registration, even when the Build namespace has its own file.
    if symbols.has_build_members()
        && let Some(selected) = resolved_callee
        && let Some(operation) = symbols.find_build_member(selected)
    {
        route.kind = CallRouteKind::DesignatedBuild(operation);
    }
    if route.kind != CallRouteKind::Ordinary || route.operation != 0 {
        sink.record_call_route(handle, route);
    }
    if let Some(callee_symbol) = resolved_callee {
        sink.bind_expression_symbol(handle, callee_symbol);
    }
    resolved_callee
}

pub(super) fn check_ambiguous_case_domain_membership(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    scope: SymbolId,
    segments: &[&str],
    full_span: SourceSpan,
) -> bool {
    if segments.len() != 2 {
        return false;
    }
    let Some(owner_sym) = symbols.lexical_candidate(scope, segments[0], NS_TYPE) else {
        return false;
    };
    let owner_target = symbols.follow_alias_target(owner_sym);
    if !symbols
        .record(owner_target)
        .is_some_and(|record| record.kind == SideTableSymbolKind::Data)
    {
        return false;
    }
    let Some(leaf_name_id) = symbols.names.lookup(segments[1]) else {
        return false;
    };
    let Some(variant_sym) = symbols.find_direct_child_by_name_and_kind(
        owner_target,
        leaf_name_id,
        SideTableSymbolKind::Variant,
    ) else {
        return false;
    };
    let Some(domain_sym) = symbols.lexical_candidate(scope, segments[1], NS_DOMAIN) else {
        return false;
    };
    let domain_matches_owner = symbols.item_handle(domain_sym).is_some_and(|item_handle| {
        let Item::Domain(domain) = ast.root_item(item_handle) else {
            return false;
        };
        semantic_vocabulary::RequirementName::parse(domain.name.as_str(ast)).is_some_and(|member| {
            member.method == segments[1]
                && symbols
                    .lexical_candidate(scope, member.owner, NS_TYPE)
                    .is_some_and(|carrier| symbols.follow_alias_target(carrier) == owner_target)
        })
    });
    if !domain_matches_owner {
        return false;
    }
    SideTableSymbolIndex::record_refusal(
        sink.side_table,
        ResolveRefusalKind::AmbiguousMembership,
        full_span,
        Some(variant_sym),
        Some(domain_sym),
    );
    true
}

fn resolve_struct_literal(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    scope: SymbolId,
    source_id: SourceId,
    handle: ExpressionHandle,
    literal: &TableStructLiteral,
) -> Option<SymbolId> {
    if literal.application_type.is_valid() {
        let applied_to_variant = if let TypeReferenceNode::ConstructorCarrier(argument) =
            ast.type_references.type_reference(literal.application_type)
            && !argument.path.is_empty()
            && argument.application.is_some()
        {
            with_identifier_path_segments(ast, &argument.path, |segments| {
                if !matches!(
                    symbols.resolve_qualified_path(
                        sink.read_side_table(),
                        scope,
                        source_id,
                        segments,
                        NS_TYPE,
                    ),
                    QualifiedNameLookup::Resolved { .. }
                ) && let QualifiedNameLookup::Resolved { symbol, .. } = symbols
                    .resolve_qualified_path(
                        sink.read_side_table(),
                        scope,
                        source_id,
                        segments,
                        NS_VALUE,
                    )
                    && symbols
                        .record(symbol)
                        .is_some_and(|record| record.kind == SideTableSymbolKind::Variant)
                {
                    let span = argument
                        .path
                        .last()
                        .map_or(SourceSpan::default(), |ident| ident.source_span());
                    sink.side_table.record_refusal(ResolveRefusal {
                        kind: ResolveRefusalKind::InvalidConstructorApplication,
                        span,
                        existing_symbol: None,
                        related_symbol: Some(symbol),
                        type_lookup: Some(TypeLookup::CaseConstructorArguments),
                    });
                    true
                } else {
                    false
                }
            })
        } else {
            false
        };
        if !applied_to_variant {
            resolve_reference(
                ast,
                sink,
                symbols,
                scope,
                source_id,
                literal.application_type,
                TypePosition::Pattern,
            );
        }
    }

    let ctor_text = literal.constructor_name.as_str(ast);
    let resolved = if !ctor_text.is_empty() {
        match symbols.resolve_path_str(
            sink.read_side_table(),
            scope,
            source_id,
            ctor_text,
            NS_TYPE | NS_VALUE,
        ) {
            QualifiedNameLookup::Resolved { symbol, .. } => {
                sink.bind_expression_symbol(handle, symbol);
                Some(symbol)
            }
            QualifiedNameLookup::UnknownMember { parent } => {
                SideTableSymbolIndex::record_refusal(
                    sink.side_table,
                    ResolveRefusalKind::InvalidConstructorApplication,
                    literal.constructor_name.source_span(),
                    None,
                    Some(parent),
                );
                None
            }
            QualifiedNameLookup::NotFound => {
                SideTableSymbolIndex::record_refusal(
                    sink.side_table,
                    ResolveRefusalKind::InvalidConstructorApplication,
                    literal.constructor_name.source_span(),
                    None,
                    None,
                );
                None
            }
        }
    } else {
        None
    };

    for field in ast.expressions.struct_fields(literal.fields) {
        resolve_expression(ast, sink, symbols, scope, source_id, field.value, false);
    }

    resolved
}
