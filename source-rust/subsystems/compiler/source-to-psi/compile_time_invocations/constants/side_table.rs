// Evaluates, settles, and validates `Item::Const` declarations and fixed-array extents from Stage 02–04 side-tables.

use diagnostics::{CheckingRefusalKind, Diagnostic, DriverRefusalKind, RefusalKind};
use prepared_source::side_table::PreparedPayload;
use prepared_source::side_table::{PreparedConstValue, PreparedSideTable};
use symbol_resolved_trees::side_table::ResolvedSideTable;
use syntax_trees::item::Item;
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};
use typed_trees::side_table::{FixedArrayExtent, TypeId, TypeKind, TypedSideTable};

use crate::compile_time_invocations::BuildTimeValue;
use crate::compile_time_invocations::side_table::{
    SideTableContext, SideTableExecutionRequest, settle_side_table_demands,
};

/// One compile-time constant evaluated directly from additive side-tables.
#[derive(Debug, Clone, PartialEq)]
pub struct SideTableEvaluatedConstant {
    pub symbol_id: u32,
    pub name: String,
    pub value: PreparedConstValue,
    pub build_time_value: Option<BuildTimeValue>, // `None` for receipts or deferred layouts that have no build-time value projection.
    pub canonical_encoding: Option<String>, // `None` for `EvaluatedRef` entries without a stored receipt encoding.
}

/// Evaluates and validates all `Item::Const` declarations directly from additive
/// side-tables without reading `TypedTrees`.
///
/// Fails closed if `prepared` contains constant refusals, if any constant has a
/// reference type, or if any resolved constant has no folded value.
pub fn evaluate_constants_from_side_tables(
    context: &SideTableContext<'_>,
) -> Result<Vec<SideTableEvaluatedConstant>, Vec<Diagnostic>> {
    let mut diagnostics = Vec::new();
    let mut results = Vec::new();

    for &item_handle in &context.syntax.roots.items {
        let Item::Const(constant) = context.syntax.items.item(item_handle) else {
            continue;
        };
        if let Some(const_type_sym) = context
            .resolved
            .type_symbol(context.dense_index, constant.declaration.type_reference)
            && context.syntax.root_item_handles().iter().any(|&h| {
                context.resolved.item_symbol(context.dense_index, h) == Some(const_type_sym)
                    && matches!(
                        context.syntax.root_item(h),
                        Item::Trait(trait_def) if trait_def.is_boundary
                    )
            })
        {
            continue;
        }
        let Some(symbol) = context
            .resolved
            .item_symbol(context.dense_index, item_handle)
        else {
            continue;
        };
        let symbol_id = symbol.raw();
        let name = constant.name.as_str(context.syntax).to_owned();

        // Reject reference-typed constants (constants must carry unrestricted values).
        if let Some(item_slot) = context.dense_index.item_slot(item_handle)
            && let Some(declared_type) = context.typed.item_type(item_slot)
            && !type_is_unrestricted_const_carrier(context, declared_type)
        {
            diagnostics.push(
                Diagnostic::error(format!(
                    "constant `{name}` must have an unrestricted value type"
                ))
                .with_refusal_kind(DriverRefusalKind::CompileTimeInvocationFailed),
            );
            continue;
        }

        let Some(value) = context.prepared.symbol_const_value(symbol_id) else {
            if constant.value().is_valid()
                && matches!(
                    context.syntax.expressions.expression(constant.value()),
                    syntax_trees::expression::ExpressionNode::RequirementBinding(_)
                )
            {
                continue;
            }
            diagnostics.push(
                Diagnostic::error(format!(
                    "constant `{name}` has no evaluated side-table value"
                ))
                .with_refusal_kind(DriverRefusalKind::CompileTimeInvocationFailed),
            );
            continue;
        };

        let build_time_value = prepared_const_to_build_time_value(context.prepared, value);
        let canonical_encoding = canonical_const_encoding(context.prepared, value);
        results.push(SideTableEvaluatedConstant {
            symbol_id,
            name,
            value,
            build_time_value,
            canonical_encoding,
        });
    }

    if !diagnostics.is_empty() {
        return Err(diagnostics);
    }
    results.sort_unstable_by_key(|entry| entry.symbol_id);
    Ok(results)
}

/// Settles unevaluated `Item::Const` declarations whose initializers contain
/// calls to prepared pure compile-time helper machines, installs
/// their evaluated results into `prepared`, and
/// returns the complete validated [`SideTableEvaluatedConstant`] roster.
/// Target and provider selections available while settling provider-dependent
/// `const` initializers directly from additive side-tables.
#[derive(Debug, Clone, Copy, Default)]
pub struct ConstantProviderInputs<'a> {
    pub targets: &'a [&'a str],
    pub explicit: &'a [crate::compile_product::provider_declarations::SideTableProviderSelection],
    pub defaults: &'a [crate::compile_product::provider_declarations::SideTableProviderSelection],
}

pub fn prepare_constants_from_side_tables(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    typed: &TypedSideTable,
    prepared: &mut PreparedSideTable,
) -> Result<Vec<SideTableEvaluatedConstant>, Vec<Diagnostic>> {
    prepare_constants_from_side_tables_with_providers(
        syntax,
        dense_index,
        resolved,
        typed,
        prepared,
        ConstantProviderInputs::default(),
    )
}

enum CompileTimeDemandKind {
    Const {
        symbol_id: u32,
        item_handle: syntax_trees::item::ItemHandle,
        name: String,
    },
    TypeArgCall {
        expression_handle: syntax_trees::expression::ExpressionHandle,
        expression_slot: u32,
        callee_symbol: u32,
        enclosing_machine_symbol: u32,
    },
}

struct CompileTimeDemand {
    kind: CompileTimeDemandKind,
    description: String,
    span: source_text::SourceSpan,
    root_expression: syntax_trees::expression::ExpressionHandle,
}

fn validate_constant_domain_issuance(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
) -> Result<(), Vec<Diagnostic>> {
    use syntax_trees::types::TypeReferenceNode;
    use syntax_trees::visit::visit_machine_expressions;

    fn policy_restricts_issuance(
        syntax: &SyntaxTrees,
        policy: &syntax_trees::expression::StaticMachineArgument,
    ) -> bool {
        let Some(policy_name) = policy
            .selected_name(syntax)
            .map(|id| id.as_str(syntax).to_owned())
        else {
            return true;
        };
        let mut saw_unrestricted = false;
        let mut saw_only = false;
        for &item_handle in &syntax.roots.items {
            let Item::Conformance(conformance) = syntax.items.item(item_handle) else {
                continue;
            };
            let matches_name = conformance.alias.as_ref().map(|id| id.as_str(syntax))
                == Some(policy_name.as_str());
            if !matches_name {
                continue;
            }
            for member in syntax.items.conformance_members(conformance.members) {
                let syntax_trees::item::ConformanceMember::Machine(machine) = member else {
                    continue;
                };
                if machine.name.as_str(syntax) != "plan" {
                    continue;
                }
                visit_machine_expressions(
                    syntax,
                    machine,
                    None,
                    &|_| None,
                    &mut |expr| match syntax.expressions.expression(expr) {
                        syntax_trees::expression::ExpressionNode::Name { members, .. } => {
                            let names: Vec<_> = syntax
                                .expressions
                                .identifier_path_members(*members)
                                .iter()
                                .map(|id| id.as_str(syntax))
                                .collect();
                            if names.ends_with(&["Issuance", "Unrestricted"]) {
                                saw_unrestricted = true;
                            }
                            if names.ends_with(&["Issuance", "Only"]) {
                                saw_only = true;
                            }
                        }
                        syntax_trees::expression::ExpressionNode::StructLiteral(lit) => {
                            let ctor = lit.constructor_name.as_str(syntax);
                            if ctor == "Only" || ctor.ends_with("::Only") {
                                saw_only = true;
                            }
                        }
                        _ => {}
                    },
                );
            }
        }
        saw_only || !saw_unrestricted
    }

    fn format_domain_name(
        syntax: &SyntaxTrees,
        domain: &syntax_trees::item::DomainDefinition,
    ) -> String {
        let name = domain.name.as_str(syntax);
        if name.contains("::") {
            return name.to_owned();
        }
        if domain.target_type.is_valid()
            && let TypeReferenceNode::Named(target) =
                syntax.type_references.type_reference(domain.target_type)
        {
            return format!("{}::{name}", target.as_str(syntax));
        }
        name.to_owned()
    }

    fn check_type_ref(
        syntax: &SyntaxTrees,
        dense_index: &DenseSyntaxIndex,
        resolved: &ResolvedSideTable,
        constant_name: &str,
        constant_span: source_text::SourceSpan,
        type_ref: syntax_trees::types::TypeReferenceHandle,
        depth: usize,
    ) -> Result<(), Vec<Diagnostic>> {
        if !type_ref.is_valid() || depth >= 16 {
            return Ok(());
        }
        match *syntax.type_references.type_reference(type_ref) {
            TypeReferenceNode::Constrained {
                base_type,
                constraints,
            } => {
                for (ordinal, _) in syntax
                    .type_references
                    .constraints(constraints)
                    .iter()
                    .enumerate()
                {
                    let Some(domain_sym) =
                        resolved.constraint_domain(dense_index, type_ref, ordinal)
                    else {
                        continue;
                    };
                    let Some(&item_handle) = syntax
                        .roots
                        .items
                        .iter()
                        .find(|&&h| resolved.item_symbol(dense_index, h) == Some(domain_sym))
                    else {
                        continue;
                    };
                    let Item::Domain(domain) = syntax.items.item(item_handle) else {
                        continue;
                    };
                    if let Some(policy) = domain.access_policy.as_deref()
                        && policy_restricts_issuance(syntax, policy)
                    {
                        let domain_name = format_domain_name(syntax, domain);
                        return Err(vec![
                            Diagnostic::error(format!(
                                "constant `{constant_name}` evaluation: a constant grants no authority, and `{domain_name}` restricts who may issue it: the constant would re-establish it from the evaluated value; declare the constant with the bare carrier and qualify it through an issuer"
                            ))
                            .with_source_span(constant_span)
                            .with_refusal_kind(DriverRefusalKind::CompileTimeInvocationFailed),
                        ]);
                    }
                }
                check_type_ref(
                    syntax,
                    dense_index,
                    resolved,
                    constant_name,
                    constant_span,
                    base_type,
                    depth + 1,
                )
            }
            TypeReferenceNode::FixedArray { element_type, .. }
            | TypeReferenceNode::Slice { element_type } => check_type_ref(
                syntax,
                dense_index,
                resolved,
                constant_name,
                constant_span,
                element_type,
                depth + 1,
            ),
            TypeReferenceNode::Reference { referee, .. } => check_type_ref(
                syntax,
                dense_index,
                resolved,
                constant_name,
                constant_span,
                referee,
                depth + 1,
            ),
            TypeReferenceNode::Generic { arguments, .. } => {
                for &arg in syntax.type_references.type_reference_handles(arguments) {
                    check_type_ref(
                        syntax,
                        dense_index,
                        resolved,
                        constant_name,
                        constant_span,
                        arg,
                        depth + 1,
                    )?;
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }

    for &item_handle in &syntax.roots.items {
        let Item::Const(constant) = syntax.items.item(item_handle) else {
            continue;
        };
        if constant.type_reference.is_valid() {
            check_type_ref(
                syntax,
                dense_index,
                resolved,
                constant.name.as_str(syntax),
                constant.name.source_span(),
                constant.type_reference,
                0,
            )?;
        }
    }
    Ok(())
}

fn discover_type_arg_call_demands(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    prepared: &PreparedSideTable,
) -> Vec<CompileTimeDemand> {
    use syntax_trees::expression::ExpressionNode;
    use syntax_trees::statement::StatementNode;
    use syntax_trees::types::{FixedArrayLength, TypeReferenceHandle, TypeReferenceNode};

    let mut demands = Vec::new();
    let mut seen_slots = Vec::new();

    let mut collect_type_ref = |enclosing_name: &str,
                                enclosing_symbol: u32,
                                root_ref: TypeReferenceHandle| {
        let mut stack = vec![root_ref];
        while let Some(type_ref) = stack.pop() {
            if !type_ref.is_valid() {
                continue;
            }
            match syntax.type_references.type_reference(type_ref) {
                TypeReferenceNode::FixedArray {
                    element_type,
                    length,
                } => {
                    stack.push(*element_type);
                    if let FixedArrayLength::Expression(len_ref) = length
                        && let &TypeReferenceNode::ConstExpression(expr) =
                            syntax.type_references.type_reference(*len_ref)
                        && let ExpressionNode::Call(call) = syntax.expressions.expression(expr)
                        && call.arguments.is_empty()
                        && !call.receiver.is_valid()
                        && !matches!(
                            resolved
                                .call_route_for_expression(dense_index, expr)
                                .map(|route| route.kind),
                            Some(
                                symbol_resolved_trees::side_table::CallRouteKind::DataLayout(_)
                                    | symbol_resolved_trees::side_table::CallRouteKind::CpuSupports(
                                        _
                                    )
                            )
                        )
                        && let Some(callee_sym) = call
                            .callee
                            .is_valid()
                            .then(|| resolved.expression_symbol(dense_index, call.callee))
                            .flatten()
                            .or_else(|| resolved.expression_symbol(dense_index, expr))
                        && let Some(expr_slot) = dense_index.expression_slot(expr)
                        && prepared.expression_const_value(expr_slot).is_none()
                        && !seen_slots.contains(&expr_slot)
                    {
                        seen_slots.push(expr_slot);
                        demands.push(CompileTimeDemand {
                            kind: CompileTimeDemandKind::TypeArgCall {
                                expression_handle: expr,
                                expression_slot: expr_slot,
                                callee_symbol: callee_sym.raw(),
                                enclosing_machine_symbol: enclosing_symbol,
                            },
                            description: format!("the array extent in `{enclosing_name}`"),
                            span: syntax.expressions.source_span(expr),
                            root_expression: expr,
                        });
                    }
                }
                TypeReferenceNode::Generic { arguments, .. } => {
                    let arg_handles = syntax.type_references.type_reference_handles(*arguments);
                    let owner_info = resolved
                        .type_symbol(dense_index, type_ref)
                        .and_then(|sym| {
                            syntax.roots.items.iter().find_map(|&h| {
                                (resolved.item_symbol(dense_index, h) == Some(sym)).then_some(h)
                            })
                        })
                        .and_then(|h| match syntax.items.item(h) {
                            Item::Data(data) => Some((
                                data.name.as_str(syntax).to_owned(),
                                syntax.items.type_parameters(data.type_parameters),
                            )),
                            _ => None,
                        });
                    for (idx, &arg_ref) in arg_handles.iter().enumerate() {
                        stack.push(arg_ref);
                        if let &TypeReferenceNode::ConstExpression(expr) =
                            syntax.type_references.type_reference(arg_ref)
                            && let ExpressionNode::Call(call) = syntax.expressions.expression(expr)
                            && call.arguments.is_empty()
                            && !call.receiver.is_valid()
                            && !matches!(
                                resolved
                                    .call_route_for_expression(dense_index, expr)
                                    .map(|route| route.kind),
                                Some(
                                    symbol_resolved_trees::side_table::CallRouteKind::DataLayout(_)
                                        | symbol_resolved_trees::side_table::CallRouteKind::CpuSupports(_)
                                )
                            )
                            && let Some(callee_sym) = call
                                .callee
                                .is_valid()
                                .then(|| resolved.expression_symbol(dense_index, call.callee))
                                .flatten()
                                .or_else(|| resolved.expression_symbol(dense_index, expr))
                            && let Some(expr_slot) = dense_index.expression_slot(expr)
                            && prepared.expression_const_value(expr_slot).is_none()
                            && !seen_slots.contains(&expr_slot)
                        {
                            seen_slots.push(expr_slot);
                            let description = if let Some((ref owner_name, params)) = owner_info
                                && let Some(param) = params.get(idx)
                            {
                                format!(
                                    "the const argument for `{}` of `{owner_name}` in `{enclosing_name}`",
                                    param.name.as_str(syntax)
                                )
                            } else {
                                format!("the const argument in `{enclosing_name}`")
                            };
                            demands.push(CompileTimeDemand {
                                kind: CompileTimeDemandKind::TypeArgCall {
                                    expression_handle: expr,
                                    expression_slot: expr_slot,
                                    callee_symbol: callee_sym.raw(),
                                    enclosing_machine_symbol: enclosing_symbol,
                                },
                                description,
                                span: syntax.expressions.source_span(expr),
                                root_expression: expr,
                            });
                        }
                    }
                }
                TypeReferenceNode::Slice { element_type } => stack.push(*element_type),
                TypeReferenceNode::Reference { referee, .. } => stack.push(*referee),
                TypeReferenceNode::Constrained { base_type, .. } => stack.push(*base_type),
                _ => {}
            }
        }
    };

    for &item_handle in &syntax.roots.items {
        let Item::Machine(machine) = syntax.items.item(item_handle) else {
            continue;
        };
        if !machine.type_parameters.is_empty() {
            continue;
        }
        let Some(machine_sym) = resolved.item_symbol(dense_index, item_handle) else {
            continue;
        };
        let enclosing_name = machine.name.as_str(syntax);
        for &state_handle in syntax.items.state_handles(machine.states) {
            let state = syntax.items.state(state_handle);
            for &param_handle in syntax.items.state_parameters(state.parameters) {
                let param = syntax.items.state_parameter(param_handle);
                collect_type_ref(enclosing_name, machine_sym.raw(), param.type_reference);
            }
            collect_type_ref(enclosing_name, machine_sym.raw(), state.return_type);
            for &stmt in syntax.items.statements(state.statements) {
                if let StatementNode::LocalData(local) = syntax.statements.statement(stmt) {
                    collect_type_ref(enclosing_name, machine_sym.raw(), local.type_reference);
                }
            }
        }
    }
    demands
}

fn find_demand_cycle(deps: &[Vec<usize>]) -> Option<Vec<usize>> {
    let n = deps.len();
    let mut state = vec![0u8; n];
    let mut path = Vec::new();

    fn dfs(
        node: usize,
        deps: &[Vec<usize>],
        state: &mut [u8],
        path: &mut Vec<usize>,
    ) -> Option<Vec<usize>> {
        state[node] = 1;
        path.push(node);
        for &next in &deps[node] {
            if state[next] == 1 {
                let start = path.iter().position(|&p| p == next).unwrap_or(0);
                return Some(path[start..].to_vec());
            }
            if state[next] == 0
                && let Some(cycle) = dfs(next, deps, state, path)
            {
                return Some(cycle);
            }
        }
        path.pop();
        state[node] = 2;
        None
    }

    for node in 0..n {
        if state[node] == 0
            && let Some(cycle) = dfs(node, deps, &mut state, &mut path)
        {
            return Some(cycle);
        }
    }
    None
}

fn order_and_check_demand_cycles(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    demands: &[CompileTimeDemand],
) -> Result<Vec<usize>, Vec<Diagnostic>> {
    use syntax_trees::expression::ExpressionNode;
    use syntax_trees::visit::{visit_expression_tree, visit_machine_expressions};

    let n = demands.len();
    let mut deps: Vec<Vec<usize>> = vec![Vec::new(); n];

    let const_demand_for_symbol = |sym: u32| -> Option<usize> {
        demands.iter().position(|d| {
            matches!(d.kind, CompileTimeDemandKind::Const { symbol_id, .. } if symbol_id == sym)
        })
    };

    for (idx, demand) in demands.iter().enumerate() {
        let mut visited_machines: Vec<u32> = Vec::new();
        let mut machine_queue: Vec<u32> = Vec::new();

        let record_expr = |expr: syntax_trees::expression::ExpressionHandle,
                           deps_row: &mut Vec<usize>,
                           queue: &mut Vec<u32>,
                           visited: &mut Vec<u32>| {
            match syntax.expressions.expression(expr) {
                ExpressionNode::Name { .. } => {
                    if let Some(sym) = resolved.expression_symbol(dense_index, expr)
                        && let Some(target) = const_demand_for_symbol(sym.raw())
                        && !deps_row.contains(&target)
                    {
                        deps_row.push(target);
                    }
                }
                ExpressionNode::Call(call) => {
                    let callee = call
                        .callee
                        .is_valid()
                        .then(|| resolved.expression_symbol(dense_index, call.callee))
                        .flatten()
                        .or_else(|| resolved.expression_symbol(dense_index, expr));
                    if let Some(sym) = callee {
                        let raw = sym.raw();
                        if !visited.contains(&raw) {
                            visited.push(raw);
                            queue.push(raw);
                        }
                    }
                }
                _ => {}
            }
        };

        visit_expression_tree(syntax, demand.root_expression, &mut |expr| {
            record_expr(
                expr,
                &mut deps[idx],
                &mut machine_queue,
                &mut visited_machines,
            );
        });

        while let Some(machine_sym) = machine_queue.pop() {
            for (other_idx, other) in demands.iter().enumerate() {
                if let CompileTimeDemandKind::TypeArgCall {
                    enclosing_machine_symbol,
                    ..
                } = other.kind
                    && enclosing_machine_symbol == machine_sym
                    && !deps[idx].contains(&other_idx)
                {
                    deps[idx].push(other_idx);
                }
            }
            if let Some(&item_handle) = syntax.roots.items.iter().find(|&&h| {
                resolved
                    .item_symbol(dense_index, h)
                    .is_some_and(|s| s.raw() == machine_sym)
            }) && let Item::Machine(machine) = syntax.items.item(item_handle)
            {
                visit_machine_expressions(syntax, machine, None, &|_| None, &mut |expr| {
                    record_expr(
                        expr,
                        &mut deps[idx],
                        &mut machine_queue,
                        &mut visited_machines,
                    );
                });
            }
        }
    }

    if let Some(mut cycle) = find_demand_cycle(&deps) {
        if let Some(pos) = cycle
            .iter()
            .position(|&i| matches!(demands[i].kind, CompileTimeDemandKind::TypeArgCall { .. }))
        {
            cycle.rotate_left(pos);
        }
        let (&first, rest) = cycle.split_first().expect("non-empty cycle");
        let first_desc = &demands[first].description;
        let message = if rest.is_empty() {
            format!("{first_desc} needs its own value, so its evaluation has no first step")
        } else {
            let mut text = format!("{first_desc} needs ");
            for &pos in rest {
                text.push_str(&demands[pos].description);
                text.push_str(", which needs ");
            }
            text.push_str(first_desc);
            text.push_str(": none of them can be evaluated first");
            text
        };
        let mut diagnostics = vec![
            Diagnostic::error(message)
                .with_source_span(demands[first].span)
                .with_refusal_kind(DriverRefusalKind::CompileTimeEvaluationCycle),
        ];
        for &pos in rest {
            diagnostics.push(
                Diagnostic::note(format!(
                    "{} is part of that circle",
                    demands[pos].description
                ))
                .with_source_span(demands[pos].span),
            );
        }
        return Err(diagnostics);
    }

    let mut order = Vec::with_capacity(n);
    let mut visited = vec![false; n];
    fn postorder(node: usize, deps: &[Vec<usize>], visited: &mut [bool], order: &mut Vec<usize>) {
        if visited[node] {
            return;
        }
        visited[node] = true;
        for &dep in &deps[node] {
            postorder(dep, deps, visited, order);
        }
        order.push(node);
    }
    for node in 0..n {
        postorder(node, &deps, &mut visited, &mut order);
    }
    Ok(order)
}

pub fn prepare_constants_from_side_tables_with_providers(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    typed: &TypedSideTable,
    prepared: &mut PreparedSideTable,
    provider_inputs: ConstantProviderInputs<'_>,
) -> Result<Vec<SideTableEvaluatedConstant>, Vec<Diagnostic>> {
    validate_constant_domain_issuance(syntax, dense_index, resolved)?;

    let mut demands = discover_type_arg_call_demands(syntax, dense_index, resolved, prepared);
    for &item_handle in &syntax.roots.items {
        let Item::Const(constant) = syntax.items.item(item_handle) else {
            continue;
        };
        let Some(symbol) = resolved.item_symbol(dense_index, item_handle) else {
            continue;
        };
        let symbol_id = symbol.raw();
        if prepared.symbol_const_value(symbol_id).is_some() {
            continue;
        }
        let name = constant.name.as_str(syntax).to_owned();
        demands.push(CompileTimeDemand {
            kind: CompileTimeDemandKind::Const {
                symbol_id,
                item_handle,
                name: name.clone(),
            },
            description: format!("constant `{name}`"),
            span: constant.name.source_span(),
            root_expression: constant.value(),
        });
    }

    let settlement_order = order_and_check_demand_cycles(syntax, dense_index, resolved, &demands)?;

    let mut settled_calls = false;
    let mut pending_values = false;
    for demand_index in settlement_order {
        let demand = &demands[demand_index];
        match &demand.kind {
            &CompileTimeDemandKind::TypeArgCall {
                expression_handle,
                expression_slot,
                callee_symbol,
                ..
            } => {
                if prepared.expression_const_value(expression_slot).is_some() {
                    continue;
                }
                let provider_plan = collect_constant_provider_plan(
                    &demand.description,
                    syntax,
                    dense_index,
                    resolved,
                    prepared,
                    expression_handle,
                    0,
                    provider_inputs,
                )?;
                let Some(callee_spec) = prepared.find_monomorphic_specialization(callee_symbol)
                else {
                    continue;
                };
                let (conformance_syms, provider_sels) = provider_plan.unwrap_or_default();
                let context = SideTableContext {
                    syntax,
                    dense_index,
                    resolved,
                    typed,
                    prepared,
                };
                let evaluated = match crate::compile_time_invocations::calls::side_table::execute_side_table_invocation_with_providers(
                    &context,
                    callee_spec,
                    &conformance_syms,
                    &provider_sels,
                ) {
                    Ok(value) => value,
                    Err(mut diagnostics) => {
                        for diagnostic in &mut diagnostics {
                            diagnostic.source_span = Some(demand.span);
                        }
                        return Err(diagnostics);
                    }
                };
                let value_id = crate::compile_time_invocations::build_time_value_to_prepared_const(
                    prepared, &evaluated,
                )
                .ok_or_else(|| {
                    vec![
                        Diagnostic::error(
                            "evaluated compile-time array extent has no side-table constant encoding",
                        )
                        .with_source_span(demand.span)
                        .with_refusal_kind(DriverRefusalKind::CompileTimeInvocationFailed),
                    ]
                })?;
                prepared.record_expression_const(expression_slot, value_id);
                settled_calls = true;
            }
            CompileTimeDemandKind::Const {
                symbol_id,
                item_handle,
                name,
            } => {
                let symbol_id = *symbol_id;
                let item_handle = *item_handle;
                if prepared.symbol_const_value(symbol_id).is_some() {
                    continue;
                }
                let Item::Const(constant) = syntax.items.item(item_handle) else {
                    continue;
                };
                // Boundary-trait provider constants evaluate to callable operation records
                // during provider selection rather than scalar/data `PreparedConstValue`s.
                if let Some(const_type_sym) =
                    resolved.type_symbol(dense_index, constant.declaration.type_reference)
                    && syntax.root_item_handles().iter().any(|&h| {
                        resolved.item_symbol(dense_index, h) == Some(const_type_sym)
                            && matches!(
                                syntax.root_item(h),
                                Item::Trait(trait_def) if trait_def.is_boundary
                            )
                    })
                {
                    continue;
                }
                let entry_specialization = prepared.initializer_callees(symbol_id).next();
                let provider_plan = collect_constant_provider_plan(
                    name,
                    syntax,
                    dense_index,
                    resolved,
                    prepared,
                    constant.value(),
                    symbol_id,
                    provider_inputs,
                )?;
                if let Some((provider_conformance_symbols, prepared_provider_selections)) =
                    provider_plan
                {
                    let context = SideTableContext {
                        syntax,
                        dense_index,
                        resolved,
                        typed,
                        prepared,
                    };
                    let evaluated = match crate::compile_time_invocations::calls::side_table::execute_initializer_with_providers(
                        &context,
                        entry_specialization,
                        item_handle,
                        &provider_conformance_symbols,
                        &prepared_provider_selections,
                    ) {
                        Ok(value) => value,
                        Err(mut diagnostics) => {
                            for diagnostic in &mut diagnostics {
                                diagnostic
                                    .source_span
                                    .get_or_insert(constant.name.source_span());
                                let context = match diagnostic.refusal_kind {
                                    Some(RefusalKind::Checking(
                                        CheckingRefusalKind::UnprovedCrashCoverage,
                                    )) => {
                                        "constant evaluation requires proof that no crash route can occur before execution: "
                                    }
                                    _ => "",
                                };
                                diagnostic
                                    .message
                                    .insert_str(0, &format!("constant `{name}` evaluation: {context}"));
                            }
                            return Err(diagnostics);
                        }
                    };
                    let value_id =
                        crate::compile_time_invocations::build_time_value_to_prepared_const(
                            prepared, &evaluated,
                        )
                        .ok_or_else(|| {
                            vec![
                                Diagnostic::error(
                                    "evaluated compile-time constant has no side-table constant encoding",
                                )
                                .with_refusal_kind(DriverRefusalKind::CompileTimeInvocationFailed),
                            ]
                        })?;
                    prepared.record_symbol_const(symbol_id, value_id);
                    prepared.set_const_eval_state(
                        symbol_id,
                        prepared_source::side_table::ConstEvalState::Evaluated,
                    );
                    settled_calls = true;
                    continue;
                }
                if entry_specialization.is_none()
                    && !matches!(
                        syntax.expressions.expression(constant.value()),
                        syntax_trees::expression::ExpressionNode::ArrayLiteral(_)
                            | syntax_trees::expression::ExpressionNode::StructLiteral(_)
                            | syntax_trees::expression::ExpressionNode::Cast(_)
                            | syntax_trees::expression::ExpressionNode::Call(_)
                    )
                {
                    pending_values = true;
                    continue;
                }
                let request = SideTableExecutionRequest::Initializer {
                    symbol_id,
                    item_handle,
                    entry_specialization,
                };
                if let Err(mut diagnostics) = settle_side_table_demands(
                    syntax,
                    dense_index,
                    resolved,
                    typed,
                    prepared,
                    &[request],
                ) {
                    for diagnostic in &mut diagnostics {
                        diagnostic
                            .source_span
                            .get_or_insert(constant.name.source_span());
                        let context = match diagnostic.refusal_kind {
                            Some(RefusalKind::Checking(
                                CheckingRefusalKind::UnprovedCrashCoverage,
                            )) => {
                                "constant evaluation requires proof that no crash route can occur before execution: "
                            }
                            _ => "",
                        };
                        diagnostic
                            .message
                            .insert_str(0, &format!("constant `{name}` evaluation: {context}"));
                    }
                    return Err(diagnostics);
                }
                settled_calls = true;
            }
        }
    }
    if settled_calls && pending_values {
        typed_trees_to_prepared_typed_trees::complete_dependent_constants(
            syntax,
            dense_index,
            resolved,
            typed,
            prepared,
        );
    }

    let context = SideTableContext {
        syntax,
        dense_index,
        resolved,
        typed,
        prepared,
    };
    evaluate_constants_from_side_tables(&context)
}

/// Resolves the concrete element count of a fixed-size array [`TypeId`] using
/// `TypedSideTable::type_pool` and `PreparedSideTable` without touching `TypedTrees`.
pub fn resolve_array_extent_from_side_tables(
    context: &SideTableContext<'_>,
    array_type: TypeId,
) -> Option<u64> {
    match context.typed.type_pool.array_extent(array_type) {
        FixedArrayExtent::Literal(length) => Some(length),
        FixedArrayExtent::ConstParameter { symbol_slot } => {
            match context.prepared.symbol_const_value(symbol_slot)? {
                PreparedConstValue::Uint(length) => Some(length),
                PreparedConstValue::Int(length) => u64::try_from(length).ok(),
                _ => None,
            }
        }
        FixedArrayExtent::Expression {
            expression_slot, ..
        } => {
            let value = context.prepared.expression_const_value(expression_slot)?;
            match value {
                PreparedConstValue::Uint(length) => Some(length),
                PreparedConstValue::Int(length) => u64::try_from(length).ok(),
                _ => None,
            }
        }
        FixedArrayExtent::Missing => None,
    }
}

/// Converts a compact [`PreparedConstValue`] into a [`BuildTimeValue`] when
/// representable as a scalar or text value.
pub fn prepared_const_to_build_time_value(
    prepared: &PreparedSideTable,
    value: PreparedConstValue,
) -> Option<BuildTimeValue> {
    match value {
        // `BuildTimeValue::Int` is an untyped 64-bit bit-carrier across the
        // build boundary, so `Uint` and `FloatBits` preserve their raw bits here.
        PreparedConstValue::Uint(unsigned_value) => {
            Some(BuildTimeValue::Int(unsigned_value as i64))
        }
        PreparedConstValue::Int(signed_value) => Some(BuildTimeValue::Int(signed_value)),
        PreparedConstValue::Bool(flag) => Some(BuildTimeValue::Bool(flag)),
        PreparedConstValue::FloatBits(bits) => Some(BuildTimeValue::Int(bits as i64)),
        PreparedConstValue::NullaryCase { symbol_id } => Some(BuildTimeValue::Case {
            variant: format!("symbol:{symbol_id}"),
            payload: Vec::new(),
        }),
        PreparedConstValue::EvaluatedRef { index } => {
            let project = |value| prepared_const_to_build_time_value(prepared, value);
            let fields = |entries: &[(String, PreparedConstValue)]| {
                entries
                    .iter()
                    .map(|(name, value)| Some((name.clone(), project(*value)?)))
                    .collect::<Option<Vec<_>>>()
            };
            match prepared.payload(index)? {
                PreparedPayload::Bytes(bytes) => Some(BuildTimeValue::Text(bytes.to_vec())),
                PreparedPayload::Record {
                    name,
                    fields: entries,
                    ..
                } => Some(BuildTimeValue::Struct {
                    type_name: name.clone(),
                    fields: fields(entries)?,
                }),
                PreparedPayload::Case {
                    variant,
                    fields: entries,
                } => Some(BuildTimeValue::Case {
                    variant: variant.clone(),
                    payload: fields(entries)?,
                }),
                PreparedPayload::Array(elements) => Some(BuildTimeValue::Array(
                    elements
                        .iter()
                        .copied()
                        .map(project)
                        .collect::<Option<_>>()?,
                )),
                PreparedPayload::Word(word) => Some(BuildTimeValue::Int(*word)),
                PreparedPayload::Signed(number) => {
                    Some(BuildTimeValue::Int(i64::try_from(*number).ok()?))
                }
                PreparedPayload::Unsigned(number) => {
                    Some(BuildTimeValue::Int(i64::try_from(*number).ok()?))
                }
                PreparedPayload::Receipt | PreparedPayload::DeferredLayout { .. } => None,
            }
        }
    }
}

fn canonical_const_encoding(
    prepared: &PreparedSideTable,
    value: PreparedConstValue,
) -> Option<String> {
    match value {
        PreparedConstValue::Uint(unsigned_value) => Some(format!("uint:{unsigned_value}")),
        PreparedConstValue::Int(signed_value) => Some(format!("int:{signed_value}")),
        PreparedConstValue::Bool(flag) => Some(format!("bool:{flag}")),
        PreparedConstValue::FloatBits(bits) => Some(format!("float_bits:{bits:016x}")),
        PreparedConstValue::NullaryCase { symbol_id } => Some(format!("case:{symbol_id}")),
        PreparedConstValue::EvaluatedRef { index } => prepared
            .receipt(index)
            .and_then(|evaluated| evaluated.encoding().map(str::to_owned)),
    }
}

fn type_is_unrestricted_const_carrier(context: &SideTableContext<'_>, type_id: TypeId) -> bool {
    let Some(row) = context.typed.type_pool.row(type_id) else {
        return false;
    };
    !matches!(row.kind, TypeKind::Reference | TypeKind::Slice)
}

type ConstantProviderPlan = (
    Vec<(u32, bool)>,
    Vec<prepared_typed_trees_to_lowered_program::side_table_lowering::PreparedProviderSelection>,
);

struct BoundaryMemberLookup {
    member_symbol: u32,
    trait_symbol: u32,
    trait_handle: syntax_trees::item::ItemHandle,
    trait_name: String,
    method_name: String,
}

fn collect_constant_provider_plan(
    constant_name: &str,
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    prepared: &PreparedSideTable,
    initializer_expression: syntax_trees::expression::ExpressionHandle,
    constant_symbol: u32,
    provider_inputs: ConstantProviderInputs<'_>,
) -> Result<Option<ConstantProviderPlan>, Vec<Diagnostic>> {
    use prepared_typed_trees_to_lowered_program::side_table_lowering::{
        DeclaredBoundaryMethod, PreparedProviderSelection,
    };
    use semantic_vocabulary::source_selections::CompositionMode;
    use syntax_trees::expression::ExpressionNode;
    use syntax_trees::item::ConformanceMember;
    use syntax_trees::visit::{visit_expression_tree, visit_machine_expressions};

    let mut boundary_members: Vec<BoundaryMemberLookup> = Vec::new();
    for &handle in &syntax.roots.items {
        let Item::Trait(definition) = syntax.items.item(handle) else {
            continue;
        };
        if !definition.is_boundary {
            continue;
        }
        let Some(trait_symbol) = resolved.item_symbol(dense_index, handle) else {
            continue;
        };
        let trait_name = definition.name.as_str(syntax).to_owned();
        for &sig_handle in syntax.items.state_signatures(definition.machines) {
            let Some(member_symbol) = resolved.boundary_member(sig_handle) else {
                continue;
            };
            let method_name = syntax
                .items
                .state_signature(sig_handle)
                .name
                .as_str(syntax)
                .to_owned();
            boundary_members.push(BoundaryMemberLookup {
                member_symbol: member_symbol.raw(),
                trait_symbol: trait_symbol.raw(),
                trait_handle: handle,
                trait_name: trait_name.clone(),
                method_name,
            });
        }
    }
    if boundary_members.is_empty() {
        return Ok(None);
    }
    boundary_members.sort_unstable_by_key(|row| row.member_symbol);

    let find_boundary_call = |expr: syntax_trees::expression::ExpressionHandle| -> Option<usize> {
        let ExpressionNode::Call(call) = syntax.expressions.expression(expr) else {
            return None;
        };
        let callee_symbol = resolved
            .expression_symbol(dense_index, expr)
            .or_else(|| {
                call.callee
                    .is_valid()
                    .then(|| resolved.expression_symbol(dense_index, call.callee))
                    .flatten()
            })?
            .raw();
        boundary_members
            .binary_search_by_key(&callee_symbol, |row| row.member_symbol)
            .ok()
    };

    let mut pending_indices: Vec<usize> = Vec::new();
    let mut visited_local_machines: Vec<u32> = Vec::new();
    let mut local_machine_queue: Vec<u32> = Vec::new();
    let inspect_expr = |expr: syntax_trees::expression::ExpressionHandle,
                        pending: &mut Vec<usize>,
                        visited: &mut Vec<u32>,
                        queue: &mut Vec<u32>| {
        if let Some(index) = find_boundary_call(expr) {
            if !pending.contains(&index) {
                pending.push(index);
            }
            return;
        }
        if let ExpressionNode::Call(call) = syntax.expressions.expression(expr) {
            let callee = call
                .callee
                .is_valid()
                .then(|| resolved.expression_symbol(dense_index, call.callee))
                .flatten()
                .or_else(|| resolved.expression_symbol(dense_index, expr));
            if let Some(sym) = callee {
                let raw = sym.raw();
                if !visited.contains(&raw) {
                    visited.push(raw);
                    queue.push(raw);
                }
            }
        }
    };
    visit_expression_tree(syntax, initializer_expression, &mut |expr| {
        inspect_expr(
            expr,
            &mut pending_indices,
            &mut visited_local_machines,
            &mut local_machine_queue,
        );
    });
    while let Some(machine_sym) = local_machine_queue.pop() {
        if let Some(&machine_handle) = syntax.roots.items.iter().find(|&&handle| {
            resolved
                .item_symbol(dense_index, handle)
                .is_some_and(|sym| sym.raw() == machine_sym)
        }) && let Item::Machine(machine) = syntax.items.item(machine_handle)
        {
            visit_machine_expressions(syntax, machine, None, &|_| None, &mut |expr| {
                inspect_expr(
                    expr,
                    &mut pending_indices,
                    &mut visited_local_machines,
                    &mut local_machine_queue,
                );
            });
        }
    }
    for spec_id in prepared.initializer_callees(constant_symbol) {
        let Some(spec) = prepared.specialization(spec_id) else {
            continue;
        };
        let Some(&machine_handle) = syntax.roots.items.iter().find(|&&handle| {
            resolved
                .item_symbol(dense_index, handle)
                .is_some_and(|sym| sym.raw() == spec.declaration_symbol_id)
        }) else {
            continue;
        };
        if let Item::Machine(machine) = syntax.items.item(machine_handle) {
            visit_machine_expressions(syntax, machine, None, &|_| None, &mut |expr| {
                if let Some(index) = find_boundary_call(expr)
                    && !pending_indices.contains(&index)
                {
                    pending_indices.push(index);
                }
            });
        }
    }
    if pending_indices.is_empty() {
        return Ok(None);
    }

    let mut effective_targets: Vec<&str> = provider_inputs.targets.to_vec();
    if effective_targets.is_empty() {
        for row in provider_inputs
            .explicit
            .iter()
            .chain(provider_inputs.defaults.iter())
        {
            if let Some(target) = row.target {
                let name = target.canonical_name();
                if !effective_targets.contains(&name) {
                    effective_targets.push(name);
                }
            }
        }
    }
    if effective_targets.is_empty() {
        effective_targets.push("portable");
    }
    let anchor_target = effective_targets[0];

    let mut provider_conformance_symbols: Vec<(u32, bool)> = Vec::new();
    let mut prepared_provider_selections: Vec<PreparedProviderSelection> = Vec::new();
    let mut visited_traits: Vec<u32> = Vec::new();
    let mut cursor = 0usize;

    while cursor < pending_indices.len() {
        let lookup = &boundary_members[pending_indices[cursor]];
        cursor += 1;
        if visited_traits.contains(&lookup.trait_symbol) {
            continue;
        }
        visited_traits.push(lookup.trait_symbol);

        let requirement = format!("{}::{}", lookup.trait_name, lookup.method_name);
        let select_for_target = |target_name: &str| {
            provider_inputs
                .explicit
                .iter()
                .chain(provider_inputs.defaults.iter())
                .find(|row| {
                    row.subject.symbol.raw() == lookup.trait_symbol
                        && row
                            .target
                            .is_none_or(|chosen| chosen.canonical_name() == target_name)
                })
        };

        let first = select_for_target(anchor_target);
        if let Some(row) = first
            && row.composition_mode == CompositionMode::Independent
        {
            return Err(vec![
                Diagnostic::error(format!(
                    "constant `{constant_name}` requires a checked implementation; provider `{}` on `{anchor_target}` requires separate component approval",
                    row.provider.path
                ))
                .with_refusal_kind(DriverRefusalKind::ConstantProviderInvalid),
            ]);
        }

        for &other_target in &effective_targets[1..] {
            let other = select_for_target(other_target);
            if let Some(row) = other
                && row.composition_mode == CompositionMode::Independent
            {
                return Err(vec![
                    Diagnostic::error(format!(
                        "constant `{constant_name}` requires a checked implementation; provider `{}` on `{other_target}` requires separate component approval",
                        row.provider.path
                    ))
                    .with_refusal_kind(DriverRefusalKind::ConstantProviderInvalid),
                ]);
            }
            let agrees = first
                .zip(other)
                .is_some_and(|(left, right)| left.provider.symbol == right.provider.symbol);
            if !agrees {
                return Err(vec![
                    Diagnostic::error(format!(
                        "constant `{constant_name}` requires one checked provider for `{requirement}`: `{anchor_target}` selects `{}` and `{other_target}` selects `{}`",
                        first.map_or("<no unique checked provider>", |row| row.provider.path.as_str()),
                        other.map_or("<no unique checked provider>", |row| row.provider.path.as_str()),
                    ))
                    .with_refusal_kind(DriverRefusalKind::ConstantProviderInvalid),
                ]);
            }
        }

        let Some(chosen) = first else {
            return Err(vec![
                Diagnostic::error(format!(
                    "constant `{constant_name}` requires a checked provider for `{requirement}`; `{anchor_target}` has no unique checked implementation"
                ))
                .with_refusal_kind(DriverRefusalKind::ConstantProviderInvalid),
            ]);
        };

        let conf_symbol = chosen.provider.symbol.raw();
        let Some(&conf_handle) = syntax.roots.items.iter().find(|&&handle| {
            resolved
                .item_symbol(dense_index, handle)
                .is_some_and(|sym| sym.raw() == conf_symbol)
        }) else {
            return Err(vec![
                Diagnostic::error(format!(
                    "constant `{constant_name}` requires a checked provider for `{requirement}`; `{anchor_target}` has no unique checked implementation"
                ))
                .with_refusal_kind(DriverRefusalKind::ConstantProviderInvalid),
            ]);
        };
        let Item::Conformance(conformance) = syntax.items.item(conf_handle) else {
            return Err(vec![
                Diagnostic::error(format!(
                    "constant `{constant_name}` requires a checked provider for `{requirement}`; `{anchor_target}` has no unique checked implementation"
                ))
                .with_refusal_kind(DriverRefusalKind::ConstantProviderInvalid),
            ]);
        };
        let Item::Trait(trait_def) = syntax.items.item(lookup.trait_handle) else {
            continue;
        };
        let methods = DeclaredBoundaryMethod::for_trait_with_parents(
            syntax,
            dense_index,
            resolved,
            chosen.subject.symbol,
            trait_def,
        )
        .map_err(|reason| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(DriverRefusalKind::ConstantProviderInvalid),
            ]
        })?;
        let provider_name = conformance
            .alias
            .as_ref()
            .map(|alias| alias.as_str(syntax))
            .unwrap_or(&chosen.provider.path)
            .to_owned();
        if !provider_conformance_symbols
            .iter()
            .any(|&(sym, _)| sym == conf_symbol)
        {
            provider_conformance_symbols.push((conf_symbol, true));
        }
        prepared_provider_selections.push(PreparedProviderSelection {
            composition_mode: chosen.composition_mode,
            target_name: anchor_target.to_owned(),
            schema_name: lookup.trait_name.clone(),
            schema_application: None,
            trait_symbol_id: lookup.trait_symbol,
            provider_name,
            provider_application: None,
            conformance_symbol_id: conf_symbol,
            subject_type_args: Vec::new(),
            subject_type_arg_domains: Vec::new(),
            provider_type_args: Vec::new(),
            provider_type_arg_refs: Vec::new(),
            package: None,
            custody: semantic_vocabulary::compiler_evaluation::DeclarationCustody::UnownedUser,
            selected: true,
            trait_is_toolchain: false,
            exported: false,
            methods,
            member_overrides: Vec::new(),
        });

        for member in syntax.items.conformance_members(conformance.members) {
            let ConformanceMember::Machine(machine) = member else {
                continue;
            };
            visit_machine_expressions(syntax, machine, None, &|_| None, &mut |expr| {
                if let Some(index) = find_boundary_call(expr)
                    && !pending_indices.contains(&index)
                {
                    pending_indices.push(index);
                }
            });
        }
    }

    Ok(Some((
        provider_conformance_symbols,
        prepared_provider_selections,
    )))
}
