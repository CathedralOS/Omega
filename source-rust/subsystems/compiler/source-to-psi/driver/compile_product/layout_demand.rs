use super::SideTableProviderSelection;

pub(super) fn collect_demanded_layout_storage_types_for_scope(
    typed: &symbol_resolved_trees_to_typed_trees::TypedSyntaxProgram,
    prepared: &prepared_source::side_table::PreparedSideTable,
    entry_specialization: Option<prepared_source::side_table::SpecId>,
    root_symbols: &[u32],
    scope_providers: &[SideTableProviderSelection],
    prepared_provider_selections: &[prepared_typed_trees_to_lowered_program::side_table_lowering::PreparedProviderSelection],
    scope_target: Option<&str>,
) -> Vec<crate::compile_time_invocations::DemandedLayoutStorage> {
    use crate::compile_time_invocations::DemandedLayoutStorage;
    use prepared_source::side_table::{PreparedCallTarget, SpecId};
    use syntax_trees::expression::{ExpressionHandle, ExpressionNode};
    use syntax_trees::item::{ConformanceMember, DataMember, Item, Machine};
    use syntax_trees::statement::{StatementHandle, StatementNode};
    use typed_trees::side_table::{TypeId, TypeKind};

    if typed.resolved.layout_storage_symbols.is_empty() {
        return Vec::new();
    }

    let spec_count = prepared.specs.len();
    let mut visited_specs = vec![false; spec_count];
    let mut spec_worklist: Vec<SpecId> = Vec::new();
    let mut visited_types = vec![false; typed.typed.type_pool.rows.len()];
    let mut type_worklist: Vec<TypeId> = Vec::new();
    let mut visited_data_symbols: Vec<u32> = Vec::new();
    let mut visited_symbols: Vec<u32> = Vec::new();
    let mut symbol_worklist: Vec<u32> = Vec::new();
    let mut demanded: Vec<DemandedLayoutStorage> = Vec::new();

    let enqueue_spec = |spec_id: SpecId, visited: &mut [bool], queue: &mut Vec<SpecId>| {
        let index = spec_id.raw().saturating_sub(1) as usize;
        if index < visited.len() && !visited[index] {
            visited[index] = true;
            queue.push(spec_id);
        }
    };
    let enqueue_type = |type_id: TypeId, visited: &mut [bool], queue: &mut Vec<TypeId>| {
        let index = type_id.raw().saturating_sub(1) as usize;
        if index < visited.len() && !visited[index] {
            visited[index] = true;
            queue.push(type_id);
        }
    };
    let enqueue_symbol = |symbol_raw: u32,
                          visited_syms: &mut Vec<u32>,
                          sym_queue: &mut Vec<u32>,
                          visited_specs: &mut [bool],
                          spec_worklist: &mut Vec<SpecId>| {
        if symbol_raw == 0 || visited_syms.contains(&symbol_raw) {
            return;
        }
        visited_syms.push(symbol_raw);
        sym_queue.push(symbol_raw);
        for (slot_index, spec) in prepared.specs.iter().enumerate() {
            if spec.declaration_symbol_id == symbol_raw {
                enqueue_spec(
                    SpecId::from_zero_based(slot_index),
                    visited_specs,
                    spec_worklist,
                );
            }
        }
    };

    // Resolve `(owner_trait_raw, method_name)` for both `boundary trait` members
    // (`resolved.boundary_members`) and ordinary trait methods (`resolved.trait_members`).
    let resolve_trait_member = |member_sym_raw: u32| -> Option<(u32, &str)> {
        for &item_handle in typed.ast.root_item_handles() {
            let Item::Trait(trait_def) = typed.ast.root_item(item_handle) else {
                continue;
            };
            let Some(owner_sym) = typed.resolved.item_symbol(&typed.dense_index, item_handle)
            else {
                continue;
            };
            for &sig_handle in typed.ast.items.state_signatures(trait_def.machines) {
                if typed
                    .resolved
                    .boundary_member(sig_handle)
                    .map(|sym| sym.raw())
                    == Some(member_sym_raw)
                {
                    return Some((
                        owner_sym.raw(),
                        typed
                            .ast
                            .items
                            .state_signature(sig_handle)
                            .name
                            .as_str(&typed.ast),
                    ));
                }
            }
        }
        let sym = symbol_resolved_trees::side_table::SymbolId::new(member_sym_raw)?;
        let (owner_sym, sig_index) = typed.resolved.trait_method(sym)?;
        for &item_handle in typed.ast.root_item_handles() {
            let Item::Trait(trait_def) = typed.ast.root_item(item_handle) else {
                continue;
            };
            if typed.resolved.item_symbol(&typed.dense_index, item_handle) != Some(owner_sym) {
                continue;
            }
            let sig_handle = *typed
                .ast
                .items
                .state_signatures(trait_def.machines)
                .get(sig_index as usize)?;
            return Some((
                owner_sym.raw(),
                typed
                    .ast
                    .items
                    .state_signature(sig_handle)
                    .name
                    .as_str(&typed.ast),
            ));
        }
        None
    };

    // Resolve active provider conformance symbols for a trait or trait-member symbol in this scope.
    let provider_conformances_for_symbol = |symbol_raw: u32| -> Vec<u32> {
        let owner_trait_raw = resolve_trait_member(symbol_raw).map(|(owner, _)| owner);
        let mut conformances = Vec::new();
        for choice in scope_providers {
            let subject_raw = choice.subject.symbol.raw();
            if subject_raw == symbol_raw || Some(subject_raw) == owner_trait_raw {
                let conf_raw = choice.provider.symbol.raw();
                if conf_raw != 0 && !conformances.contains(&conf_raw) {
                    conformances.push(conf_raw);
                }
            }
        }
        if conformances.is_empty() {
            for selection in prepared_provider_selections {
                if !selection.selected {
                    continue;
                }
                if let Some(target_name) = scope_target
                    && !selection.target_name.is_empty()
                    && selection.target_name != target_name
                {
                    continue;
                }
                if selection.trait_symbol_id == symbol_raw
                    || Some(selection.trait_symbol_id) == owner_trait_raw
                {
                    let conf_raw = selection.conformance_symbol_id;
                    if conf_raw != 0 && !conformances.contains(&conf_raw) {
                        conformances.push(conf_raw);
                    }
                }
            }
        }
        conformances
    };

    let extract_call_const_u64_args =
        |call: &syntax_trees::expression::TableCallExpression| -> Vec<(usize, u64)> {
            let static_args: &[syntax_trees::expression::StaticMachineArgument] =
                if !call.machine_arguments.is_empty() {
                    &call.machine_arguments
                } else if call.callee.is_valid()
                    && let ExpressionNode::Name {
                        application: Some(app),
                        ..
                    } = typed.ast.expressions.expression(call.callee)
                {
                    &app.arguments
                } else {
                    &[]
                };
            let mut const_args = Vec::new();
            for (idx, arg) in static_args.iter().enumerate() {
                if let Some(lit) = &arg.const_literal {
                    if let Some(val) = lit.value_u64() {
                        const_args.push((idx, val));
                    }
                } else if arg.type_reference.is_valid()
                    && let syntax_trees::types::TypeReferenceNode::ConstExpression(expr_handle) =
                        *typed.ast.type_references.type_reference(arg.type_reference)
                {
                    if let ExpressionNode::Integer(lit) =
                        typed.ast.expressions.expression(expr_handle)
                    {
                        if let Some(val) = lit.value_u64() {
                            const_args.push((idx, val));
                        }
                    } else if let Some(slot) = typed.dense_index.expression_slot(expr_handle)
                        && let Some(prepared_source::side_table::PreparedConstValue::Uint(val)) =
                            prepared.expression_const_value(slot)
                    {
                        const_args.push((idx, val));
                    }
                }
            }
            const_args
        };

    let collect_machine_const_override_layouts =
        |machine: &Machine,
         const_args: &[(usize, u64)],
         demanded: &mut Vec<DemandedLayoutStorage>| {
            let member_tparams = typed.ast.items.type_parameters(machine.type_parameters);
            let mut param_sym_to_val: Vec<(u32, u64)> = Vec::new();
            for &(arg_idx, val) in const_args {
                if let Some(tp) = member_tparams.get(arg_idx)
                    && let Some(tp_sym) = typed.resolved.parameter_symbol(tp.name.source_span())
                {
                    param_sym_to_val.push((tp_sym.raw(), val));
                }
            }
            let mut inspect_ty = |ty: TypeId| {
                let Some(row) = typed.typed.type_pool.row(ty) else {
                    return;
                };
                if row.kind != TypeKind::GenericInstance
                    || !typed
                        .resolved
                        .layout_storage_symbols
                        .iter()
                        .any(|sym| sym.raw() == row.data_first)
                {
                    return;
                }
                let &[_, policy_raw] = typed
                    .typed
                    .type_pool
                    .arguments_slice(row.data_second, row.data_third)
                else {
                    return;
                };
                let Some(policy_ty) = TypeId::new(policy_raw) else {
                    return;
                };
                let Some(policy_row) = typed.typed.type_pool.row(policy_ty) else {
                    return;
                };
                if policy_row.kind != TypeKind::GenericInstance {
                    return;
                }
                let policy_args = typed
                    .typed
                    .type_pool
                    .arguments_slice(policy_row.data_second, policy_row.data_third);
                let mut overrides = Vec::new();
                for (p_idx, &p_raw) in policy_args.iter().enumerate() {
                    if let Some(p_ty) = TypeId::new(p_raw)
                        && let Some(p_row) = typed.typed.type_pool.row(p_ty)
                        && matches!(p_row.kind, TypeKind::GenericParam | TypeKind::Data)
                    {
                        if let Some(&(_, val)) = param_sym_to_val
                            .iter()
                            .find(|&&(sym_raw, _)| sym_raw == p_row.data_first)
                        {
                            overrides.push((p_idx, val));
                        } else if p_row.kind == TypeKind::GenericParam
                            && let Some(&(_, val)) = const_args
                                .iter()
                                .find(|&&(arg_idx, _)| arg_idx == p_row.data_second as usize)
                        {
                            overrides.push((p_idx, val));
                        }
                    }
                }
                if !overrides.is_empty() {
                    let item = DemandedLayoutStorage {
                        layout_type_id: ty,
                        policy_const_overrides: overrides,
                    };
                    if !demanded.contains(&item) {
                        demanded.push(item);
                    }
                }
            };
            for &state_handle in typed.ast.items.state_handles(machine.states) {
                let state = typed.ast.items.state(state_handle);
                for &param_handle in typed.ast.items.state_parameters(state.parameters) {
                    let param = typed.ast.items.state_parameter(param_handle);
                    if let Some(slot) = typed.dense_index.type_reference_slot(param.type_reference)
                        && let Some(ty) = typed.typed.type_reference_type(slot)
                    {
                        inspect_ty(ty);
                    }
                }
                if state.return_type.is_valid()
                    && let Some(slot) = typed.dense_index.type_reference_slot(state.return_type)
                    && let Some(ty) = typed.typed.type_reference_type(slot)
                {
                    inspect_ty(ty);
                }
                for &stmt_handle in typed.ast.items.statements(state.statements) {
                    if let StatementNode::LocalData(local) =
                        typed.ast.statements.statement(stmt_handle)
                        && local.type_reference.is_valid()
                        && let Some(slot) =
                            typed.dense_index.type_reference_slot(local.type_reference)
                        && let Some(ty) = typed.typed.type_reference_type(slot)
                    {
                        inspect_ty(ty);
                    }
                }
            }
        };

    let collect_generic_provider_call_layouts =
        |expr_handle: ExpressionHandle, demanded: &mut Vec<DemandedLayoutStorage>| {
            let ExpressionNode::Call(call) = typed.ast.expressions.expression(expr_handle) else {
                return;
            };

            let const_args = extract_call_const_u64_args(call);
            if const_args.is_empty() {
                return;
            }
            let Some(callee_sym) = typed
                .resolved
                .expression_symbol(&typed.dense_index, expr_handle)
                .or_else(|| {
                    call.callee
                        .is_valid()
                        .then(|| {
                            typed
                                .resolved
                                .expression_symbol(&typed.dense_index, call.callee)
                        })
                        .flatten()
                })
            else {
                return;
            };
            let callee_sym_raw = callee_sym.raw();
            if let Some((_, method_name)) = resolve_trait_member(callee_sym_raw) {
                for conf_raw in provider_conformances_for_symbol(callee_sym_raw) {
                    for &item_handle in typed.ast.root_item_handles() {
                        let Item::Conformance(conformance) = typed.ast.root_item(item_handle)
                        else {
                            continue;
                        };
                        if typed
                            .resolved
                            .item_symbol(&typed.dense_index, item_handle)
                            .map(|sym| sym.raw())
                            != Some(conf_raw)
                        {
                            continue;
                        }
                        for member in typed.ast.items.conformance_members(conformance.members) {
                            let (ConformanceMember::Machine(machine)
                            | ConformanceMember::TraitDefault { machine, .. }
                            | ConformanceMember::Synthesized(machine)) = member
                            else {
                                continue;
                            };
                            if machine.name.as_str(&typed.ast) == method_name {
                                collect_machine_const_override_layouts(
                                    machine,
                                    &const_args,
                                    demanded,
                                );
                            }
                        }
                    }
                }
            } else {
                // Direct call to a generic machine or conformance member.
                for &item_handle in typed.ast.root_item_handles() {
                    match typed.ast.root_item(item_handle) {
                        Item::Machine(machine)
                            if typed
                                .resolved
                                .item_symbol(&typed.dense_index, item_handle)
                                .map(|sym| sym.raw())
                                == Some(callee_sym_raw) =>
                        {
                            collect_machine_const_override_layouts(machine, &const_args, demanded);
                            break;
                        }
                        Item::Conformance(conformance) => {
                            let Some(conf_sym) = typed
                                .resolved
                                .item_symbol(&typed.dense_index, item_handle)
                                .map(|sym| sym.raw())
                            else {
                                continue;
                            };
                            for (ordinal, member) in typed
                                .ast
                                .items
                                .conformance_members(conformance.members)
                                .iter()
                                .enumerate()
                            {
                                if typed
                                    .resolved
                                    .conformance_member_symbol(conf_sym, ordinal)
                                    .map(|sym| sym.raw())
                                    == Some(callee_sym_raw)
                                    && let ConformanceMember::Machine(machine)
                                    | ConformanceMember::TraitDefault { machine, .. }
                                    | ConformanceMember::Synthesized(machine) = member
                                {
                                    collect_machine_const_override_layouts(
                                        machine,
                                        &const_args,
                                        demanded,
                                    );
                                    break;
                                }
                            }
                        }
                        Item::Use(_)
                        | Item::Measure(_)
                        | Item::Package(_)
                        | Item::Data(_)
                        | Item::TypeAlias(_)
                        | Item::Const(_)
                        | Item::Trait(_)
                        | Item::Domain(_)
                        | Item::Capability(_)
                        | Item::Machine(_) => {}
                    }
                }
            }
        };

    // Walk all AST statements & expressions of a reachable machine so monomorphic
    // machines (whose PreparedSideTable specs have `body_expression_count == 0`)
    // and alternate-target provider defaults still contribute their full layout demand.
    let visit_machine_ast =
        |machine: &Machine,
         visited_syms: &mut Vec<u32>,
         sym_queue: &mut Vec<u32>,
         visited_specs: &mut [bool],
         spec_worklist: &mut Vec<SpecId>,
         visited_types: &mut [bool],
         type_worklist: &mut Vec<TypeId>,
         demanded: &mut Vec<DemandedLayoutStorage>| {
            let mut machine_stack: Vec<&Machine> = vec![machine];
            let mut stmt_stack: Vec<StatementHandle> = Vec::new();
            let mut expr_stack: Vec<ExpressionHandle> = Vec::new();

            while let Some(cur_machine) = machine_stack.pop() {
                for &state_handle in typed.ast.items.state_handles(cur_machine.states) {
                    let state = typed.ast.items.state(state_handle);
                    for &param_handle in typed.ast.items.state_parameters(state.parameters) {
                        let param = typed.ast.items.state_parameter(param_handle);
                        if let Some(slot) =
                            typed.dense_index.type_reference_slot(param.type_reference)
                            && let Some(ty) = typed.typed.type_reference_type(slot)
                        {
                            enqueue_type(ty, visited_types, type_worklist);
                        }
                    }
                    if state.return_type.is_valid()
                        && let Some(slot) = typed.dense_index.type_reference_slot(state.return_type)
                        && let Some(ty) = typed.typed.type_reference_type(slot)
                    {
                        enqueue_type(ty, visited_types, type_worklist);
                    }
                    for &stmt_handle in typed.ast.items.statements(state.statements) {
                        stmt_stack.push(stmt_handle);
                    }
                }
                for nested_handle in cur_machine.nested_machines.handles() {
                    if let Item::Machine(nested) = typed.ast.items.item(nested_handle) {
                        machine_stack.push(nested);
                    }
                }
            }

            while !stmt_stack.is_empty() || !expr_stack.is_empty() {
                while let Some(stmt_handle) = stmt_stack.pop() {
                    match typed.ast.statements.statement(stmt_handle) {
                        StatementNode::LocalData(local) => {
                            if local.type_reference.is_valid()
                                && let Some(slot) =
                                    typed.dense_index.type_reference_slot(local.type_reference)
                                && let Some(ty) = typed.typed.type_reference_type(slot)
                            {
                                enqueue_type(ty, visited_types, type_worklist);
                            }
                            if local.initial_value.is_valid() {
                                expr_stack.push(local.initial_value);
                            }
                        }
                        StatementNode::Assignment(assign) => {
                            if assign.target.is_valid() {
                                expr_stack.push(assign.target);
                            }
                            if assign.value.is_valid() {
                                expr_stack.push(assign.value);
                            }
                        }
                        StatementNode::Call(call_stmt) => {
                            if call_stmt.expression.is_valid() {
                                expr_stack.push(call_stmt.expression);
                            }
                        }
                        StatementNode::Expression(expr) => {
                            if expr.is_valid() {
                                expr_stack.push(*expr);
                            }
                        }
                        StatementNode::ProofOutputBindingStatement(binding) => {
                            if binding.call.is_valid() {
                                expr_stack.push(binding.call);
                            }
                        }
                        StatementNode::Dispatch(dispatch_handle) => {
                            let dispatch = typed.ast.statements.dispatch(*dispatch_handle);
                            dispatch.visit_operands(&typed.ast, |expr| {
                                if expr.is_valid() {
                                    expr_stack.push(expr);
                                }
                            });
                        }
                        StatementNode::Transition(transition) => {
                            for pat in typed
                                .ast
                                .statements
                                .transition_patterns(transition.patterns)
                            {
                                if pat.subject.is_valid() {
                                    expr_stack.push(pat.subject);
                                }
                            }
                            if let syntax_trees::statement::TransitionGuardNode::When(guard) =
                                transition.guard
                                && guard.is_valid()
                            {
                                expr_stack.push(guard);
                            }
                            if let Some(expr) = typed
                                .ast
                                .statements
                                .transition_target(transition.target)
                                .expression()
                                && expr.is_valid()
                            {
                                expr_stack.push(expr);
                            }
                        }
                        StatementNode::Assembly(_)
                        | StatementNode::RootBinding(_)
                        | StatementNode::AssemblyFact(_)
                        | StatementNode::AuthoredAssembly(_) => {}
                    }
                }
                while let Some(expr_handle) = expr_stack.pop() {
                    if !expr_handle.is_valid() {
                        continue;
                    }
                    if let Some(expr_slot) = typed.dense_index.expression_slot(expr_handle) {
                        if let Some(ty) = typed.typed.expression_type(expr_slot) {
                            enqueue_type(ty, visited_types, type_worklist);
                        }
                        if let Some(sym_raw) =
                            typed.resolved.expr_syms.get_raw_slot(expr_slot as usize)
                        {
                            enqueue_symbol(
                                sym_raw,
                                visited_syms,
                                sym_queue,
                                visited_specs,
                                spec_worklist,
                            );
                            for conf_raw in provider_conformances_for_symbol(sym_raw) {
                                enqueue_symbol(
                                    conf_raw,
                                    visited_syms,
                                    sym_queue,
                                    visited_specs,
                                    spec_worklist,
                                );
                            }
                        }
                    }
                    match typed.ast.expressions.expression(expr_handle) {
                        ExpressionNode::Call(call) => {
                            collect_generic_provider_call_layouts(expr_handle, demanded);
                            if call.callee.is_valid() {
                                expr_stack.push(call.callee);
                            }
                            if call.receiver.is_valid() {
                                expr_stack.push(call.receiver);
                            }
                            for &arg in typed.ast.expressions.expression_handles(call.arguments) {
                                expr_stack.push(arg);
                            }
                        }
                        ExpressionNode::Block(block) => {
                            for &stmt in typed.ast.statements.block_statements(block.statements) {
                                stmt_stack.push(stmt);
                            }
                            if block.tail.is_valid() {
                                expr_stack.push(block.tail);
                            }
                        }
                        ExpressionNode::Match(match_expr) => {
                            for &cap_handle in typed
                                .ast
                                .expressions
                                .match_capture_handles(match_expr.subjects)
                            {
                                let cap = typed.ast.expressions.match_subject(cap_handle);
                                if cap.subject.is_valid() {
                                    expr_stack.push(cap.subject);
                                }
                            }
                            for arm in typed.ast.expressions.match_arms(match_expr.arms) {
                                if arm.guard.is_valid() {
                                    expr_stack.push(arm.guard);
                                }
                                if arm.value.is_valid() {
                                    expr_stack.push(arm.value);
                                }
                            }
                        }
                        ExpressionNode::Binary(bin) => {
                            expr_stack.push(bin.left);
                            expr_stack.push(bin.right);
                        }
                        ExpressionNode::Unary(un) => expr_stack.push(un.operand),
                        ExpressionNode::Cast(cast) => {
                            expr_stack.push(cast.value);
                            if cast.target_type.is_valid()
                                && let Some(slot) =
                                    typed.dense_index.type_reference_slot(cast.target_type)
                                && let Some(ty) = typed.typed.type_reference_type(slot)
                            {
                                enqueue_type(ty, visited_types, type_worklist);
                            }
                        }
                        ExpressionNode::Indexed(idx) => {
                            expr_stack.push(idx.collection);
                            expr_stack.push(idx.index);
                        }
                        ExpressionNode::Member(mem) => expr_stack.push(mem.receiver),
                        ExpressionNode::Borrow(borrow) => expr_stack.push(borrow.target),
                        ExpressionNode::ArrayLiteral(span) => {
                            for &elem in typed.ast.expressions.expression_handles(*span) {
                                expr_stack.push(elem);
                            }
                        }
                        ExpressionNode::StructLiteral(lit) => {
                            for field in typed.ast.expressions.struct_fields(lit.fields) {
                                expr_stack.push(field.value);
                            }
                        }
                        ExpressionNode::Range(range) => {
                            expr_stack.push(range.start);
                            expr_stack.push(range.end);
                        }
                        ExpressionNode::Membership(mem) => expr_stack.push(mem.value),
                        ExpressionNode::Atomic(atomic) => {
                            expr_stack.push(atomic.value);
                            expr_stack.push(atomic.result);
                        }
                        ExpressionNode::RequirementBinding(rb) => expr_stack.push(rb.machine),
                        ExpressionNode::TypeExpression(tref) | ExpressionNode::ZeroValue(tref) => {
                            if tref.is_valid()
                                && let Some(slot) = typed.dense_index.type_reference_slot(*tref)
                                && let Some(ty) = typed.typed.type_reference_type(slot)
                            {
                                enqueue_type(ty, visited_types, type_worklist);
                            }
                        }
                        ExpressionNode::Name { .. }
                        | ExpressionNode::SavedSubject(_)
                        | ExpressionNode::Boolean(_)
                        | ExpressionNode::Float(_)
                        | ExpressionNode::UndeterminedNaN(_)
                        | ExpressionNode::Integer(_)
                        | ExpressionNode::String(_) => {}
                    }
                }
            }
        };

    if let Some(entry_spec) = entry_specialization {
        enqueue_spec(entry_spec, &mut visited_specs, &mut spec_worklist);
        if let Some(entry_row) = prepared.specialization(entry_spec) {
            enqueue_symbol(
                entry_row.declaration_symbol_id,
                &mut visited_symbols,
                &mut symbol_worklist,
                &mut visited_specs,
                &mut spec_worklist,
            );
        }
    }
    for &symbol_raw in root_symbols {
        enqueue_symbol(
            symbol_raw,
            &mut visited_symbols,
            &mut symbol_worklist,
            &mut visited_specs,
            &mut spec_worklist,
        );
    }

    // Build flat lookup from spec index -> closed_calls indices for O(1) traversal.
    let mut spec_call_counts = vec![0usize; spec_count];
    for entry in &prepared.closed_calls {
        let index = entry.caller_spec.raw().saturating_sub(1) as usize;
        if index < spec_count {
            spec_call_counts[index] += 1;
        }
    }
    let mut spec_call_offsets = vec![0usize; spec_count + 1];
    for index in 0..spec_count {
        spec_call_offsets[index + 1] = spec_call_offsets[index] + spec_call_counts[index];
    }
    let mut spec_call_targets = vec![PreparedCallTarget::Missing; prepared.closed_calls.len()];
    let mut spec_call_cursors = spec_call_offsets[..spec_count].to_vec();
    for entry in &prepared.closed_calls {
        let index = entry.caller_spec.raw().saturating_sub(1) as usize;
        if index < spec_count {
            let cursor = spec_call_cursors[index];
            spec_call_targets[cursor] = entry.target;
            spec_call_cursors[index] = cursor + 1;
        }
    }

    while !spec_worklist.is_empty() || !symbol_worklist.is_empty() {
        while let Some(symbol_raw) = symbol_worklist.pop() {
            for &item_handle in typed.ast.root_item_handles() {
                match typed.ast.root_item(item_handle) {
                    Item::Machine(machine)
                        if typed
                            .resolved
                            .item_symbol(&typed.dense_index, item_handle)
                            .map(|sym| sym.raw())
                            == Some(symbol_raw) =>
                    {
                        visit_machine_ast(
                            machine,
                            &mut visited_symbols,
                            &mut symbol_worklist,
                            &mut visited_specs,
                            &mut spec_worklist,
                            &mut visited_types,
                            &mut type_worklist,
                            &mut demanded,
                        );
                        break;
                    }
                    Item::Conformance(conformance) => {
                        let Some(conf_sym) = typed
                            .resolved
                            .item_symbol(&typed.dense_index, item_handle)
                            .map(|sym| sym.raw())
                        else {
                            continue;
                        };
                        if conf_sym == symbol_raw {
                            for (ordinal, member) in typed
                                .ast
                                .items
                                .conformance_members(conformance.members)
                                .iter()
                                .enumerate()
                            {
                                if let ConformanceMember::Machine(machine)
                                | ConformanceMember::TraitDefault { machine, .. }
                                | ConformanceMember::Synthesized(machine) = member
                                {
                                    visit_machine_ast(
                                        machine,
                                        &mut visited_symbols,
                                        &mut symbol_worklist,
                                        &mut visited_specs,
                                        &mut spec_worklist,
                                        &mut visited_types,
                                        &mut type_worklist,
                                        &mut demanded,
                                    );
                                }
                                if let Some(member_sym) =
                                    typed.resolved.conformance_member_symbol(conf_sym, ordinal)
                                {
                                    enqueue_symbol(
                                        member_sym.raw(),
                                        &mut visited_symbols,
                                        &mut symbol_worklist,
                                        &mut visited_specs,
                                        &mut spec_worklist,
                                    );
                                }
                            }
                            break;
                        }
                        for (ordinal, member) in typed
                            .ast
                            .items
                            .conformance_members(conformance.members)
                            .iter()
                            .enumerate()
                        {
                            if typed
                                .resolved
                                .conformance_member_symbol(conf_sym, ordinal)
                                .map(|sym| sym.raw())
                                == Some(symbol_raw)
                                && let ConformanceMember::Machine(machine)
                                | ConformanceMember::TraitDefault { machine, .. }
                                | ConformanceMember::Synthesized(machine) = member
                            {
                                visit_machine_ast(
                                    machine,
                                    &mut visited_symbols,
                                    &mut symbol_worklist,
                                    &mut visited_specs,
                                    &mut spec_worklist,
                                    &mut visited_types,
                                    &mut type_worklist,
                                    &mut demanded,
                                );
                                break;
                            }
                        }
                    }
                    Item::Const(const_def)
                        if typed
                            .resolved
                            .item_symbol(&typed.dense_index, item_handle)
                            .map(|sym| sym.raw())
                            == Some(symbol_raw) =>
                    {
                        if const_def.type_reference.is_valid()
                            && let Some(slot) = typed
                                .dense_index
                                .type_reference_slot(const_def.type_reference)
                            && let Some(ty) = typed.typed.type_reference_type(slot)
                        {
                            enqueue_type(ty, &mut visited_types, &mut type_worklist);
                        }
                        let init = const_def.value();
                        if init.is_valid()
                            && let Some(init_sym) =
                                typed.resolved.expression_symbol(&typed.dense_index, init)
                        {
                            enqueue_symbol(
                                init_sym.raw(),
                                &mut visited_symbols,
                                &mut symbol_worklist,
                                &mut visited_specs,
                                &mut spec_worklist,
                            );
                        }
                        break;
                    }
                    Item::Use(_)
                    | Item::Measure(_)
                    | Item::Package(_)
                    | Item::Data(_)
                    | Item::TypeAlias(_)
                    | Item::Trait(_)
                    | Item::Domain(_)
                    | Item::Capability(_)
                    | Item::Machine(_)
                    | Item::Const(_) => {}
                }
            }
        }

        while let Some(spec_id) = spec_worklist.pop() {
            let spec_index = spec_id.raw().saturating_sub(1) as usize;
            let entry = prepared.specs[spec_index];
            enqueue_symbol(
                entry.declaration_symbol_id,
                &mut visited_symbols,
                &mut symbol_worklist,
                &mut visited_specs,
                &mut spec_worklist,
            );

            let arg_start = entry.type_args.offset as usize;
            let arg_end = arg_start + entry.type_args.length as usize;
            for &raw_type in &prepared.spec_type_args[arg_start..arg_end] {
                if let Some(type_id) = TypeId::new(raw_type) {
                    enqueue_type(type_id, &mut visited_types, &mut type_worklist);
                }
            }

            let type_start = entry.specialized_types.offset as usize;
            let type_end = type_start + entry.specialized_types.length as usize;
            for &raw_type in &prepared.spec_expr_types[type_start..type_end] {
                if let Some(type_id) = TypeId::new(raw_type) {
                    enqueue_type(type_id, &mut visited_types, &mut type_worklist);
                }
            }

            let sym_start = entry.specialized_symbols.offset as usize;
            let sym_end = sym_start + entry.specialized_symbols.length as usize;
            for &symbol_raw in &prepared.spec_expr_symbols[sym_start..sym_end] {
                if symbol_raw != 0 {
                    enqueue_symbol(
                        symbol_raw,
                        &mut visited_symbols,
                        &mut symbol_worklist,
                        &mut visited_specs,
                        &mut spec_worklist,
                    );
                    for conf_raw in provider_conformances_for_symbol(symbol_raw) {
                        enqueue_symbol(
                            conf_raw,
                            &mut visited_symbols,
                            &mut symbol_worklist,
                            &mut visited_specs,
                            &mut spec_worklist,
                        );
                    }
                }
            }

            let expr_base = entry.body_expression_base;
            let expr_end = expr_base.saturating_add(entry.body_expression_count);
            for expr_slot in expr_base..expr_end {
                if let Some(type_id) = typed.typed.expression_type(expr_slot) {
                    enqueue_type(type_id, &mut visited_types, &mut type_worklist);
                }
                if let Some(symbol_raw) = typed.resolved.expr_syms.get_raw_slot(expr_slot as usize)
                {
                    enqueue_symbol(
                        symbol_raw,
                        &mut visited_symbols,
                        &mut symbol_worklist,
                        &mut visited_specs,
                        &mut spec_worklist,
                    );
                    for conf_raw in provider_conformances_for_symbol(symbol_raw) {
                        enqueue_symbol(
                            conf_raw,
                            &mut visited_symbols,
                            &mut symbol_worklist,
                            &mut visited_specs,
                            &mut spec_worklist,
                        );
                    }
                }
                if let Some(handle) = typed.dense_index.expressions.handle_at(expr_slot as usize) {
                    collect_generic_provider_call_layouts(handle, &mut demanded);
                }
            }

            let call_start = spec_call_offsets[spec_index];
            let call_end = spec_call_offsets[spec_index + 1];
            for &target in &spec_call_targets[call_start..call_end] {
                match target {
                    PreparedCallTarget::Machine { spec_id: callee } => {
                        enqueue_spec(callee, &mut visited_specs, &mut spec_worklist);
                    }
                    PreparedCallTarget::Provider { binding_index } => {
                        if let Some(binding) =
                            prepared.provider_bindings.get(binding_index as usize)
                        {
                            enqueue_symbol(
                                binding.provider_symbol_id,
                                &mut visited_symbols,
                                &mut symbol_worklist,
                                &mut visited_specs,
                                &mut spec_worklist,
                            );
                            for conf_raw in
                                provider_conformances_for_symbol(binding.requirement_symbol_id)
                            {
                                enqueue_symbol(
                                    conf_raw,
                                    &mut visited_symbols,
                                    &mut symbol_worklist,
                                    &mut visited_specs,
                                    &mut spec_worklist,
                                );
                            }
                        }
                    }
                    PreparedCallTarget::Boundary { .. }
                    | PreparedCallTarget::Selection { .. }
                    | PreparedCallTarget::Missing => {}
                }
            }
        }
    }

    let enqueue_data_members = |data_sym: u32,
                                visited_data: &mut Vec<u32>,
                                visited_types: &mut [bool],
                                type_worklist: &mut Vec<TypeId>| {
        if visited_data.contains(&data_sym) {
            return;
        }
        visited_data.push(data_sym);
        for &item_handle in typed.ast.root_item_handles() {
            if typed
                .resolved
                .item_symbol(&typed.dense_index, item_handle)
                .map(|sym| sym.raw())
                != Some(data_sym)
            {
                continue;
            }
            match typed.ast.root_item(item_handle) {
                Item::Data(data) => {
                    for member in typed.ast.items.data_members(data.members) {
                        match member {
                            DataMember::Field(field) => {
                                if let Some(slot) =
                                    typed.dense_index.type_reference_slot(field.type_reference)
                                    && let Some(field_ty) = typed.typed.type_reference_type(slot)
                                {
                                    enqueue_type(field_ty, visited_types, type_worklist);
                                }
                            }
                            DataMember::Variant(variant) => {
                                for field in typed.ast.items.data_payload_fields(variant.payload) {
                                    if let Some(slot) =
                                        typed.dense_index.type_reference_slot(field.type_reference)
                                        && let Some(field_ty) =
                                            typed.typed.type_reference_type(slot)
                                    {
                                        enqueue_type(field_ty, visited_types, type_worklist);
                                    }
                                }
                            }
                            DataMember::Retired(_) => {}
                        }
                    }
                }
                Item::TypeAlias(alias) => {
                    if let Some(slot) = typed.dense_index.type_reference_slot(alias.expansion)
                        && let Some(target_ty) = typed.typed.type_reference_type(slot)
                    {
                        enqueue_type(target_ty, visited_types, type_worklist);
                    }
                }
                Item::Use(_)
                | Item::Measure(_)
                | Item::Package(_)
                | Item::Machine(_)
                | Item::Const(_)
                | Item::Trait(_)
                | Item::Conformance(_)
                | Item::Domain(_)
                | Item::Capability(_) => {}
            }
            break;
        }
    };

    while let Some(type_id) = type_worklist.pop() {
        let Some(row) = typed.typed.type_pool.row(type_id) else {
            continue;
        };
        match row.kind {
            TypeKind::Reference | TypeKind::Slice | TypeKind::Array => {
                if let Some(inner) = TypeId::new(row.data_first) {
                    enqueue_type(inner, &mut visited_types, &mut type_worklist);
                }
            }
            TypeKind::Tuple => {
                for &arg in typed
                    .typed
                    .type_pool
                    .arguments_slice(row.data_first, row.data_second)
                {
                    if let Some(arg_type) = TypeId::new(arg) {
                        enqueue_type(arg_type, &mut visited_types, &mut type_worklist);
                    }
                }
            }
            TypeKind::GenericInstance => {
                if typed
                    .resolved
                    .layout_storage_symbols
                    .iter()
                    .any(|sym| sym.raw() == row.data_first)
                {
                    let item = DemandedLayoutStorage {
                        layout_type_id: type_id,
                        policy_const_overrides: Vec::new(),
                    };
                    if !demanded.contains(&item) {
                        demanded.push(item);
                    }
                }
                for &arg in typed
                    .typed
                    .type_pool
                    .arguments_slice(row.data_second, row.data_third)
                {
                    if let Some(arg_type) = TypeId::new(arg) {
                        enqueue_type(arg_type, &mut visited_types, &mut type_worklist);
                    }
                }
                enqueue_data_members(
                    row.data_first,
                    &mut visited_data_symbols,
                    &mut visited_types,
                    &mut type_worklist,
                );
            }
            TypeKind::Data => {
                enqueue_data_members(
                    row.data_first,
                    &mut visited_data_symbols,
                    &mut visited_types,
                    &mut type_worklist,
                );
            }
            _ => {}
        }
    }

    demanded
}
