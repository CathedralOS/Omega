// Structural type-argument inference for generic boundaries, generic boundary machine specialization (including `Run` custody checks), and static callback reach-bound verification.

use super::*;
use syntax_trees::types::TypeReferenceHandle;
use typed_trees::side_table::TypeKind;

// Structurally matches `param_ty` against `actual_ty` (capped at depth 16) to fill
// omitted generic boundary arguments. We match `GenericParam` by symbol ID before
// falling back to `data_second` so multi-parameter boundaries do not alias onto slot 0.
pub(super) fn infer_generic_boundary_type_args(
    typed: &typed_trees::side_table::TypedSideTable,
    param_symbols: &[u32],
    param_ty: TypeId,
    actual_ty: TypeId,
    caller_spec_args: &[u32],
    type_args: &mut [u32],
    const_overrides: &mut Vec<(usize, u64)>,
    depth: usize,
) {
    if depth >= 16 {
        return;
    }
    let param_inner = unwrap_reference_type_id(typed, param_ty);
    let actual_inner = unwrap_reference_type_id(
        typed,
        substitute_caller_generic_param(typed, actual_ty, caller_spec_args),
    );
    let Some(param_row) = typed.type_pool.row(param_inner) else {
        return;
    };
    match param_row.kind {
        typed_trees::side_table::TypeKind::GenericParam => {
            let index = param_symbols
                .iter()
                .position(|&sym| sym != 0 && sym == param_row.data_first)
                .unwrap_or(param_row.data_second as usize);
            if index < type_args.len()
                && type_args[index] == 0
                && !matches!(
                    typed.type_pool.kind(actual_inner),
                    Some(typed_trees::side_table::TypeKind::GenericParam)
                )
            {
                type_args[index] = actual_inner.raw();
            }
        }
        typed_trees::side_table::TypeKind::Slice => {
            if let Some(actual_row) = typed.type_pool.row(actual_inner)
                && actual_row.kind == typed_trees::side_table::TypeKind::Slice
                && let Some(param_elem) = TypeId::new(param_row.data_first)
                && let Some(actual_elem) = TypeId::new(actual_row.data_first)
            {
                infer_generic_boundary_type_args(
                    typed,
                    param_symbols,
                    param_elem,
                    actual_elem,
                    caller_spec_args,
                    type_args,
                    const_overrides,
                    depth + 1,
                );
            }
        }
        typed_trees::side_table::TypeKind::Array => {
            if let Some(actual_row) = typed.type_pool.row(actual_inner)
                && actual_row.kind == typed_trees::side_table::TypeKind::Array
            {
                if let Some(param_elem) = TypeId::new(param_row.data_first)
                    && let Some(actual_elem) = TypeId::new(actual_row.data_first)
                {
                    infer_generic_boundary_type_args(
                        typed,
                        param_symbols,
                        param_elem,
                        actual_elem,
                        caller_spec_args,
                        type_args,
                        const_overrides,
                        depth + 1,
                    );
                }
                if matches!(
                    typed.type_pool.array_extent(param_inner),
                    typed_trees::side_table::FixedArrayExtent::ConstParameter { .. }
                ) && let typed_trees::side_table::FixedArrayExtent::Literal(len) =
                    typed.type_pool.array_extent(actual_inner)
                    && let Some(const_slot) = (0..type_args.len()).find(|&idx| {
                        type_args[idx] == 0 && !const_overrides.iter().any(|&(ci, _)| ci == idx)
                    })
                {
                    if let Some(const_ty) = find_interned_const_u64(typed, len) {
                        type_args[const_slot] = const_ty;
                    }
                    const_overrides.push((const_slot, len));
                }
            }
        }
        typed_trees::side_table::TypeKind::Tuple => {
            if let Some(actual_row) = typed.type_pool.row(actual_inner)
                && actual_row.kind == typed_trees::side_table::TypeKind::Tuple
            {
                let param_elems = typed
                    .type_pool
                    .arguments_slice(param_row.data_first, param_row.data_second);
                let actual_elems = typed
                    .type_pool
                    .arguments_slice(actual_row.data_first, actual_row.data_second);
                for (&param_elem_raw, &actual_elem_raw) in
                    param_elems.iter().zip(actual_elems.iter())
                {
                    if let (Some(param_elem), Some(actual_elem)) =
                        (TypeId::new(param_elem_raw), TypeId::new(actual_elem_raw))
                    {
                        infer_generic_boundary_type_args(
                            typed,
                            param_symbols,
                            param_elem,
                            actual_elem,
                            caller_spec_args,
                            type_args,
                            const_overrides,
                            depth + 1,
                        );
                    }
                }
            }
        }
        typed_trees::side_table::TypeKind::GenericInstance => {
            if let Some(actual_row) = typed.type_pool.row(actual_inner)
                && actual_row.kind == typed_trees::side_table::TypeKind::GenericInstance
                && param_row.data_first == actual_row.data_first
            {
                let param_args = typed
                    .type_pool
                    .arguments_slice(param_row.data_second, param_row.data_third);
                let actual_args = typed
                    .type_pool
                    .arguments_slice(actual_row.data_second, actual_row.data_third);
                for (&param_arg_raw, &actual_arg_raw) in param_args.iter().zip(actual_args.iter()) {
                    if let (Some(param_arg), Some(actual_arg)) =
                        (TypeId::new(param_arg_raw), TypeId::new(actual_arg_raw))
                    {
                        infer_generic_boundary_type_args(
                            typed,
                            param_symbols,
                            param_arg,
                            actual_arg,
                            caller_spec_args,
                            type_args,
                            const_overrides,
                            depth + 1,
                        );
                    }
                }
            }
        }
        _ => {}
    }
}

// Structural inference sees only the type pool. Keep the syntax of an
// inferred argument too, so e.g. borrowing a Run retains its placement.
fn boundary_argument_reference(
    context: &SideTableContext<'_>,
    mut expression: syntax_trees::expression::ExpressionHandle,
) -> Option<TypeReferenceHandle> {
    use syntax_trees::expression::ExpressionNode;
    loop {
        match context.syntax.expressions.expression(expression) {
            ExpressionNode::Borrow(borrow) => expression = borrow.target,
            ExpressionNode::Unary(unary) => expression = unary.operand,
            ExpressionNode::Member(_) | ExpressionNode::Name { .. } => {
                let slot = context.dense_index.expression_slot(expression)?;
                let reference = context.typed.binding_reference(slot)?;
                return context
                    .dense_index
                    .type_references
                    .handle_at(reference as usize);
            }
            _ => return None,
        }
    }
}

fn infer_boundary_argument_refs(
    context: &SideTableContext<'_>,
    param_ty: TypeId,
    mut actual: TypeReferenceHandle,
    param_symbols: &[u32],
    explicit_count: usize,
    caller_refs: &[TypeReferenceHandle],
    type_arg_refs: &mut [TypeReferenceHandle],
) {
    use syntax_trees::types::TypeReferenceNode;
    let pool = &context.typed.type_pool;
    let Some(row) = pool.row(unwrap_reference_type_id(context.typed, param_ty)) else {
        return;
    };
    if row.kind != TypeKind::GenericInstance {
        return;
    }
    let types = &context.syntax.type_references;
    for _ in 0..16 {
        if !actual.is_valid() {
            return;
        }
        match types.type_reference(actual) {
            TypeReferenceNode::Reference { referee, .. } => actual = *referee,
            TypeReferenceNode::Constrained { base_type, .. } => actual = *base_type,
            TypeReferenceNode::Named(_) => {
                let Some(item) = context
                    .resolved
                    .type_symbol(context.dense_index, actual)
                    .and_then(|symbol| context.item_for_symbol(symbol.raw()))
                else {
                    return;
                };
                let Item::TypeAlias(alias) = context.syntax.items.item(item) else {
                    return;
                };
                actual = if alias.expansion.is_valid() {
                    alias.expansion
                } else {
                    alias.authored_expansion
                };
            }
            TypeReferenceNode::Generic { arguments, .. } => {
                let Some(source) = context
                    .type_reference_type(actual)
                    .and_then(|ty| pool.row(ty))
                else {
                    return;
                };
                if source.kind != TypeKind::GenericInstance || source.data_first != row.data_first {
                    return;
                }
                let args = pool.arguments_slice(row.data_second, row.data_third);
                for (&raw, &reference) in args.iter().zip(types.type_reference_handles(*arguments))
                {
                    let Some(param) = TypeId::new(raw).and_then(|id| pool.row(id)) else {
                        continue;
                    };
                    if param.kind != TypeKind::GenericParam {
                        continue;
                    }
                    let index = param_symbols
                        .iter()
                        .position(|&symbol| symbol != 0 && symbol == param.data_first)
                        .unwrap_or(param.data_second as usize);
                    if index < explicit_count
                        || index >= type_arg_refs.len()
                        || type_arg_refs[index].is_valid()
                    {
                        continue;
                    }
                    if context.type_reference_has_constrained_descendant(reference) {
                        type_arg_refs[index] = reference;
                    } else if let Some(arg) = context
                        .type_reference_type(reference)
                        .and_then(|id| pool.row(id))
                        && arg.kind == TypeKind::GenericParam
                        && let Some(&forwarded) = caller_refs.get(arg.data_second as usize)
                    {
                        type_arg_refs[index] = forwarded;
                    }
                }
                return;
            }
            _ => return,
        }
    }
}

pub(super) fn register_specialized_generic_boundary_machines(
    context: &mut SideTableContext<'_>,
    bootstrap_machine: MachineId,
    root_items: &[ItemHandle],
    boundary_items: &[(u32, ItemHandle)],
    in_scope: impl Fn(source_text::SourceId) -> bool,
) -> Checked<()> {
    let mut generic_machines: Vec<(u32, ItemHandle, usize)> = Vec::new();
    for &(symbol_id, item_handle) in boundary_items {
        let Item::Machine(machine_decl) = context.syntax.items.item(item_handle) else {
            continue;
        };
        if machine_decl.type_parameters.is_empty()
            || !in_scope(machine_decl.name.source_span().source_id)
        {
            continue;
        }
        if SymbolId::new(symbol_id)
            .and_then(|symbol| context.resolved.core_observation(symbol))
            .is_some_and(|operation| {
                !matches!(
                    operation,
                    symbol_resolved_trees::side_table::CoreObservation::Collection(_)
                )
            })
        {
            continue;
        }
        if machine_decl.boundary
            && super::super::structural_laws::recursive_result(context, machine_decl).is_some()
        {
            continue;
        }
        let total_params = context
            .syntax
            .items
            .type_parameters(machine_decl.type_parameters)
            .len();
        if total_params == 0 {
            continue;
        }
        generic_machines.push((symbol_id, item_handle, total_params));
    }
    if generic_machines.is_empty() {
        return Ok(());
    }

    let mut callers = Vec::new();
    let mut live = vec![false; context.prepared.specialization_count()];
    for spec in context.machine_plans.iter().filter_map(|plan| plan.spec_id) {
        live[spec.zero_based_index()] = true;
    }
    if live.is_empty() {
        for (handle, node) in context.syntax.expressions.iter_expressions() {
            if matches!(node, syntax_trees::expression::ExpressionNode::Call(_))
                && let Some(slot) = context.dense_index.expression_slot(handle)
            {
                callers.push((slot, None));
            }
        }
    } else {
        use prepared_source::side_table::PreparedCallTarget;
        for site in &context.prepared.closed_calls {
            if !matches!(
                site.target,
                PreparedCallTarget::Boundary { .. } | PreparedCallTarget::Provider { .. }
            ) || live.get(site.caller_spec.zero_based_index()) != Some(&true)
            {
                continue;
            }
            let Some(caller) = context.prepared.specialization(site.caller_spec) else {
                continue;
            };
            if site.local_expression_index < caller.body_expression_count
                && let Some(slot) = caller
                    .body_expression_base
                    .checked_add(site.local_expression_index)
            {
                callers.push((slot, Some(site.caller_spec)));
            }
        }
        callers.sort_unstable_by_key(|&(slot, spec)| (slot, spec.map(SpecId::zero_based_index)));
    }

    let mut application_counts = vec![0usize; generic_machines.len()];
    // Run's lowered carrier erases the placement domain. Keep the resolved
    // placement alongside its arguments until the signature is registered.
    let mut run_placements = Vec::new();
    let mut registered_specializations: Vec<(
        u32,
        Vec<u32>,
        Vec<syntax_trees::types::TypeReferenceHandle>,
        Vec<(usize, u64)>,
        semantic_vocabulary::BoundaryMachineId,
    )> = Vec::new();

    for sites in callers.chunk_by(|a, b| a.0 == b.0) {
        let call_slot = sites[0].0;
        let Some(call_handle) = context
            .dense_index
            .expressions
            .handle_at(call_slot as usize)
        else {
            continue;
        };
        if !in_scope(
            context
                .syntax
                .expressions
                .source_span(call_handle)
                .source_id,
        ) {
            continue;
        }
        let syntax_trees::expression::ExpressionNode::Call(call) =
            context.syntax.expressions.expression(call_handle)
        else {
            continue;
        };
        // Placed borrows lower directly to checked access views. They do not
        // call a placement primitive on external storage.
        if super::super::views::is_placed_borrow(context, bootstrap_machine, call)? {
            continue;
        }
        let call = call.clone();
        let call_target_symbol = context
            .typed
            .call_target_for_expression(call_slot)
            .or_else(|| {
                context
                    .resolved
                    .expression_symbol(context.dense_index, call_handle)
                    .map(SymbolId::raw)
            })
            .or_else(|| {
                call.callee
                    .is_valid()
                    .then(|| {
                        context
                            .resolved
                            .expression_symbol(context.dense_index, call.callee)
                            .map(SymbolId::raw)
                    })
                    .flatten()
            });
        let Some(target_symbol) = call_target_symbol else {
            continue;
        };
        let Some((machine_slot, &(symbol_id, item_handle, total_params))) = generic_machines
            .iter()
            .enumerate()
            .find(|&(_, &(symbol, _, _))| symbol == target_symbol)
        else {
            continue;
        };
        let Item::Machine(machine_decl) = context.syntax.items.item(item_handle) else {
            continue;
        };
        let machine_decl = machine_decl.clone();
        let states = context.syntax.items.state_handles(machine_decl.states);
        let first_state_handle = states.first().copied();
        let param_handles: Vec<syntax_trees::item::StateParameterHandle> = first_state_handle
            .map(|handle| {
                context
                    .syntax
                    .items
                    .state_parameters(context.syntax.items.state(handle).parameters)
                    .to_vec()
            })
            .unwrap_or_default();
        let return_type_ref = first_state_handle
            .map(|handle| context.syntax.items.state(handle).return_type)
            .unwrap_or_else(syntax_trees::types::TypeReferenceHandle::invalid);
        let arg_handles: Vec<syntax_trees::expression::ExpressionHandle> = context
            .syntax
            .expressions
            .expression_handles(call.arguments)
            .to_vec();
        let machine_tparam_nodes = context
            .syntax
            .items
            .type_parameters(machine_decl.type_parameters);
        let machine_type_params: Vec<bool> = machine_tparam_nodes
            .iter()
            .map(|tp| matches!(tp.kind, syntax_trees::item::TypeParameterKind::Const { .. }))
            .collect();
        let machine_type_param_symbols: Vec<u32> = machine_tparam_nodes
            .iter()
            .map(|tp| {
                context
                    .resolved
                    .parameter_symbol(tp.name.source_span())
                    .map(SymbolId::raw)
                    .unwrap_or(0)
            })
            .collect();

        let explicit_static_args: Vec<syntax_trees::expression::StaticMachineArgument> =
            if !call.machine_arguments.is_empty() {
                call.machine_arguments.to_vec()
            } else if call.callee.is_valid()
                && let syntax_trees::expression::ExpressionNode::Name {
                    application: Some(app),
                    ..
                } = context.syntax.expressions.expression(call.callee)
            {
                app.arguments.to_vec()
            } else {
                Vec::new()
            };

        for &(_, spec_opt) in sites {
            let caller_spec_args: Vec<u32> = spec_opt
                .map(|s| context.prepared.specialization_type_args(s).to_vec())
                .unwrap_or_default();
            let caller_spec_arg_refs = context.spec_type_arg_refs_for(spec_opt);

            let mut type_args: Vec<u32> = vec![0; total_params];
            let mut type_arg_refs: Vec<syntax_trees::types::TypeReferenceHandle> =
                vec![syntax_trees::types::TypeReferenceHandle::invalid(); total_params];
            let mut const_overrides: Vec<(usize, u64)> = Vec::new();
            let mut satisfied_erased_const: Vec<bool> = vec![false; total_params];

            let caller_type_param_names: Vec<(String, bool)> = spec_opt
                .and_then(|s| context.prepared.specs.get(s.zero_based_index()))
                .and_then(|entry| context.machine_source_for_symbol(entry.declaration_symbol_id))
                .and_then(|source| context.machine_decl(source))
                .map(|decl| {
                    context
                        .syntax
                        .items
                        .type_parameters(decl.type_parameters)
                        .iter()
                        .map(|tp| {
                            let is_const = matches!(
                                tp.kind,
                                syntax_trees::item::TypeParameterKind::Const { .. }
                            );
                            (tp.name.as_str(context.syntax).to_owned(), is_const)
                        })
                        .collect()
                })
                .unwrap_or_default();

            let decode_caller_const = |caller_raw: u32| -> Option<u64> {
                if let Some(const_id) =
                    prepared_source::side_table::decode_spec_const_value(caller_raw)
                {
                    match context.prepared.const_value(const_id) {
                        Some(prepared_source::side_table::PreparedConstValue::Uint(v)) => Some(v),
                        Some(prepared_source::side_table::PreparedConstValue::Int(v)) if v >= 0 => {
                            Some(v as u64)
                        }
                        _ => None,
                    }
                } else if let Some(cid) = TypeId::new(caller_raw)
                    && let Some(crow) = context.typed.type_pool.row(cid)
                    && crow.kind == typed_trees::side_table::TypeKind::ConstInteger
                {
                    Some(u64::from(crow.data_second) | (u64::from(crow.data_third) << 32))
                } else if (caller_raw & 0x4000_0000) == 0 {
                    Some(u64::from(caller_raw))
                } else {
                    None
                }
            };

            // 1. Collect explicit static arguments (`Run::initialize_zeroed::<P, T>`).
            for (idx, static_arg) in explicit_static_args.iter().enumerate() {
                if idx >= total_params {
                    break;
                }
                let is_const_param = machine_type_params.get(idx).copied().unwrap_or(false);
                if let Some(lit) = &static_arg.const_literal
                    && let Some(val) = lit.value_u64()
                {
                    if let Some(const_ty) = find_interned_const_u64(context.typed, val) {
                        type_args[idx] = const_ty;
                    }
                    const_overrides.push((idx, val));
                    continue;
                }
                if static_arg.type_reference.is_valid()
                    && let Some(raw_ty) = context.type_reference_type(static_arg.type_reference)
                {
                    if is_const_param
                        && let Some(row) = context.typed.type_pool.row(raw_ty)
                        && row.kind == typed_trees::side_table::TypeKind::GenericParam
                        && let Some(&caller_raw) = caller_spec_args.get(row.data_second as usize)
                        && let Some(val) = decode_caller_const(caller_raw)
                    {
                        if let Some(const_ty) = find_interned_const_u64(context.typed, val) {
                            type_args[idx] = const_ty;
                        }
                        const_overrides.push((idx, val));
                        continue;
                    }
                    let concrete =
                        substitute_caller_generic_param(context.typed, raw_ty, &caller_spec_args);
                    if !matches!(
                        context.typed.type_pool.kind(concrete),
                        Some(typed_trees::side_table::TypeKind::GenericParam)
                    ) {
                        type_args[idx] = concrete.raw();
                        if context
                            .type_reference_has_constrained_descendant(static_arg.type_reference)
                        {
                            type_arg_refs[idx] = static_arg.type_reference;
                        } else if !static_arg.type_reference.is_valid()
                            && let [name] = static_arg.path.as_ref()
                            && static_arg.application.is_none()
                            && let Some(alias_target) = root_items.iter().find_map(|&handle| {
                                let Item::TypeAlias(alias) = context.syntax.items.item(handle)
                                else {
                                    return None;
                                };
                                if !alias.type_parameters.is_empty()
                                    || alias.name.source_span().source_id
                                        != name.source_span().source_id
                                    || alias.name.as_str(context.syntax)
                                        != name.as_str(context.syntax)
                                {
                                    return None;
                                }
                                let target = if alias.expansion.is_valid() {
                                    alias.expansion
                                } else {
                                    alias.authored_expansion
                                };
                                (target.is_valid()
                                    && context.type_reference_has_constrained_descendant(target))
                                .then_some(target)
                            })
                        {
                            type_arg_refs[idx] = alias_target;
                        } else if let Some(row) = context.typed.type_pool.row(raw_ty)
                            && row.kind == typed_trees::side_table::TypeKind::GenericParam
                            && let Some(&forwarded) =
                                caller_spec_arg_refs.get(row.data_second as usize)
                            && forwarded.is_valid()
                        {
                            type_arg_refs[idx] = forwarded;
                        }
                        continue;
                    }
                }
                let arg_ident_name: Option<&str> = if static_arg.path.len() == 1 {
                    Some(static_arg.path[0].as_str(context.syntax))
                } else if static_arg.type_reference.is_valid()
                    && let syntax_trees::types::TypeReferenceNode::Named(name) = context
                        .syntax
                        .type_references
                        .type_reference(static_arg.type_reference)
                {
                    Some(name.as_str(context.syntax))
                } else {
                    None
                };
                if let Some(name) = arg_ident_name
                    && let Some(caller_idx) = caller_type_param_names
                        .iter()
                        .position(|(param_name, _)| param_name == name)
                    && let Some(&caller_raw) = caller_spec_args.get(caller_idx)
                {
                    if is_const_param {
                        if let Some(val) = decode_caller_const(caller_raw) {
                            if let Some(const_ty) = find_interned_const_u64(context.typed, val) {
                                type_args[idx] = const_ty;
                            }
                            const_overrides.push((idx, val));
                            continue;
                        }
                        if prepared_source::side_table::decode_spec_callable(caller_raw).is_some()
                            || (caller_raw & 0x4000_0000) != 0
                        {
                            type_args[idx] = caller_raw;
                            satisfied_erased_const[idx] = true;
                            continue;
                        }
                    } else if let Some(cid) = TypeId::new(caller_raw)
                        && !matches!(
                            context.typed.type_pool.kind(cid),
                            Some(typed_trees::side_table::TypeKind::GenericParam)
                        )
                    {
                        type_args[idx] = cid.raw();
                        if let Some(&forwarded) = caller_spec_arg_refs.get(caller_idx)
                            && forwarded.is_valid()
                        {
                            type_arg_refs[idx] = forwarded;
                        }
                        continue;
                    }
                }
                if !is_const_param && let [name] = static_arg.path.as_ref() {
                    let mut declarations = root_items.iter().filter_map(|&handle| {
                        let Item::Data(data) = context.syntax.items.item(handle) else {
                            return None;
                        };
                        if data.name.as_str(context.syntax) != name.as_str(context.syntax)
                            || data.name.source_span().source_id != name.source_span().source_id
                            || !data.type_parameters.is_empty()
                        {
                            return None;
                        }
                        let symbol = context.resolved.item_symbol(context.dense_index, handle)?;
                        context.typed.symbol_type(symbol.zero_based_index() as u32)
                    });
                    if let Some(concrete) = declarations.next()
                        && declarations.next().is_none()
                    {
                        type_args[idx] = concrete.raw();
                        continue;
                    }
                    let mut aliases = root_items.iter().filter_map(|&handle| {
                        let Item::TypeAlias(alias) = context.syntax.items.item(handle) else {
                            return None;
                        };
                        if alias.name.as_str(context.syntax) != name.as_str(context.syntax)
                            || alias.name.source_span().source_id != name.source_span().source_id
                            || !alias.type_parameters.is_empty()
                        {
                            return None;
                        }
                        let target = if alias.expansion.is_valid() {
                            alias.expansion
                        } else {
                            alias.authored_expansion
                        };
                        let ty = context.type_reference_type(target)?;
                        Some((ty, target))
                    });
                    if let Some((concrete, target)) = aliases.next()
                        && aliases.next().is_none()
                    {
                        type_args[idx] = concrete.raw();
                        if context.type_reference_has_constrained_descendant(target) {
                            type_arg_refs[idx] = target;
                        }
                        continue;
                    }
                }
                if is_const_param
                    && let Some(symbol) = context
                        .resolved
                        .static_argument_symbol(context.dense_index, static_arg)
                    && let Some(argument) =
                        prepared_source::side_table::encode_spec_symbol(symbol.raw())
                {
                    type_args[idx] = argument;
                    satisfied_erased_const[idx] = true;
                }
            }

            // 2. Infer omitted type/const arguments from call actuals and expected result type.
            for (&param_handle, &actual_expr) in param_handles.iter().zip(arg_handles.iter()) {
                let param = context.syntax.items.state_parameter(param_handle);
                let Some(param_ty) = context.type_reference_type(param.type_reference) else {
                    continue;
                };
                let Some(actual_ty) = context.effective_expression_type(spec_opt, actual_expr)
                else {
                    continue;
                };
                infer_generic_boundary_type_args(
                    context.typed,
                    &machine_type_param_symbols,
                    param_ty,
                    actual_ty,
                    &caller_spec_args,
                    &mut type_args,
                    &mut const_overrides,
                    0,
                );
                if explicit_static_args.len() < total_params
                    && context
                        .typed
                        .type_pool
                        .kind(unwrap_reference_type_id(context.typed, param_ty))
                        == Some(TypeKind::GenericInstance)
                    && let Some(reference) = boundary_argument_reference(context, actual_expr)
                {
                    infer_boundary_argument_refs(
                        context,
                        param_ty,
                        reference,
                        &machine_type_param_symbols,
                        explicit_static_args.len(),
                        &caller_spec_arg_refs,
                        &mut type_arg_refs,
                    );
                }
            }
            if return_type_ref.is_valid()
                && let Some(param_return_ty) = context.type_reference_type(return_type_ref)
                && let Some(actual_return_ty) =
                    context.effective_expression_type(spec_opt, call_handle)
            {
                infer_generic_boundary_type_args(
                    context.typed,
                    &machine_type_param_symbols,
                    param_return_ty,
                    actual_return_ty,
                    &caller_spec_args,
                    &mut type_args,
                    &mut const_overrides,
                    0,
                );
            }

            // Fail closed: every generic parameter must be concretely resolved.
            let all_resolved = (0..total_params).all(|idx| {
                type_args[idx] != 0
                    || const_overrides.iter().any(|&(ci, _)| ci == idx)
                    || satisfied_erased_const[idx]
            });
            if !all_resolved {
                continue;
            }

            let intrinsic = SymbolId::new(symbol_id)
                .and_then(|symbol| context.resolved.sealed_boundary_intrinsic(symbol));
            let call_source =
                crate::SourceOrigin::of(context.syntax.expressions.source_span(call_handle));

            use symbol_resolved_trees::side_table::SealedBoundaryIntrinsic as Intrinsic;
            if matches!(
                intrinsic,
                Some(
                    Intrinsic::ZeroedRun
                        | Intrinsic::RunSliceShared
                        | Intrinsic::RunSliceMutable
                        | Intrinsic::ByteRunRetirePlainRun
                        | Intrinsic::ByteRunInitializeZeroedBytes
                        | Intrinsic::ByteRunRetireByteRun
                )
            ) && let Some(reference) = type_arg_refs.first_mut()
                && reference.is_valid()
                && let syntax_trees::types::TypeReferenceNode::Constrained {
                    base_type,
                    constraints,
                } = context.syntax.type_references.type_reference(*reference)
                && !context.type_reference_has_constrained_descendant(*base_type)
                && let [constraint] = context.syntax.type_references.constraints(*constraints)
                && constraint.arguments.is_empty()
                && let Some(domain) =
                    context
                        .resolved
                        .constraint_domain(context.dense_index, *reference, 0)
            {
                // Canonicalize repeated syntax for one placement. Two domains
                // on the same carrier still need distinct boundary signatures.
                if let Some((_, _, canonical)) =
                    run_placements.iter().find(|(arguments, placement, _)| {
                        arguments == &type_args && *placement == domain
                    })
                {
                    *reference = *canonical;
                } else {
                    run_placements.push((type_args.clone(), domain, *reference));
                }
            }

            let boundary_id = if let Some(&(_, _, _, _, existing)) = registered_specializations
                .iter()
                .find(|(entry_sym, entry_args, entry_refs, entry_consts, _)| {
                    *entry_sym == symbol_id
                        && *entry_args == type_args
                        && *entry_refs == type_arg_refs
                        && *entry_consts == const_overrides
                }) {
                existing
            } else {
                // Validate compiler-owned Run custody soundness before publishing.
                let mut zeroed_element: Option<semantic_vocabulary::StructuralTypeId> = None;
                if let Some(intrinsic_kind) = intrinsic {
                    match intrinsic_kind {
                        Intrinsic::ZeroedRun => {
                            let Some(element_type_id) =
                                type_args.get(1).copied().and_then(TypeId::new)
                            else {
                                return Err(crate::reject(
                                    bootstrap_machine,
                                    call_source,
                                    "Run::initialize_zeroed requires a closed element type",
                                ));
                            };
                            let lowered_element = context.lower_type(
                                bootstrap_machine,
                                element_type_id,
                                &type_args,
                            )?;
                            let Some(crate::body::ValueType::Record(element_id, element_qual, _)) =
                                lowered_element
                            else {
                                return Err(crate::reject(
                                    bootstrap_machine,
                                    call_source,
                                    "Run::initialize_zeroed requires a structural record, array, or sum element type",
                                ));
                            };
                            if !element_qual.domains.is_empty() {
                                return Err(crate::reject(
                                    bootstrap_machine,
                                    call_source,
                                    "Run::initialize_zeroed cannot fabricate domain membership on element type",
                                ));
                            }
                            if record_requires_explicit_disposal(
                                context,
                                element_id,
                                &mut Vec::new(),
                            ) {
                                return Err(crate::reject(
                                    bootstrap_machine,
                                    call_source,
                                    "Run::initialize_zeroed requires a plain non-linear element type without cleanup",
                                ));
                            }
                            if let Some(record) = context.records.get(element_id)
                                && (record.has_erased_lifetimes || !record.requires.is_empty())
                            {
                                return Err(crate::reject(
                                    bootstrap_machine,
                                    call_source,
                                    "Run::initialize_zeroed requires an unrestricted element type without erased lifetimes or requires clauses",
                                ));
                            }
                            zeroed_element = Some(element_id);
                        }
                        Intrinsic::ByteRunRetirePlainRun => {
                            if let Some(element_type_id) =
                                type_args.get(1).copied().and_then(TypeId::new)
                                && let Some(crate::body::ValueType::Record(element_id, _, _)) =
                                    context.lower_type(
                                        bootstrap_machine,
                                        element_type_id,
                                        &type_args,
                                    )?
                                && record_requires_explicit_disposal(
                                    context,
                                    element_id,
                                    &mut Vec::new(),
                                )
                            {
                                return Err(crate::reject(
                                    bootstrap_machine,
                                    call_source,
                                    "Run::retire_plain cannot retire a linear or cleanup-bearing element type without extraction",
                                ));
                            }
                        }
                        Intrinsic::ByteRunInitializeZeroedBytes
                        | Intrinsic::ByteRunRetireByteRun => {
                            if let Some(placement_type_id) =
                                type_args.first().copied().and_then(TypeId::new)
                            {
                                let lowered_placement = context.lower_type(
                                    bootstrap_machine,
                                    placement_type_id,
                                    &type_args,
                                )?;
                                let is_u8 = matches!(
                                    lowered_placement.map(crate::body::ValueType::erased),
                                    Some(crate::body::ValueType::Scalar(
                                        semantic_vocabulary::ScalarType::Integer(int),
                                        _,
                                    )) if int.sign() == semantic_vocabulary::IntegerSign::Unsigned
                                        && int.bits() == Some(8)
                                );
                                if !is_u8 {
                                    return Err(crate::reject(
                                        bootstrap_machine,
                                        call_source,
                                        "byte run custody requires placement index to qualify `u8`",
                                    ));
                                }
                            }
                        }
                        _ => {}
                    }
                }

                context.active_const_overrides = const_overrides.clone();
                let prev_arg_refs = std::mem::replace(
                    &mut context.active_spec_type_arg_refs,
                    type_arg_refs.clone(),
                );
                let first_state =
                    first_state_handle.map(|handle| context.syntax.items.state(handle).clone());
                let signature_result = lower_machine_signature_with_type_args(
                    context,
                    bootstrap_machine,
                    None,
                    symbol_id,
                    &machine_decl,
                    first_state.as_ref(),
                    Some(&type_args),
                );
                context.active_spec_type_arg_refs = prev_arg_refs;
                context.active_const_overrides.clear();
                let mut signature = signature_result?;
                // Collection primitives use the instantiated signature for proof, but
                // their implementation is a place operation, never an external provider.
                if let Some(symbol_resolved_trees::side_table::CoreObservation::Collection(
                    primitive,
                )) = SymbolId::new(symbol_id)
                    .and_then(|symbol| context.resolved.core_observation(symbol))
                {
                    if !signature.membership_requires.is_empty()
                        || !signature.membership_ensures.is_empty()
                        || !signature.content_ensures.is_empty()
                        || !signature.termination_premises.is_empty()
                    {
                        return Err(crate::reject(
                            bootstrap_machine,
                            call_source,
                            "unsupported collection contract qualification",
                        ));
                    }
                    let scope = spec_opt.map_or(
                        super::super::context::BoundaryCallSiteScope::Unspecialized,
                        super::super::context::BoundaryCallSiteScope::Spec,
                    );
                    context.collection_contracts.push((
                        scope,
                        call_slot,
                        crate::body::CollectionContract {
                            primitive,
                            // A single terminal obligation must cover the entire bound.
                            // Restore the conjunction flattened by signature lowering.
                            requires: if signature.requires.len() > 1 {
                                vec![semantic_vocabulary::Proposition::Conjunction(
                                    signature.requires,
                                )]
                            } else {
                                signature.requires
                            },
                            ensures: signature.ensures,
                            extent: None,
                        },
                    ));
                    continue;
                }
                if matches!(signature.crashes, CrashCeiling::Inferred) {
                    signature.crashes = CrashCeiling::DeclaredNone;
                }
                let boundary_name = machine_decl.name.as_str(context.syntax).to_owned();
                let lifecycle_op = match intrinsic {
                    Some(Intrinsic::AccessView) => {
                        Some(terminal_psi::TerminalAccessLifecycleOperation::View)
                    }
                    Some(Intrinsic::AccessInitialize) => {
                        Some(terminal_psi::TerminalAccessLifecycleOperation::Initialize)
                    }
                    Some(Intrinsic::AccessMoveOut) => {
                        Some(terminal_psi::TerminalAccessLifecycleOperation::MoveOut)
                    }
                    Some(Intrinsic::AccessRelocate) => {
                        Some(terminal_psi::TerminalAccessLifecycleOperation::Relocate)
                    }
                    _ => None,
                };
                let is_core_run_lifecycle =
                    context.sources.and_then(|sources| {
                        sources.bundled_core_file(machine_decl.name.source_span().source_id)
                    }) == Some(language_core::bundled_files::BundledFile::CoreRun);
                let lifecycle_carriers = if let Some(operation) = lifecycle_op
                    && let Some(crate::body::ValueType::Record(profile_carrier, ..)) =
                        signature.parameters.last().copied()
                {
                    let profile_carrier =
                        match context.records.get(profile_carrier).map(|row| &row.shape) {
                            Some(crate::body::StorageShape::Reference { referent, .. }) => {
                                *referent
                            }
                            _ => profile_carrier,
                        };
                    if is_core_run_lifecycle {
                        let role_types = match operation {
                            terminal_psi::TerminalAccessLifecycleOperation::Initialize
                            | terminal_psi::TerminalAccessLifecycleOperation::MoveOut
                                if type_args.len() == 3 =>
                            {
                                Some(vec![type_args[2]])
                            }
                            terminal_psi::TerminalAccessLifecycleOperation::Relocate
                                if type_args.len() == 4 =>
                            {
                                Some(vec![type_args[2], type_args[3]])
                            }
                            _ => None,
                        };
                        if let Some(role_types) = role_types
                            && let Some(schema_ty_id) =
                                typed_trees::side_table::TypeId::new(type_args[1])
                            && let Some(crate::body::ValueType::Record(schema, ..)) =
                                context.lower_type(bootstrap_machine, schema_ty_id, &[])?
                        {
                            let placement_label = context
                                .records
                                .get(schema)
                                .map(|row| row.identity.as_str())
                                .unwrap_or("run");
                            let schema_identity = format!("run-schema:{placement_label}");
                            let mut p_domain_symbols: Vec<u32> = Vec::new();
                            let mut current_p_ref =
                                type_arg_refs.first().copied().unwrap_or_default();
                            for _ in 0..8 {
                                if !current_p_ref.is_valid() {
                                    break;
                                }
                                match *context.syntax.type_references.type_reference(current_p_ref)
                                {
                                    syntax_trees::types::TypeReferenceNode::Constrained {
                                        base_type,
                                        constraints,
                                    } => {
                                        let count = context
                                            .syntax
                                            .type_references
                                            .constraints(constraints)
                                            .len();
                                        for ordinal in 0..count {
                                            if let Some(domain_sym) =
                                                context.resolved.constraint_domain(
                                                    context.dense_index,
                                                    current_p_ref,
                                                    ordinal,
                                                )
                                            {
                                                p_domain_symbols.push(domain_sym.raw());
                                            }
                                        }
                                        current_p_ref = base_type;
                                    }
                                    syntax_trees::types::TypeReferenceNode::Named(_)
                                    | syntax_trees::types::TypeReferenceNode::Generic { .. } => {
                                        if let Some(sym) = context
                                            .resolved
                                            .type_symbol(context.dense_index, current_p_ref)
                                            && let Some(item_handle) =
                                                context.item_for_symbol(sym.raw())
                                            && let syntax_trees::item::Item::TypeAlias(alias) =
                                                context.syntax.items.item(item_handle)
                                        {
                                            current_p_ref = if alias.expansion.is_valid() {
                                                alias.expansion
                                            } else {
                                                alias.authored_expansion
                                            };
                                            continue;
                                        }
                                        break;
                                    }
                                    syntax_trees::types::TypeReferenceNode::Reference {
                                        ..
                                    }
                                    | syntax_trees::types::TypeReferenceNode::Slice { .. }
                                    | syntax_trees::types::TypeReferenceNode::FixedArray {
                                        ..
                                    }
                                    | syntax_trees::types::TypeReferenceNode::StaticSelection(_)
                                    | syntax_trees::types::TypeReferenceNode::ConstructorCarrier(
                                        _,
                                    )
                                    | syntax_trees::types::TypeReferenceNode::Callable { .. }
                                    | syntax_trees::types::TypeReferenceNode::ConstExpression(_)
                                    | syntax_trees::types::TypeReferenceNode::SomeOpening(_)
                                    | syntax_trees::types::TypeReferenceNode::Unit => break,
                                }
                            }
                            let p_domains = if !p_domain_symbols.is_empty() {
                                p_domain_symbols.sort_unstable();
                                p_domain_symbols.dedup();
                                let domains = p_domain_symbols
                                    .iter()
                                    .map(|sym| format!("domain@{sym}"))
                                    .collect::<Vec<_>>()
                                    .join("&");
                                format!("{placement_label}[{domains}]")
                            } else {
                                type_arg_refs
                                    .first()
                                    .copied()
                                    .filter(|reference| reference.is_valid())
                                    .map(|reference| {
                                        context.format_schema_type_reference(reference)
                                    })
                                    .unwrap_or_else(|| format!("type:{}", type_args[0]))
                            };
                            let policy_identity = format!("run-placement:{p_domains}");
                            let policy_plan_machine_identity =
                                format!("run-placement-plan:{p_domains}");
                            Some((
                                operation,
                                crate::read::access_views::ReadAccessLifecycleTarget::Run {
                                    schema,
                                    schema_identity,
                                    policy_identity,
                                    policy_plan_machine_identity,
                                },
                                profile_carrier,
                                role_types,
                            ))
                        } else {
                            None
                        }
                    } else if let Some(crate::body::ValueType::Record(extent_carrier, ..)) =
                        signature.parameters.first().copied()
                    {
                        let extent_carrier =
                            match context.records.get(extent_carrier).map(|row| &row.shape) {
                                Some(crate::body::StorageShape::Reference { referent, .. }) => {
                                    *referent
                                }
                                _ => extent_carrier,
                            };
                        let view_ref = type_arg_refs.first().copied().unwrap_or_default();
                        if operation == terminal_psi::TerminalAccessLifecycleOperation::View
                            && type_args.len() == 2
                            && let Some(view_ty_id) =
                                typed_trees::side_table::TypeId::new(type_args[0])
                            && let Some(crate::body::ValueType::Record(view_carrier, ..)) = context
                                .lower_type_for_reference(
                                    bootstrap_machine,
                                    view_ref,
                                    view_ty_id,
                                    &[],
                                )?
                        {
                            Some((
                                operation,
                                crate::read::access_views::ReadAccessLifecycleTarget::Resident {
                                    extent_carrier,
                                    schema: view_carrier,
                                },
                                profile_carrier,
                                vec![type_args[1]],
                            ))
                        } else if type_args.len() == 4
                            && let Some(schema_ty_id) =
                                typed_trees::side_table::TypeId::new(type_args[1])
                            && let Some(crate::body::ValueType::Record(schema, ..)) =
                                context.lower_type(bootstrap_machine, schema_ty_id, &[])?
                        {
                            Some((
                                operation,
                                crate::read::access_views::ReadAccessLifecycleTarget::Resident {
                                    extent_carrier,
                                    schema,
                                },
                                profile_carrier,
                                vec![type_args[3]],
                            ))
                        } else {
                            None
                        }
                    } else {
                        None
                    }
                } else {
                    None
                };
                let boundary_id = context.allocate_boundary(
                    &boundary_name,
                    signature,
                    crate::declare::boundary_sources::BoundaryOrigin::Authored(
                        machine_decl.name.source_span(),
                    ),
                );
                let has_lifecycle_plan = lifecycle_carriers.is_some();
                if let Some((operation, target, profile_carrier, role_types)) = lifecycle_carriers
                    && !context
                        .access_lifecycles
                        .iter()
                        .any(|existing| existing.boundary == boundary_id)
                {
                    context.access_lifecycles.push(
                        crate::read::access_views::ReadAccessLifecycle {
                            boundary: boundary_id,
                            operation,
                            target,
                            profile_carrier,
                            role_types,
                        },
                    );
                }
                if let Some(state) = first_state.as_ref() {
                    let syntax = context.syntax;
                    let lifetime_inputs = boundary_result_lifetime_inputs(
                        syntax,
                        syntax.items.state_parameters(state.parameters),
                        state.return_type,
                    );
                    if let Some(boundary) = context.boundaries.rows.get_mut(boundary_id) {
                        boundary.result_lifetime_inputs = lifetime_inputs;
                    }
                }
                if let Some(intrinsic_kind) = intrinsic
                    && let Some(execution) =
                        checked_boundary_execution_from_intrinsic(intrinsic_kind, zeroed_element)
                    && (has_lifecycle_plan || execution.placement_operation().is_none())
                    && let Some(boundary) = context.boundaries.rows.get_mut(boundary_id)
                {
                    boundary.execution = Some(execution);
                    if matches!(
                        execution,
                        terminal_psi::CheckedBoundaryExecution::OwnedActivation(_)
                    ) {
                        context
                            .activation_applications
                            .push((boundary_id, type_args.clone()));
                    }
                }
                if machine_decl.terminates_guarantee
                    && let Some(boundary) = context.boundaries.rows.get_mut(boundary_id)
                {
                    boundary.envelope.termination =
                        terminal_psi::TerminalCallableTermination::Terminates {
                            premises: Vec::new(),
                        };
                }
                // Keep the template owner and entry for access checks. Only the callable
                // distinguishes closed applications, in deterministic call-site order.
                // Repeated uses of an existing specialization reuse its boundary above.
                application_counts[machine_slot] += 1;
                let ordinal = application_counts[machine_slot];
                if ordinal > 1 {
                    let declaration = &mut context
                        .boundaries
                        .rows
                        .get_mut(boundary_id)
                        .expect("just allocated boundary")
                        .declaration;
                    declaration.callable = format!("{}#{ordinal}", declaration.callable);
                }
                registered_specializations.push((
                    symbol_id,
                    type_args,
                    type_arg_refs,
                    const_overrides,
                    boundary_id,
                ));
                boundary_id
            };
            let call_site_scope = spec_opt.map_or(
                super::super::context::BoundaryCallSiteScope::Unspecialized,
                super::super::context::BoundaryCallSiteScope::Spec,
            );
            context.bind_call_site_boundary(call_site_scope, call_slot, boundary_id);
        }
    }
    Ok(())
}

pub(in super::super) fn resolve_callback_bound_signature_handle(
    context: &SideTableContext<'_>,
    type_reference: syntax_trees::types::TypeReferenceHandle,
) -> Option<syntax_trees::item::StateSignatureHandle> {
    if !type_reference.is_valid() {
        return None;
    }
    match context
        .syntax
        .type_references
        .type_reference(type_reference)
    {
        syntax_trees::types::TypeReferenceNode::Callable { signature } => Some(*signature),
        syntax_trees::types::TypeReferenceNode::Named(ident) => {
            let sym = context
                .resolved
                .type_symbol(context.dense_index, type_reference);
            if let Some(symbol) = sym
                && let Some(item_handle) = context.item_for_symbol(symbol.raw())
            {
                match context.syntax.items.item(item_handle) {
                    syntax_trees::item::Item::Data(data) => {
                        if let Some(alias_ref) = data.generic_instance {
                            return resolve_callback_bound_signature_handle(context, alias_ref);
                        }
                    }
                    syntax_trees::item::Item::TypeAlias(alias) => {
                        let target_ref = if alias.expansion.is_valid() {
                            alias.expansion
                        } else {
                            alias.authored_expansion
                        };
                        return resolve_callback_bound_signature_handle(context, target_ref);
                    }
                    _ => {}
                }
            }
            let target_name = ident.as_str(context.syntax);
            if let Some((trait_part, method_name)) = target_name.rsplit_once("::") {
                let trait_name = trait_part
                    .rsplit_once("::")
                    .map_or(trait_part, |(_, name)| name);
                for &item_handle in &context.syntax.roots.items {
                    if let syntax_trees::item::Item::Trait(trait_def) =
                        context.syntax.items.item(item_handle)
                        && trait_def.name.as_str(context.syntax) == trait_name
                    {
                        for &sig_handle in context.syntax.items.state_signatures(trait_def.machines)
                        {
                            let sig = context.syntax.items.state_signature(sig_handle);
                            if sig.name.as_str(context.syntax) == method_name {
                                return Some(sig_handle);
                            }
                        }
                    }
                }
            }
            for &item_handle in &context.syntax.roots.items {
                match context.syntax.items.item(item_handle) {
                    syntax_trees::item::Item::Data(data)
                        if data.name.as_str(context.syntax) == target_name =>
                    {
                        if let Some(alias_ref) = data.generic_instance {
                            return resolve_callback_bound_signature_handle(context, alias_ref);
                        }
                    }
                    syntax_trees::item::Item::TypeAlias(alias)
                        if alias.name.as_str(context.syntax) == target_name =>
                    {
                        let target_ref = if alias.expansion.is_valid() {
                            alias.expansion
                        } else {
                            alias.authored_expansion
                        };
                        return resolve_callback_bound_signature_handle(context, target_ref);
                    }
                    _ => {}
                }
            }
            None
        }
        syntax_trees::types::TypeReferenceNode::StaticSelection(path) => {
            let members = &path.path;
            if members.len() >= 2 {
                let method_name = members[members.len() - 1].as_str(context.syntax);
                let trait_name = members[members.len() - 2].as_str(context.syntax);
                for &item_handle in &context.syntax.roots.items {
                    if let syntax_trees::item::Item::Trait(trait_def) =
                        context.syntax.items.item(item_handle)
                        && trait_def.name.as_str(context.syntax) == trait_name
                    {
                        for &sig_handle in context.syntax.items.state_signatures(trait_def.machines)
                        {
                            let sig = context.syntax.items.state_signature(sig_handle);
                            if sig.name.as_str(context.syntax) == method_name {
                                return Some(sig_handle);
                            }
                        }
                    }
                }
            }
            if let Some(symbol) = context
                .resolved
                .type_symbol(context.dense_index, type_reference)
                && let Some(&(sig_handle, _)) = context
                    .resolved
                    .boundary_members
                    .iter()
                    .find(|&&(_, s)| s == symbol)
            {
                return Some(sig_handle);
            }
            None
        }
        _ => None,
    }
}

pub(in super::super) fn resolve_callback_bound_signature<'a>(
    context: &'a SideTableContext<'a>,
    type_reference: syntax_trees::types::TypeReferenceHandle,
) -> Option<&'a syntax_trees::item::StateSignature> {
    resolve_callback_bound_signature_handle(context, type_reference)
        .map(|handle| context.syntax.items.state_signature(handle))
}

pub(super) fn service_display_name_in_context(
    context: &SideTableContext<'_>,
    service_id: semantic_vocabulary::ServiceId,
) -> String {
    context
        .service_keys
        .get((service_id.get() as usize).saturating_sub(1))
        .and_then(|key| match key {
            super::super::context::ServiceKey::Declaration(owner)
            | super::super::context::ServiceKey::Applied(owner, _) => {
                let item = context.item_for_symbol(owner.raw())?;
                match context.syntax.items.item(item) {
                    syntax_trees::item::Item::Trait(definition) => {
                        Some(definition.name.as_str(context.syntax).to_owned())
                    }
                    _ => None,
                }
            }
            super::super::context::ServiceKey::Intrinsic(service) => {
                Some(service.name().to_owned())
            }
            super::super::context::ServiceKey::Unresolved(_) => None,
        })
        .unwrap_or_else(|| format!("service#{}", service_id.get()))
}

// Verifies that each tagged static callback (`raw_arg & 0x4000_0000 != 0`) does
// not exceed its parameter's authored `reaches` bound; violations are recorded on
// `context.callback_bound_violations` so Stage 06 refuses them with full context.
pub(super) fn check_static_callback_reach_bounds(
    context: &mut SideTableContext<'_>,
    machine_id: MachineId,
    machine_decl: &Machine,
    spec_type_args: &[u32],
) {
    if spec_type_args.is_empty() || machine_decl.type_parameters.is_empty() {
        return;
    }
    let type_params: Vec<_> = context
        .syntax
        .items
        .type_parameters(machine_decl.type_parameters)
        .to_vec();
    for (param, &raw_arg) in type_params.iter().zip(spec_type_args.iter()) {
        if (raw_arg & 0x4000_0000) == 0 {
            continue;
        }
        let syntax_trees::item::TypeParameterKind::Const { type_reference } = param.kind else {
            continue;
        };
        let Some(callback) = super::super::contracts::static_callback(context, raw_arg) else {
            continue;
        };
        let Some(bound_sig) = resolve_callback_bound_signature(context, type_reference) else {
            continue;
        };
        let bound_crashes =
            super::callback_dependencies::state_signature_crash_causes(context.syntax, bound_sig);
        let bound_terminates = bound_sig.terminates_guarantee;
        let bound_suspends = bound_sig.suspends;
        let bound_blocks = bound_sig.blocks;
        let has_authored_bound = !bound_sig.service_reaches.is_empty()
            || !bound_sig.service_reach_keyword_source_spans.is_empty();
        let bound_reaches = bound_sig.service_reaches;
        let callback_reaches = callback.service_reaches;
        let callback_terminates = callback.terminates_guarantee;
        let callback_suspends = callback.suspends;
        let callback_blocks = callback.blocks;
        let mut callback_crashes = [false, false];
        for contract in context
            .syntax
            .items
            .capability_contracts(callback.contracts)
        {
            if let syntax_trees::item::CapabilityContractKind::Crashes { cause, .. } = contract.kind
            {
                match cause {
                    syntax_trees::item::CrashCause::Trap => callback_crashes[0] = true,
                    syntax_trees::item::CrashCause::Abort => callback_crashes[1] = true,
                }
            }
        }
        if let Some(&first_state) = context.syntax.items.state_handles(callback.states).first() {
            let state = context.syntax.items.state(first_state);
            for contract in context.syntax.items.capability_contracts(state.contracts) {
                if let syntax_trees::item::CapabilityContractKind::Crashes { cause, .. } =
                    contract.kind
                {
                    match cause {
                        syntax_trees::item::CrashCause::Trap => callback_crashes[0] = true,
                        syntax_trees::item::CrashCause::Abort => callback_crashes[1] = true,
                    }
                }
            }
        }
        let mut violations: Vec<String> = Vec::new();
        if bound_terminates && !callback_terminates {
            violations.push(
                "selected callback omits `terminates`, and its requirement promises termination"
                    .to_owned(),
            );
        }
        if callback_suspends && !bound_suspends {
            violations.push(
                "selected callback operational contract exceeds its requirement bound: `suspends?`"
                    .to_owned(),
            );
        }
        if callback_blocks && !bound_blocks {
            violations.push(
                "selected callback operational contract exceeds its requirement bound: `blocks?`"
                    .to_owned(),
            );
        }
        let callback_name = callback.name.as_str(context.syntax);
        if bound_sig.type_parameters.is_empty() || !bound_sig.contracts.is_empty() {
            for (cause_index, cause_name) in [(0, "Trap"), (1, "Abort")] {
                if callback_crashes[cause_index] && !bound_crashes[cause_index] {
                    violations.push(format!(
                        "cannot prove the crash guarantee of `{callback_name}`: selected callback crash routes exceed its requirement bound: `crashes? {cause_name}`"
                    ));
                }
            }
        }
        if has_authored_bound && !callback_reaches.is_empty() {
            let upper = context.lower_service_reaches(bound_reaches);
            let actual = context.lower_service_reaches(callback_reaches);
            if let Some(&exceeding) = actual.iter().find(|service| !upper.contains(service)) {
                let service_name = service_display_name_in_context(context, exceeding);
                let limit = if upper.is_empty() {
                    "none".to_owned()
                } else {
                    upper
                        .iter()
                        .map(|&svc| service_display_name_in_context(context, svc))
                        .collect::<Vec<_>>()
                        .join(" + ")
                };
                violations.push(format!(
                    "a selected static callback exceeds its authored reach bound: it reaches `{service_name}` but the requirement permits `{limit}`"
                ));
            }
        }
        for statement in violations {
            if !context
                .callback_bound_violations
                .iter()
                .any(|(_, _, existing)| existing == &statement)
            {
                context.callback_bound_violations.push((
                    machine_id,
                    Some(machine_decl.name.source_span()),
                    statement,
                ));
            }
        }
    }
}
