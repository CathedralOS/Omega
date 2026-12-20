// Transitive program reachability, compressed sparse-row (`ClosedCallEdges`) call graph, builtin atomic preregistration, and symbol/generic-parameter scans.

use super::*;

/// Collects all `MachineSource`s transitively reachable from `entry_specialization` so
/// preloaded bundled `core/` proof-only machines (e.g. `core/math/nat.omg` lemmas) are not
/// lowered into the user module.
pub(super) struct ReachableProgramInfo {
    pub(super) inactive_specs: Vec<bool>, // True for closed-call target specs not yet reached from a live root.
    pub(super) sources: Vec<MachineSource>,
    pub(super) symbols: Vec<u32>,
}

/// Only an operator trait bound to the selected const argument can justify
/// an index equality. Reachability and index matching must agree on its owner.
pub(in crate::side_table_lowering) fn operator_supplier<'syntax>(
    context: &SideTableContext<'syntax>,
    parameter: &syntax_trees::item::TypeParameter,
    argument: u32,
) -> Option<(ItemHandle, &'syntax syntax_trees::item::TraitDefinition)> {
    let syntax = context.syntax;
    let syntax_trees::item::TypeParameterKind::Const { type_reference } = parameter.kind else {
        return None;
    };
    let bound = context
        .resolved
        .type_symbol(context.dense_index, type_reference)?;
    let Item::Trait(definition) = syntax.items.item(context.item_for_symbol(bound.raw())?) else {
        return None;
    };
    if !syntax
        .items
        .state_signatures(definition.machines)
        .iter()
        .any(|&method| syntax.items.state_signature(method).spelling.is_some())
    {
        return None;
    }
    let conformance = context.static_conformance(argument)?;
    context
        .conformance_satisfies_trait(conformance, bound)
        .then_some((conformance, definition))
}

pub(super) fn collect_reachable_machine_sources(
    context: &SideTableContext<'_>,
    entry_spec: Option<SpecId>,
    primary_source_id: Option<source_text::SourceId>,
    all_sources: &[(u32, MachineSource)],
    extra_root_symbols: &[u32],
    provider_conformance_symbols: &[(u32, bool)],
    calling_policy_specs: &[super::super::SideTableCallingPolicySpec],
    seed_primary_file: bool,
) -> ReachableProgramInfo {
    let mut reachable: Vec<MachineSource> = Vec::new();
    let mut worklist: Vec<MachineSource> = Vec::new();
    let mut all_symbols: Vec<u32> = Vec::new();

    let mut seed_source_id = primary_source_id;
    let mut entry_decl_source_id = None;
    if let Some(spec) = entry_spec
        && let Some(entry_row) = context.prepared.specs.get(spec.zero_based_index())
        && let Some(entry_source) =
            context.machine_source_for_symbol(entry_row.declaration_symbol_id)
    {
        reachable.push(entry_source);
        worklist.push(entry_source);
        if let Some(entry_decl) = context.machine_decl(entry_source) {
            let sid = entry_decl.name.source_span().source_id;
            entry_decl_source_id = Some(sid);
            if seed_source_id.is_none() {
                seed_source_id = Some(sid);
            }
        }
        for &argument in context.prepared.specialization_type_args(spec) {
            if let Some(candidate) = context.static_machine_source(argument)
                && !reachable.contains(&candidate)
            {
                reachable.push(candidate);
                worklist.push(candidate);
            }
        }
    }
    // Seed all machines declared in the primary user file so every authored user machine
    // (including uncalled helpers and negative-test targets without `main`) stays checked.
    // Even when an explicit compile-time entry is selected, seed proof laws declared in
    // the entry's source file so their mathematical carriers are checked and published.
    if seed_source_id.is_some() || entry_decl_source_id.is_some() {
        for &(_, candidate) in all_sources {
            if let Some(cand_decl) = context.machine_decl(candidate) {
                let cand_sid = cand_decl.name.source_span().source_id;
                let in_primary = seed_primary_file && seed_source_id == Some(cand_sid);
                let is_user_product_file = context.sources.is_some_and(|sources| {
                    sources.get(cand_sid).is_some_and(|file| {
                        file.origin == source_admission::SourceOrigin::User
                            && file.dependency_scope == source_provenance::DependencyScope::Product
                    })
                });
                let is_entry_file_law = (seed_source_id == Some(cand_sid)
                    || entry_decl_source_id == Some(cand_sid)
                    || is_user_product_file)
                    && (super::super::structural_laws::has_mathematical_obligation(
                        context, cand_decl,
                    ) || (!context.indexed.records.is_empty()
                        && super::super::indexed::is_theorem(context, cand_decl)));
                if (in_primary || is_entry_file_law) && !reachable.contains(&candidate) {
                    reachable.push(candidate);
                    worklist.push(candidate);
                }
            }
        }
    }
    // Seed any explicitly requested extra root symbols (e.g. target entry calling policies
    // or constant initializers referencing callable machines).
    for &extra_symbol in extra_root_symbols {
        if let Some(extra_source) = context.machine_source_for_symbol(extra_symbol) {
            if !reachable.contains(&extra_source) {
                reachable.push(extra_source);
                worklist.push(extra_source);
            }
        } else if let Some(item) = context.item_for_symbol(extra_symbol)
            && let Item::Const(constant) = context.syntax.items.item(item)
        {
            let mut const_refs = Vec::new();
            collect_machine_refs_in_expr(context, constant.value(), &mut const_refs);
            let mut cursor = 0;
            while let Some(&sym) = const_refs.get(cursor) {
                cursor += 1;
                if let Some(target) = context.machine_source_for_symbol(sym) {
                    if !reachable.contains(&target) {
                        reachable.push(target);
                        worklist.push(target);
                    }
                } else if let Some(next_item) = context.item_for_symbol(sym)
                    && let Item::Const(next_const) = context.syntax.items.item(next_item)
                {
                    collect_machine_refs_in_expr(context, next_const.value(), &mut const_refs);
                }
            }
        }
    }
    for spec in calling_policy_specs {
        if let Some(policy_source) =
            context.machine_source_for_symbol(spec.policy_member_symbol.raw())
            && !reachable.contains(&policy_source)
        {
            reachable.push(policy_source);
            worklist.push(policy_source);
        }
    }
    // Explicit providers are roots. A dependency default enters the worklist
    // when its service is used, including from another provider.
    let mut default_methods = Vec::new();
    let mut register =
        |explicit: bool,
         candidate: MachineSource,
         requirement: Option<super::super::BoundaryRequirement>| {
            if explicit {
                if !reachable.contains(&candidate) {
                    reachable.push(candidate);
                    worklist.push(candidate);
                }
            } else if let Some(requirement) = requirement
                && let Some(member) = context.resolved.boundary_member(requirement.signature)
            {
                default_methods.push((member.raw(), candidate));
            }
        };
    for method in &context.selected_provider_methods {
        register(
            method.explicit,
            MachineSource::Item(method.implementation),
            Some(method.requirement),
        );
    }
    for &(conformance_symbol, explicit) in provider_conformance_symbols {
        let Some(item) = context.item_for_symbol(conformance_symbol) else {
            continue;
        };
        for &(_, candidate) in all_sources {
            if candidate.conformance() != Some(item) {
                continue;
            }
            let requirement = context
                .machine_decl(candidate)
                .and_then(|machine| match candidate {
                    MachineSource::ConformanceMember { member_index, .. } => context
                        .boundary_requirement_for_member(
                            item,
                            conformance_symbol,
                            member_index,
                            machine.name.as_str(context.syntax),
                        ),
                    MachineSource::Item(_) | MachineSource::TraitDefault { .. } => {
                        context.boundary_requirement(item, machine.name.as_str(context.syntax))
                    }
                });
            register(explicit, candidate, requirement);
        }
    }
    for sel in context.prepared_provider_selections {
        if !sel.selected {
            continue;
        }
        for &(_, target_sym) in &sel.member_overrides {
            if let Some(candidate) = context.machine_source_for_symbol(target_sym) {
                register(true, candidate, None);
            }
        }
    }
    // Seed monomorphic operator machines (`machine == ...`) and data cleanup machines
    // (`data T dropped by drop_t`) so they are not pruned as unreachable when lowering
    // from an explicit entry specialization.
    let mut cleanup_symbols: Vec<_> = context
        .syntax
        .root_items()
        .filter_map(|item| {
            let Item::Data(definition) = item else {
                return None;
            };
            let member = definition.cleanup_selection.as_ref()?.path.last()?;
            context
                .resolved
                .static_machine_argument(member.source_span())
        })
        .collect();
    // Also seed zero-argument machines referenced in fixed-array length expressions
    // on authored data declarations (e.g. `bytes: [u8; extent()]`).
    for extent_sym in collect_array_extent_machine_symbols_in_root_items(context) {
        if !cleanup_symbols.contains(&extent_sym) {
            cleanup_symbols.push(extent_sym);
        }
    }
    for &(symbol, candidate) in all_sources {
        if let Some(cand_decl) = context.machine_decl(candidate)
            && cand_decl.type_parameters.is_empty()
            && !reachable.contains(&candidate)
        {
            let is_operator_in_primary = cand_decl.spelling.is_some()
                && (cand_decl.is_public
                    || seed_source_id
                        .is_none_or(|sid| cand_decl.name.source_span().source_id == sid));
            let is_cleanup = cleanup_symbols
                .iter()
                .any(|cleanup| cleanup.raw() == symbol);
            if is_operator_in_primary || is_cleanup {
                reachable.push(candidate);
                worklist.push(candidate);
            }
        }
    }

    if reachable.is_empty() {
        return ReachableProgramInfo {
            inactive_specs: Vec::new(),
            sources: if seed_primary_file {
                all_sources.iter().map(|&(_, src)| src).collect()
            } else {
                Vec::new()
            },
            symbols: Vec::new(),
        };
    }

    let enqueue = |src: MachineSource,
                   reachable: &mut Vec<MachineSource>,
                   worklist: &mut Vec<MachineSource>| {
        if !reachable.contains(&src) {
            reachable.push(src);
            worklist.push(src);
        }
    };

    // A primary helper retained for checking may have received an imported
    // callback only through a now-folded initializer.
    if seed_primary_file {
        let selected_source = |spec| {
            let declaration = context.prepared.specialization(spec)?;
            context.machine_source_for_symbol(declaration.declaration_symbol_id)
        };
        for &(callee, _, callback) in &context.prepared.initializer_callbacks {
            if let Some(helper) = selected_source(callee)
                && reachable.contains(&helper)
                && let Some(target) = selected_source(callback)
            {
                enqueue(target, &mut reachable, &mut worklist);
            }
        }
    }

    // A closed generic call names its specialization even when there are no
    // default providers. Follow that edge instead of guessing a callee by name.
    let count = if context.prepared.closed_calls.is_empty() {
        0
    } else {
        context.prepared.specialization_count()
    };
    let mut visited = vec![false; count];
    let mut inactive_specs = vec![false; count];
    let edges = ClosedCallEdges::from_edges(
        count,
        context.prepared.closed_calls.iter().filter_map(|call| {
            let prepared_source::side_table::PreparedCallTarget::Machine { spec_id } = call.target
            else {
                return None;
            };
            Some((
                call.caller_spec.zero_based_index(),
                spec_id.zero_based_index(),
            ))
        }),
        &mut inactive_specs,
    );
    let mut pending: Vec<usize> = Vec::new();
    let mut referenced_symbols: Vec<u32> = Vec::new();
    while let Some(source) = worklist.pop() {
        let Some(machine_decl) = context.machine_decl(source) else {
            continue;
        };
        // Only follow concrete dispatch edges from a live application. In
        // particular, a shared generic helper may have other specializations
        // for defaults selected by entirely different target packages.
        pending.clear();
        if !inactive_specs.is_empty() {
            for (slot, spec) in context.prepared.specs.iter().enumerate() {
                // Only a default-provider roster splits one source across
                // competing targets. Otherwise every prepared application of
                // the reachable source contributes its closed calls.
                if (default_methods.is_empty()
                    || spec.type_args.is_empty()
                    || !inactive_specs[slot]
                    || Some(SpecId::from_zero_based(slot)) == entry_spec)
                    && context.machine_source_for_symbol(spec.declaration_symbol_id) == Some(source)
                {
                    pending.push(slot);
                }
            }
        }
        // Any static callback machine passed by symbol in a specialization of this
        // reachable machine (e.g. `scalar_bound::<inspect>`, `compact_length_field::<Measure, Write>`)
        // is reachable from this machine.
        for spec_slot in 0..context.prepared.specialization_count() {
            let spec_id = SpecId::from_zero_based(spec_slot);
            let spec_entry = context.prepared.specs[spec_slot];
            if (!default_methods.is_empty()
                && !inactive_specs.is_empty()
                && !spec_entry.type_args.is_empty()
                && inactive_specs[spec_slot]
                && Some(spec_id) != entry_spec)
                || context.machine_source_for_symbol(spec_entry.declaration_symbol_id)
                    != Some(source)
            {
                continue;
            }
            // A generic call through an implementation binder names a trait
            // requirement in the syntax. Preparation knows the selected member
            // separately for each specialization of the reachable caller.
            if !spec_entry.type_args.is_empty() {
                for local_index in 0..spec_entry.body_expression_count {
                    if let Some(prepared_source::side_table::PreparedCallTarget::Machine {
                        spec_id: target,
                    }) = context.prepared.closed_call_target(spec_id, local_index)
                        && let Some(target) = context.prepared.specialization(target)
                        && let Some(
                            member @ (MachineSource::ConformanceMember { .. }
                            | MachineSource::TraitDefault { .. }),
                        ) = context.machine_source_for_symbol(target.declaration_symbol_id)
                    {
                        enqueue(member, &mut reachable, &mut worklist);
                    }
                }
            }
            let parameters = context
                .syntax
                .items
                .type_parameters(machine_decl.type_parameters);
            for (position, &raw_arg) in context
                .prepared
                .specialization_type_args(spec_id)
                .iter()
                .enumerate()
            {
                // Even erased operator calls need the selected supplier's law checked.
                if let Some((selected, _)) = parameters
                    .get(position)
                    .and_then(|parameter| operator_supplier(context, parameter, raw_arg))
                {
                    for &(_, candidate) in all_sources {
                        if matches!(candidate, MachineSource::ConformanceMember { conformance_item, .. }
                            if conformance_item == selected)
                        {
                            enqueue(candidate, &mut reachable, &mut worklist);
                        }
                    }
                }
                if let Some(candidate) = context.static_machine_source(raw_arg) {
                    enqueue(candidate, &mut reachable, &mut worklist);
                }
            }
        }
        // Any nested machine declared directly inside a reachable machine is potentially reachable.
        for nested_handle in machine_decl.nested_machines.handles() {
            if matches!(context.syntax.items.item(nested_handle), Item::Machine(_)) {
                enqueue(
                    MachineSource::Item(nested_handle),
                    &mut reachable,
                    &mut worklist,
                );
            }
        }
        // Inside an instantiated trait default or conformance member, bare sibling
        // calls (e.g. `base()` inside `Metric::doubled`) target the enclosing
        // conformance's selected machines and sibling members.
        if let MachineSource::ConformanceMember {
            conformance_item, ..
        }
        | MachineSource::TraitDefault {
            conformance_item, ..
        } = source
            && let Item::Conformance(conformance) = context.syntax.items.item(conformance_item)
            && let Some(conf_sym) = context
                .resolved
                .item_symbol(context.dense_index, conformance_item)
        {
            for (member_index, member) in context
                .syntax
                .items
                .conformance_members(conformance.members)
                .iter()
                .enumerate()
            {
                if let syntax_trees::item::ConformanceMember::Selection { .. } = member
                    && let Some(selected) = context
                        .resolved
                        .conformance_member_symbol(conf_sym.raw(), member_index)
                        .and_then(|member_sym| context.resolved.selected_machine(member_sym))
                    && let Some(target) = context.machine_source_for_symbol(selected.raw())
                {
                    enqueue(target, &mut reachable, &mut worklist);
                }
            }
            for &(_, candidate) in all_sources {
                if matches!(
                    candidate,
                    MachineSource::ConformanceMember {
                        conformance_item: ci,
                        ..
                    } | MachineSource::TraitDefault {
                        conformance_item: ci,
                        ..
                    } if ci == conformance_item
                ) {
                    enqueue(candidate, &mut reachable, &mut worklist);
                }
            }
        }
        referenced_symbols.clear();

        for state in (0..).map_while(|index| context.machine_state(source, index)) {
            for &stmt_handle in context.syntax.items.statements(state.statements) {
                collect_machine_refs_in_stmt(context, stmt_handle, &mut referenced_symbols);
            }
        }

        // Lowering unfolds non-folded constants at their uses. Follow those
        // dependencies once, including a constant referenced by another one.
        let mut cursor = 0;
        while let Some(&sym) = referenced_symbols.get(cursor) {
            cursor += 1;
            if all_symbols.contains(&sym) {
                continue;
            }
            all_symbols.push(sym);
            referenced_symbols.extend(
                context
                    .checked_numeric
                    .iter()
                    .filter(|row| row.requirement == sym)
                    .map(|row| row.implementation),
            );
            for &(member, implementation) in &default_methods {
                if member == sym {
                    enqueue(implementation, &mut reachable, &mut worklist);
                }
            }
            if let Some(target) = context.machine_source_for_symbol(sym) {
                enqueue(target, &mut reachable, &mut worklist);
            } else if let Some(item) = context.item_for_symbol(sym)
                && let Item::Const(constant) = context.syntax.items.item(item)
                && context.prepared.symbol_const_value(sym).is_none()
            {
                let value = constant.value();
                if !inactive_specs.is_empty() {
                    pending.extend(
                        context
                            .prepared
                            .initializer_callees(sym)
                            .map(SpecId::zero_based_index),
                    );
                }
                // The initializer has its own lexical scope. Only carry
                // resolved symbols into the referencing machine's closure.
                collect_machine_refs_in_expr(context, value, &mut referenced_symbols);
            }
        }
        while let Some(slot) = pending.pop() {
            if std::mem::replace(&mut visited[slot], true) {
                continue;
            }
            inactive_specs[slot] = false;
            for &next_raw in edges.targets_for(slot) {
                let next = next_raw as usize;
                pending.push(next);
                let symbol = context.prepared.specs[next].declaration_symbol_id;
                if let Some(target) = context.machine_source_for_symbol(symbol) {
                    enqueue(target, &mut reachable, &mut worklist);
                }
            }
        }
    }

    // Prepared calls may reach a provider implementation directly. Its
    // declared requirement still owns the contract and any issuer routes.
    for (member, implementation) in default_methods {
        if reachable.contains(&implementation) && !all_symbols.contains(&member) {
            all_symbols.push(member);
        }
    }
    ReachableProgramInfo {
        inactive_specs,
        sources: reachable,
        symbols: all_symbols,
    }
}

// Compressed sparse-row adjacency list over Stage 04 specialization slots.
pub(super) struct ClosedCallEdges {
    offsets: Vec<u32>, // Length `spec_count + 1`; `offsets[s]..offsets[s + 1]` slices `targets`.
    targets: Vec<u32>, // Flat callee `SpecId` zero-based indices.
}

impl ClosedCallEdges {
    pub(super) fn from_edges<I>(spec_count: usize, edges: I, inactive_specs: &mut [bool]) -> Self
    where
        I: Iterator<Item = (usize, usize)> + Clone,
    {
        if spec_count == 0 {
            return Self {
                offsets: Vec::new(),
                targets: Vec::new(),
            };
        }
        let mut offsets = vec![0u32; spec_count + 1];
        for (caller, next) in edges.clone() {
            if caller < spec_count {
                offsets[caller + 1] += 1;
            }
            if let Some(slot) = inactive_specs.get_mut(next) {
                *slot = true;
            }
        }
        let mut total = 0u32;
        for count in &mut offsets[1..] {
            total += *count;
            *count = total;
        }
        let mut targets = vec![0u32; total as usize];
        for (caller, next) in edges {
            if caller < spec_count {
                let pos = offsets[caller] as usize;
                targets[pos] = next as u32;
                offsets[caller] = (pos + 1) as u32;
            }
        }
        offsets.copy_within(0..spec_count, 1);
        offsets[0] = 0;
        Self { offsets, targets }
    }

    pub(super) fn targets_for(&self, slot: usize) -> &[u32] {
        let Some(&start) = self.offsets.get(slot) else {
            return &[];
        };
        let Some(&end) = self.offsets.get(slot + 1) else {
            return &[];
        };
        &self.targets[start as usize..end as usize]
    }
}

pub(super) fn collect_machine_refs_in_stmt(
    context: &SideTableContext<'_>,
    stmt_handle: syntax_trees::statement::StatementHandle,
    symbols: &mut Vec<u32>,
) {
    use syntax_trees::statement::{StatementNode, TransitionGuardNode};
    if !stmt_handle.is_valid() {
        return;
    }
    match context.syntax.statements.statement(stmt_handle) {
        StatementNode::LocalData(local) => {
            collect_machine_refs_in_expr(context, local.initial_value, symbols);
        }
        StatementNode::Assignment(assignment) => {
            collect_machine_refs_in_expr(context, assignment.target, symbols);
            collect_machine_refs_in_expr(context, assignment.value, symbols);
        }
        StatementNode::Call(call) => {
            collect_machine_refs_in_expr(context, call.expression, symbols);
        }
        StatementNode::ProofOutputBindingStatement(proof_stmt) => {
            collect_machine_refs_in_expr(context, proof_stmt.call, symbols);
        }
        StatementNode::Expression(expr) => {
            collect_machine_refs_in_expr(context, *expr, symbols);
        }
        StatementNode::Transition(transition) => {
            if let TransitionGuardNode::When(expr) = transition.guard {
                collect_machine_refs_in_expr(context, expr, symbols);
            }
            if let Some(expr) = context
                .syntax
                .statements
                .transition_target(transition.target)
                .expression()
            {
                collect_machine_refs_in_expr(context, expr, symbols);
            }
        }
        StatementNode::Dispatch(dispatch_handle) => {
            let dispatch = context.syntax.statements.dispatch(*dispatch_handle);
            for &subject in context
                .syntax
                .statements
                .expression_handles(dispatch.subjects)
            {
                collect_machine_refs_in_expr(context, subject, symbols);
            }
            for arm in &dispatch.arms {
                for pattern in &arm.patterns {
                    collect_machine_refs_in_pattern(context, pattern.pattern, symbols);
                }
                if let TransitionGuardNode::When(expr) = arm.guard {
                    collect_machine_refs_in_expr(context, expr, symbols);
                }
                if let Some(expr) = context
                    .syntax
                    .statements
                    .transition_target(arm.target)
                    .expression()
                {
                    collect_machine_refs_in_expr(context, expr, symbols);
                }
            }
        }
        StatementNode::AuthoredAssembly(authored_handle) => {
            let authored = context
                .syntax
                .statements
                .authored_assembly(*authored_handle);
            let asm_source_id = authored.source_span.source_id;
            for (_, reg_expr) in &authored.registers {
                collect_machine_refs_in_expr(context, *reg_expr, symbols);
            }
            for block in &authored.blocks {
                for instr in &block.instructions {
                    if let syntax_trees::statement::AssemblyOperands::Expressions(ref operands) =
                        instr.operands
                    {
                        for &operand in operands.as_ref() {
                            collect_machine_refs_in_expr(context, operand, symbols);
                            if operand.is_valid()
                                && let syntax_trees::expression::ExpressionNode::Name {
                                    members,
                                    application: None,
                                } = context.syntax.expressions.expression(operand)
                                && let [ident] =
                                    context.syntax.expressions.identifier_path_members(*members)
                            {
                                let target_name = ident.as_str(context.syntax);
                                for &root_item in context.syntax.root_item_handles() {
                                    if let Item::Machine(machine) =
                                        context.syntax.items.item(root_item)
                                        && machine.name.source_span().source_id == asm_source_id
                                        && machine.name.as_str(context.syntax) == target_name
                                        && let Some(sym) = context
                                            .resolved
                                            .item_symbol(context.dense_index, root_item)
                                    {
                                        symbols.push(sym.raw());
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        _ => {}
    }
}

pub(super) fn collect_machine_refs_in_pattern(
    context: &SideTableContext<'_>,
    pattern: syntax_trees::expression::MatchPattern,
    symbols: &mut Vec<u32>,
) {
    use syntax_trees::expression::{MatchFieldAction, MatchPattern};
    match pattern {
        MatchPattern::Wildcard => {}
        MatchPattern::Value(value) => {
            collect_machine_refs_in_expr(context, value, symbols);
        }
        MatchPattern::Destructure(pattern) => {
            for field in context.syntax.expressions.match_fields(pattern.fields) {
                if let MatchFieldAction::Equal(value) = field.action {
                    collect_machine_refs_in_expr(context, value, symbols);
                }
            }
            collect_machine_refs_in_expr(context, pattern.guard, symbols);
        }
    }
}

pub(super) fn collect_machine_refs_in_expr(
    context: &SideTableContext<'_>,
    expr_handle: syntax_trees::expression::ExpressionHandle,
    symbols: &mut Vec<u32>,
) {
    use syntax_trees::expression::ExpressionNode;
    if !expr_handle.is_valid() {
        return;
    }
    // These routes consume a declaration or feature case directly. There
    // is no executable call to the core signature or to its operand.
    if matches!(
        context
            .resolved
            .call_route_for_expression(context.dense_index, expr_handle)
            .map(|route| route.kind),
        Some(
            symbol_resolved_trees::side_table::CallRouteKind::InstalledBuild(_)
                | symbol_resolved_trees::side_table::CallRouteKind::CpuSupports(_)
        )
    ) {
        return;
    }
    if let Some(slot) = context.dense_index.expression_slot(expr_handle)
        && let Some(default) = context.typed.trait_default_call(slot)
    {
        symbols.push(
            prepared_source::side_table::encode_conformance_method_symbol(
                default.conformance_symbol,
                default.member_index as usize,
            ),
        );
    } else if let Some(slot) = context.dense_index.expression_slot(expr_handle)
        && let Some(call_sym) = context.typed.call_target_for_expression(slot)
    {
        symbols.push(call_sym);
    } else if let Some(sym) = context.effective_expression_symbol(None, expr_handle) {
        symbols.push(sym.raw());
    }
    match context.syntax.expressions.expression(expr_handle) {
        ExpressionNode::Call(call) => {
            if let Some(operation) = super::super::build_ops::designated_call(context, expr_handle)
            {
                if let Some((_, encoder)) =
                    super::super::build_ops::exclusion_encoder(context, operation)
                {
                    // Enum exclusions evaluate their value and call the installed encoder.
                    symbols.push(encoder);
                    for &argument in context
                        .syntax
                        .expressions
                        .expression_handles(call.arguments)
                    {
                        collect_machine_refs_in_expr(context, argument, symbols);
                    }
                    return;
                }
                // Designated `Build::*` operations name product declarations as
                // Build metadata (`scoped_execution.md`); never pull product
                // machines into Build-time reachability.
                if let Some(&builder_arg) = context
                    .syntax
                    .expressions
                    .expression_handles(call.arguments)
                    .first()
                {
                    collect_machine_refs_in_expr(context, builder_arg, symbols);
                }
                return;
            }
            let mut record_static_arg =
                |argument: &syntax_trees::expression::StaticMachineArgument| {
                    if let Some(name) = argument.path.last()
                        && let Some(machine) =
                            context.resolved.static_machine_argument(name.source_span())
                    {
                        symbols.push(machine.raw());
                    }
                };
            for arg in &call.machine_arguments {
                record_static_arg(arg);
            }
            if call.callee.is_valid()
                && let ExpressionNode::Name {
                    application: Some(app),
                    ..
                } = context.syntax.expressions.expression(call.callee)
            {
                for arg in &app.arguments {
                    record_static_arg(arg);
                }
            }
            collect_machine_refs_in_expr(context, call.receiver, symbols);
            collect_machine_refs_in_expr(context, call.callee, symbols);
            for &arg in context
                .syntax
                .expressions
                .expression_handles(call.arguments)
            {
                collect_machine_refs_in_expr(context, arg, symbols);
            }
        }
        ExpressionNode::Binary(bin) => {
            collect_machine_refs_in_expr(context, bin.left, symbols);
            collect_machine_refs_in_expr(context, bin.right, symbols);
        }
        ExpressionNode::Unary(unary) => {
            collect_machine_refs_in_expr(context, unary.operand, symbols);
        }
        ExpressionNode::Cast(cast) => {
            use numerics::intrinsics::{NumericIntrinsic, NumericType};
            let numeric = |id| match id {
                TypeId::F32 => Some(NumericType::F32),
                TypeId::F64 => Some(NumericType::F64),
                _ => semantic_vocabulary::fixed_integer_type(context.integer_type(id)?)
                    .ok()
                    .map(NumericType::Integer),
            };
            if let Some(source) = context
                .effective_expression_type(None, cast.value)
                .and_then(numeric)
                && let Some(target) = context
                    .effective_expression_type(None, expr_handle)
                    .and_then(numeric)
                && (source.is_float() || target.is_float())
                && let Ok(path) = terminal_semantics::numeric_primitives::declaration_path(
                    NumericIntrinsic::Conversion {
                        source,
                        target,
                        domain: numerics::arithmetic::ArithmeticDomain::Exact,
                    },
                )
            {
                let mut declarations =
                    context
                        .syntax
                        .root_item_handles()
                        .iter()
                        .filter_map(|&item| {
                            let Item::Machine(machine) = context.syntax.root_item(item) else {
                                return None;
                            };
                            (machine.boundary
                                && context
                                    .resolved
                                    .core_float_operation_sources
                                    .contains(&machine.name.source_span().source_id)
                                && machine.name.as_str(context.syntax) == path)
                                .then(|| context.resolved.item_symbol(context.dense_index, item))
                                .flatten()
                        });
                if let (Some(declaration), None) = (declarations.next(), declarations.next()) {
                    symbols.push(declaration.raw());
                }
            }
            collect_machine_refs_in_expr(context, cast.value, symbols);
        }
        ExpressionNode::Borrow(borrow) => {
            collect_machine_refs_in_expr(context, borrow.target, symbols);
        }
        ExpressionNode::Member(member) => {
            collect_machine_refs_in_expr(context, member.receiver, symbols);
        }
        ExpressionNode::Indexed(indexed) => {
            collect_machine_refs_in_expr(context, indexed.collection, symbols);
            collect_machine_refs_in_expr(context, indexed.index, symbols);
        }
        ExpressionNode::ArrayLiteral(elements) => {
            for &elem in context.syntax.expressions.expression_handles(*elements) {
                collect_machine_refs_in_expr(context, elem, symbols);
            }
        }
        ExpressionNode::StructLiteral(lit) => {
            for field in context.syntax.expressions.struct_fields(lit.fields) {
                collect_machine_refs_in_expr(context, field.value, symbols);
            }
        }
        ExpressionNode::Block(block) => {
            for &stmt in context.syntax.statements.block_statements(block.statements) {
                collect_machine_refs_in_stmt(context, stmt, symbols);
            }
            collect_machine_refs_in_expr(context, block.tail, symbols);
        }
        ExpressionNode::Match(match_expr) => {
            for &capture_handle in context.syntax.expressions.match_captures(*match_expr) {
                let capture = context.syntax.expressions.match_subject(capture_handle);
                collect_machine_refs_in_expr(context, capture.subject, symbols);
            }
            for arm in context.syntax.expressions.match_arms(match_expr.arms) {
                for &pattern in context.syntax.expressions.match_patterns(arm.patterns) {
                    collect_machine_refs_in_pattern(context, pattern, symbols);
                }
                collect_machine_refs_in_expr(context, arm.guard, symbols);
                collect_machine_refs_in_expr(context, arm.value, symbols);
            }
        }
        ExpressionNode::Membership(membership) => {
            collect_machine_refs_in_expr(context, membership.value, symbols);
        }
        ExpressionNode::Range(range) => {
            collect_machine_refs_in_expr(context, range.start, symbols);
            collect_machine_refs_in_expr(context, range.end, symbols);
        }
        ExpressionNode::RequirementBinding(binding) if binding.machine.is_valid() => {
            collect_machine_refs_in_expr(context, binding.machine, symbols);
        }
        _ => {}
    }
}

// Strips `CrashCause::Abort` from a conformance member's authored crash ceiling
// when its trait requirement does not permit `Abort`, forcing Stage 06 to prove
// the conformer never aborts.
pub(super) fn restrict_conformance_member_crash_ceiling(
    context: &SideTableContext<'_>,
    machine_id: MachineId,
    conformance_item: ItemHandle,
    method_name: &str,
    member_crashes: &mut CrashCeiling,
    source: crate::SourceOrigin,
) -> Checked<()> {
    let CrashCeiling::Authored(routes) = member_crashes else {
        return Ok(());
    };
    let member_allows_abort = routes
        .iter()
        .any(|bucket| bucket.cause == semantic_vocabulary::CrashCause::Abort);
    if !member_allows_abort {
        return Ok(());
    }
    let owner = context
        .conformance_owner(conformance_item)
        .and_then(|symbol| context.item_for_symbol(symbol.raw()))
        .ok_or_else(|| crate::reject(machine_id, source, "missing trait for crash ceiling"))?;
    let Item::Trait(trait_def) = context.syntax.items.item(owner) else {
        return Err(crate::reject(
            machine_id,
            source,
            "invalid trait for crash ceiling",
        ));
    };
    for &sig_handle in context.syntax.items.state_signatures(trait_def.machines) {
        let state_sig = context.syntax.items.state_signature(sig_handle);
        if state_sig.name.as_str(context.syntax) != method_name {
            continue;
        }
        let req_allows_abort = context
            .syntax
            .items
            .capability_contracts(state_sig.contracts)
            .iter()
            .any(|contract| {
                matches!(
                    contract.kind,
                    syntax_trees::item::CapabilityContractKind::Crashes {
                        cause: syntax_trees::item::CrashCause::Abort,
                        ..
                    }
                )
            });
        if !req_allows_abort {
            routes.retain(|bucket| bucket.cause != semantic_vocabulary::CrashCause::Abort);
        }
    }
    Ok(())
}

pub(super) fn builtin_atomic_cell_for_name(name: &str) -> Option<AtomicCellType> {
    use semantic_vocabulary::{IntegerSign, IntegerType};
    match name {
        "AtomicBool" => Some(AtomicCellType::Boolean),
        "AtomicI8" => IntegerType::new(IntegerSign::Signed, 8)
            .ok()
            .map(AtomicCellType::Integer),
        "AtomicI16" => IntegerType::new(IntegerSign::Signed, 16)
            .ok()
            .map(AtomicCellType::Integer),
        "AtomicI32" => IntegerType::new(IntegerSign::Signed, 32)
            .ok()
            .map(AtomicCellType::Integer),
        "AtomicI64" => IntegerType::new(IntegerSign::Signed, 64)
            .ok()
            .map(AtomicCellType::Integer),
        "AtomicU8" => IntegerType::new(IntegerSign::Unsigned, 8)
            .ok()
            .map(AtomicCellType::Integer),
        "AtomicU16" => IntegerType::new(IntegerSign::Unsigned, 16)
            .ok()
            .map(AtomicCellType::Integer),
        "AtomicU32" => IntegerType::new(IntegerSign::Unsigned, 32)
            .ok()
            .map(AtomicCellType::Integer),
        "AtomicU64" => IntegerType::new(IntegerSign::Unsigned, 64)
            .ok()
            .map(AtomicCellType::Integer),
        "AtomicU128" => IntegerType::new(IntegerSign::Unsigned, 128)
            .ok()
            .map(AtomicCellType::Integer),
        _ => None,
    }
}

pub(super) fn preregister_builtin_atomic_in_type_ref(
    context: &mut SideTableContext<'_>,
    type_ref: syntax_trees::types::TypeReferenceHandle,
) {
    if !type_ref.is_valid() {
        return;
    }
    let syntax_trees::types::TypeReferenceNode::Named(ident) =
        context.syntax.type_references.type_reference(type_ref)
    else {
        return;
    };
    let name = ident.as_str(context.syntax);
    let Some(cell) = builtin_atomic_cell_for_name(name) else {
        return;
    };
    let Some(type_id) = context.type_reference_type(type_ref) else {
        return;
    };
    let Some(row) = context.typed.type_pool.row(type_id) else {
        return;
    };
    if row.kind != typed_trees::side_table::TypeKind::Data {
        return;
    }
    let symbol_id = row.data_first;
    if symbol_id == 0
        || context.record_for_symbol(symbol_id).is_some()
        || context.item_for_symbol(symbol_id).is_some()
    {
        return;
    }
    let record_id = context.records.push(RecordType {
        multiplicity: terminal_psi::StructuralMultiplicity::Affine,
        cleanup: None,
        identity: name.to_owned(),
        shape: StorageShape::AtomicCell(cell, crate::body::Qualification::NONE),
        requires: Vec::new(),
        authored_layout: None,
        has_erased_lifetimes: false,
        erased: Vec::new(),
    });
    context.bind_symbol_record(symbol_id, record_id);
    context.record_metadata.push(LoweredRecordMetadata {
        owner: None,
        field_names: Vec::new(),
        case_names: Vec::new(),
        case_field_names: Default::default(),
    });
}

pub(super) fn preregister_builtin_atomic_records(context: &mut SideTableContext<'_>) {
    // Visit every typed reference in the frozen syntax arena so builtin atomic
    // shorthands lower uniformly across locals, fields, variant payloads,
    // signatures, aliases, arrays, slices, references, and generic arguments.
    let dense_index = context.dense_index;
    for (_, type_ref) in dense_index.type_references.handles() {
        preregister_builtin_atomic_in_type_ref(context, type_ref);
    }
    // Also record builtin generic owner symbols (`Atomic<T>`, `u<N>`, `i<N>`)
    // that have no user `Item::Data` declaration.
    use symbol_resolved_trees::side_table::IntrinsicDeclaration as Intrinsic;
    for &(owner, kind) in &context.resolved.intrinsics {
        match kind {
            Intrinsic::Atomic => context.register_builtin_atomic_generic_symbol(owner.raw()),
            Intrinsic::Unsigned => context.register_builtin_unsigned_width_symbol(owner.raw()),
            Intrinsic::Signed => context.register_builtin_signed_width_symbol(owner.raw()),
            _ => {}
        }
    }
}

pub(super) fn type_id_references_any_symbol(
    context: &SideTableContext<'_>,
    type_id: TypeId,
    symbols: &[u32],
) -> bool {
    type_id_references_any_symbol_depth(context, type_id, symbols, 0)
}

pub(super) fn type_id_references_any_symbol_depth(
    context: &SideTableContext<'_>,
    type_id: TypeId,
    symbols: &[u32],
    depth: usize,
) -> bool {
    if depth > 32 {
        return false;
    }
    let Some(row) = context.typed.type_pool.row(type_id) else {
        return false;
    };
    match row.kind {
        typed_trees::side_table::TypeKind::Data => symbols.contains(&row.data_first),
        typed_trees::side_table::TypeKind::Reference
        | typed_trees::side_table::TypeKind::Slice
        | typed_trees::side_table::TypeKind::Array => {
            TypeId::new(row.data_first).is_some_and(|inner| {
                type_id_references_any_symbol_depth(context, inner, symbols, depth + 1)
            })
        }
        typed_trees::side_table::TypeKind::Tuple => context
            .typed
            .type_pool
            .arguments_slice(row.data_first, row.data_second)
            .iter()
            .filter_map(|&raw| TypeId::new(raw))
            .any(|inner| type_id_references_any_symbol_depth(context, inner, symbols, depth + 1)),
        typed_trees::side_table::TypeKind::GenericInstance => {
            symbols.contains(&row.data_first)
                || context
                    .typed
                    .type_pool
                    .arguments_slice(row.data_second, row.data_third)
                    .iter()
                    .filter_map(|&raw| TypeId::new(raw))
                    .any(|inner| {
                        type_id_references_any_symbol_depth(context, inner, symbols, depth + 1)
                    })
        }
        _ => false,
    }
}

pub(super) fn machine_references_skipped_data(
    context: &SideTableContext<'_>,
    machine_decl: &Machine,
    skipped_data_symbols: &[u32],
) -> bool {
    for &state_handle in context.syntax.items.state_handles(machine_decl.states) {
        let state = context.syntax.items.state(state_handle);
        for &param_handle in context.syntax.items.state_parameters(state.parameters) {
            let param = context.syntax.items.state_parameter(param_handle);
            if let Some(ty) = context.type_reference_type(param.type_reference)
                && type_id_references_any_symbol(context, ty, skipped_data_symbols)
            {
                return true;
            }
        }
        if state.return_type.is_valid()
            && let Some(ty) = context.type_reference_type(state.return_type)
            && type_id_references_any_symbol(context, ty, skipped_data_symbols)
        {
            return true;
        }
    }
    false
}

pub(super) fn type_id_has_uninstantiated_generic_param(
    context: &SideTableContext<'_>,
    type_id: TypeId,
    spec_type_args: &[u32],
) -> bool {
    type_id_has_uninstantiated_generic_param_depth(context, type_id, spec_type_args, 0)
}

pub(super) fn type_id_has_uninstantiated_generic_param_depth(
    context: &SideTableContext<'_>,
    type_id: TypeId,
    spec_type_args: &[u32],
    depth: usize,
) -> bool {
    if depth > 32 {
        return false;
    }
    let Some(row) = context.typed.type_pool.row(type_id) else {
        return false;
    };
    match row.kind {
        typed_trees::side_table::TypeKind::GenericParam => spec_type_args
            .get(row.data_second as usize)
            .copied()
            .and_then(TypeId::new)
            .is_none(),
        typed_trees::side_table::TypeKind::Reference
        | typed_trees::side_table::TypeKind::Slice
        | typed_trees::side_table::TypeKind::Array => {
            TypeId::new(row.data_first).is_some_and(|inner| {
                type_id_has_uninstantiated_generic_param_depth(
                    context,
                    inner,
                    spec_type_args,
                    depth + 1,
                )
            })
        }
        typed_trees::side_table::TypeKind::Tuple => context
            .typed
            .type_pool
            .arguments_slice(row.data_first, row.data_second)
            .iter()
            .filter_map(|&raw| TypeId::new(raw))
            .any(|inner| {
                type_id_has_uninstantiated_generic_param_depth(
                    context,
                    inner,
                    spec_type_args,
                    depth + 1,
                )
            }),
        typed_trees::side_table::TypeKind::GenericInstance => context
            .typed
            .type_pool
            .arguments_slice(row.data_second, row.data_third)
            .iter()
            .filter_map(|&raw| TypeId::new(raw))
            .any(|inner| {
                type_id_has_uninstantiated_generic_param_depth(
                    context,
                    inner,
                    spec_type_args,
                    depth + 1,
                )
            }),
        _ => false,
    }
}

pub(super) fn machine_has_uninstantiated_generic_param(
    context: &SideTableContext<'_>,
    machine_decl: &Machine,
    spec_type_args: &[u32],
) -> bool {
    for &state_handle in context.syntax.items.state_handles(machine_decl.states) {
        let state = context.syntax.items.state(state_handle);
        for &param_handle in context.syntax.items.state_parameters(state.parameters) {
            let param = context.syntax.items.state_parameter(param_handle);
            if let Some(ty) = context.type_reference_type(param.type_reference)
                && type_id_has_uninstantiated_generic_param(context, ty, spec_type_args)
            {
                return true;
            }
        }
        if state.return_type.is_valid()
            && let Some(ty) = context.type_reference_type(state.return_type)
            && type_id_has_uninstantiated_generic_param(context, ty, spec_type_args)
        {
            return true;
        }
    }
    false
}

pub(super) fn collect_array_extent_machine_symbols_in_data(
    context: &SideTableContext<'_>,
    definition: &syntax_trees::item::DataDefinition,
) -> Vec<SymbolId> {
    let mut out = Vec::new();
    for member in context.syntax.items.data_members(definition.members) {
        match member {
            syntax_trees::item::DataMember::Field(field) => {
                collect_array_extent_machine_symbols_in_ref(
                    context,
                    field.type_reference,
                    &mut out,
                );
            }
            syntax_trees::item::DataMember::Variant(variant) => {
                for field in context.syntax.items.data_payload_fields(variant.payload) {
                    collect_array_extent_machine_symbols_in_ref(
                        context,
                        field.type_reference,
                        &mut out,
                    );
                }
            }
            syntax_trees::item::DataMember::Retired(_) => {}
        }
    }
    out
}

fn collect_array_extent_machine_symbols_in_ref(
    context: &SideTableContext<'_>,
    type_ref: syntax_trees::types::TypeReferenceHandle,
    out: &mut Vec<SymbolId>,
) {
    if !type_ref.is_valid() {
        return;
    }
    match context.syntax.type_references.type_reference(type_ref) {
        syntax_trees::types::TypeReferenceNode::FixedArray {
            element_type,
            length,
        } => {
            collect_array_extent_machine_symbols_in_ref(context, *element_type, out);
            match length {
                syntax_trees::types::FixedArrayLength::Expression(len_ref) => {
                    if let syntax_trees::types::TypeReferenceNode::ConstExpression(expr) =
                        *context.syntax.type_references.type_reference(*len_ref)
                        && let syntax_trees::expression::ExpressionNode::Call(call) =
                            context.syntax.expressions.expression(expr)
                        && call.arguments.is_empty()
                        && let Some(sym) = context
                            .resolved
                            .expression_symbol(context.dense_index, expr)
                            .or_else(|| {
                                call.callee
                                    .is_valid()
                                    .then(|| {
                                        context
                                            .resolved
                                            .expression_symbol(context.dense_index, call.callee)
                                    })
                                    .flatten()
                            })
                            .or_else(|| {
                                let target_name = call.target.as_str(context.syntax);
                                let target_src = call.target.source_span().source_id;
                                context.syntax.root_item_handles().iter().copied().find_map(
                                    |item_handle| {
                                        let Item::Machine(machine) =
                                            context.syntax.items.item(item_handle)
                                        else {
                                            return None;
                                        };
                                        (machine.name.as_str(context.syntax) == target_name
                                            && machine.name.source_span().source_id == target_src)
                                            .then(|| {
                                                context
                                                    .resolved
                                                    .item_symbol(context.dense_index, item_handle)
                                            })
                                            .flatten()
                                    },
                                )
                            })
                        && !out.contains(&sym)
                    {
                        out.push(sym);
                    }
                }
                syntax_trees::types::FixedArrayLength::ConstCall(ident) => {
                    let name = ident.as_str(context.syntax);
                    let src = ident.source_span().source_id;
                    for &item_handle in context.syntax.root_item_handles() {
                        if let Item::Machine(machine) = context.syntax.items.item(item_handle)
                            && machine.name.as_str(context.syntax) == name
                            && machine.name.source_span().source_id == src
                            && let Some(sym) = context
                                .resolved
                                .item_symbol(context.dense_index, item_handle)
                            && !out.contains(&sym)
                        {
                            out.push(sym);
                        }
                    }
                }
                syntax_trees::types::FixedArrayLength::Literal(_)
                | syntax_trees::types::FixedArrayLength::ConstParameter(_) => {}
            }
        }
        syntax_trees::types::TypeReferenceNode::Reference { referee, .. } => {
            collect_array_extent_machine_symbols_in_ref(context, *referee, out);
        }
        syntax_trees::types::TypeReferenceNode::Slice { element_type } => {
            collect_array_extent_machine_symbols_in_ref(context, *element_type, out);
        }
        syntax_trees::types::TypeReferenceNode::Constrained { base_type, .. } => {
            collect_array_extent_machine_symbols_in_ref(context, *base_type, out);
        }
        syntax_trees::types::TypeReferenceNode::Generic { arguments, .. } => {
            for &arg in context
                .syntax
                .type_references
                .type_reference_handles(*arguments)
            {
                collect_array_extent_machine_symbols_in_ref(context, arg, out);
            }
        }
        syntax_trees::types::TypeReferenceNode::StaticSelection(_)
        | syntax_trees::types::TypeReferenceNode::ConstructorCarrier(_)
        | syntax_trees::types::TypeReferenceNode::Callable { .. }
        | syntax_trees::types::TypeReferenceNode::ConstExpression(_)
        | syntax_trees::types::TypeReferenceNode::Named(_)
        | syntax_trees::types::TypeReferenceNode::SomeOpening(_)
        | syntax_trees::types::TypeReferenceNode::Unit => {}
    }
}

pub(super) fn collect_array_extent_machine_symbols_in_root_items(
    context: &SideTableContext<'_>,
) -> Vec<SymbolId> {
    let mut out = Vec::new();
    for item in context.syntax.root_items() {
        match item {
            Item::Data(definition) => {
                for sym in collect_array_extent_machine_symbols_in_data(context, definition) {
                    if !out.contains(&sym) {
                        out.push(sym);
                    }
                }
            }
            Item::TypeAlias(alias) => {
                collect_array_extent_machine_symbols_in_ref(context, alias.expansion, &mut out);
            }
            Item::Use(_)
            | Item::Measure(_)
            | Item::Package(_)
            | Item::Proposition(_)
            | Item::Machine(_)
            | Item::Const(_)
            | Item::Trait(_)
            | Item::Conformance(_)
            | Item::Domain(_)
            | Item::Capability(_) => {}
        }
    }
    out
}
