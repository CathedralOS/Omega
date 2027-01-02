// Transitive program reachability, compressed sparse-row (`ClosedCallEdges`) call graph, builtin atomic preregistration, and symbol/generic-parameter scans.

use super::*;
use arena::FlatFnvMap;

impl arena::FnvKey for MachineSource {
    fn fnv1a_hash(self) -> u64 {
        let (item, kind, index) = match self {
            Self::Item(item) => (item, 0, 0),
            Self::TraitDefault {
                conformance_item,
                index,
            } => (conformance_item, 1, index),
            Self::ConformanceMember {
                conformance_item,
                member_index,
            } => (conformance_item, 2, member_index),
            Self::MathematicalEquation { index } => (ItemHandle::invalid(), 3, index),
        };
        let owner = (item.arena_index(), item.generation()).fnv1a_hash();
        arena::fnv1a_mix_u64(arena::fnv1a_mix_u32(owner, kind), index as u64)
    }
}

/// Collects all `MachineSource`s transitively reachable from `entry_specialization` so
/// preloaded bundled `core/` proof-only machines (e.g. `core/math/nat.omg` lemmas) are not
/// lowered into the user module.
pub(super) struct ReachableProgramInfo {
    pub(super) inactive_specs: Vec<bool>, // True for closed-call target specs not yet reached from a live root.
    pub(super) sources: FlatFnvMap<MachineSource, ()>,
    pub(super) symbols: FlatFnvMap<u32, ()>,
    pub(super) canonical_live_slots: Box<[usize]>, // Live Stage 04 spec slots in deferral-independent live-BFS order.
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

#[derive(Clone, Copy, Default)]
pub(super) struct ReachabilitySeeds<'a> {
    pub entry_spec: Option<SpecId>,
    pub primary_source_id: Option<source_text::SourceId>,
    pub extra_root_symbols: &'a [u32],
    pub provider_conformance_symbols: &'a [(u32, bool)],
    pub calling_policy_specs: &'a [super::super::SideTableCallingPolicySpec],
    pub seed_primary_file: bool,
    pub prelude_snapshot: Option<&'a super::super::prelude_declarations::BuildPreludeDeclarations>,
}

pub(super) fn collect_reachable_machine_sources(
    context: &SideTableContext<'_>,
    all_sources: &[(u32, MachineSource)],
    seeds: ReachabilitySeeds<'_>,
) -> ReachableProgramInfo {
    let ReachabilitySeeds {
        entry_spec,
        primary_source_id,
        extra_root_symbols,
        provider_conformance_symbols,
        calling_policy_specs,
        seed_primary_file,
        prelude_snapshot,
    } = seeds;
    let mut reachable = FlatFnvMap::new();
    let mut worklist: Vec<MachineSource> = Vec::new();
    let mut all_symbols = FlatFnvMap::new();
    let enqueue = |source,
                   reachable: &mut FlatFnvMap<MachineSource, ()>,
                   worklist: &mut Vec<MachineSource>| {
        if reachable.insert(source, ()).is_none() {
            worklist.push(source);
        }
    };

    let mut seed_source_id = primary_source_id;
    let mut entry_decl_source_id = None;
    if let Some(spec) = entry_spec
        && let Some(entry_row) = context.prepared.specs.get(spec.zero_based_index())
        && let Some(entry_source) =
            context.machine_source_for_symbol(entry_row.declaration_symbol_id)
    {
        enqueue(entry_source, &mut reachable, &mut worklist);
        if let Some(entry_decl) = context.machine_decl(entry_source) {
            let sid = entry_decl.name.source_span().source_id;
            entry_decl_source_id = Some(sid);
            if seed_source_id.is_none() {
                seed_source_id = Some(sid);
            }
        }
        for &argument in context.prepared.specialization_type_args(spec) {
            if let Some(candidate) = context.static_machine_source(argument) {
                enqueue(candidate, &mut reachable, &mut worklist);
            }
        }
    }
    // Seed all machines declared in the primary user file so every authored user machine
    // (including uncalled helpers and negative-test targets without `main`) stays checked.
    // Even when an explicit compile-time entry is selected, seed proof laws declared in
    // the entry's source file so their mathematical carriers are checked and published.
    let appended_sources_slice: Option<&[(u32, MachineSource)]> =
        prelude_snapshot.and_then(|snap| {
            let prefix_len = snap.prefix_root_machine_sources.len();
            let default_len = snap.default_machine_sources.len();
            (all_sources.len() >= prefix_len + default_len)
                .then(|| &all_sources[prefix_len..all_sources.len() - default_len])
        });
    let prelude_all_toolchain = prelude_snapshot.is_some_and(|snap| {
        context.sources.is_some_and(|sources| {
            snap.prelude_source_ids.iter().all(|&sid| {
                sources
                    .get(sid)
                    .is_some_and(|file| file.origin.is_toolchain())
            })
        }) && seed_source_id.is_none_or(|sid| {
            snap.prelude_source_ids
                .binary_search_by_key(&sid.0, |entry| entry.0)
                .is_err()
        }) && entry_decl_source_id.is_none_or(|sid| {
            snap.prelude_source_ids
                .binary_search_by_key(&sid.0, |entry| entry.0)
                .is_err()
        })
    });
    if seed_source_id.is_some() || entry_decl_source_id.is_some() {
        let scan_sources = if prelude_all_toolchain {
            appended_sources_slice.unwrap_or(all_sources)
        } else {
            all_sources
        };
        for &(_, candidate) in scan_sources {
            if matches!(candidate, MachineSource::MathematicalEquation { .. }) {
                continue;
            }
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
                if in_primary || is_entry_file_law {
                    enqueue(candidate, &mut reachable, &mut worklist);
                }
            }
        }
    }
    // Seed any explicitly requested extra root symbols (e.g. target entry calling policies
    // or constant initializers referencing callable machines).
    for &extra_symbol in extra_root_symbols {
        if let Some(extra_source) = context.machine_source_for_symbol(extra_symbol) {
            enqueue(extra_source, &mut reachable, &mut worklist);
        } else if let Some(item) = context.item_for_symbol(extra_symbol)
            && let Item::Const(constant) = context.syntax.items.item(item)
        {
            let mut const_refs = Vec::new();
            collect_machine_refs_in_expr(context, constant.value(), &mut const_refs);
            let mut cursor = 0;
            while let Some(&sym) = const_refs.get(cursor) {
                cursor += 1;
                if let Some(target) = context.machine_source_for_symbol(sym) {
                    enqueue(target, &mut reachable, &mut worklist);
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
        {
            enqueue(policy_source, &mut reachable, &mut worklist);
        }
    }
    let mut conformance_sources: FlatFnvMap<(u32, u32), Vec<MachineSource>> = FlatFnvMap::new();
    for &(_, candidate) in all_sources {
        if let Some(conformance_item) = candidate.conformance() {
            let key = (
                conformance_item.arena_index(),
                conformance_item.generation(),
            );
            if let Some(bucket) = conformance_sources.get_mut(key) {
                bucket.push(candidate);
            } else {
                conformance_sources.insert(key, vec![candidate]);
            }
        }
    }
    // Explicit providers are roots. A dependency default enters the worklist
    // when its service is used, including from another provider.
    let mut default_methods: Vec<(u32, MachineSource, bool)> = Vec::new();
    let mut default_methods_by_member: FlatFnvMap<u32, Vec<(MachineSource, bool)>> =
        FlatFnvMap::new();
    let mut has_generic_defaults = false;
    let mut register =
        |explicit: bool,
         candidate: MachineSource,
         requirement: Option<super::super::BoundaryRequirement>| {
            if explicit {
                enqueue(candidate, &mut reachable, &mut worklist);
            } else if let Some(requirement) = requirement
                && let Some(member) = context.resolved.boundary_member(requirement.signature)
            {
                let is_generic = candidate
                    .conformance()
                    .and_then(|item| match context.syntax.items.item(item) {
                        Item::Conformance(conformance) => {
                            Some(!conformance.trait_arguments.is_empty())
                        }
                        _ => None,
                    })
                    .unwrap_or(false);
                has_generic_defaults |= is_generic;
                default_methods.push((member.raw(), candidate, is_generic));
                if let Some(bucket) = default_methods_by_member.get_mut(member.raw()) {
                    bucket.push((candidate, is_generic));
                } else {
                    default_methods_by_member.insert(member.raw(), vec![(candidate, is_generic)]);
                }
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
        let Some(candidates) = conformance_sources.get((item.arena_index(), item.generation()))
        else {
            continue;
        };
        for &candidate in candidates {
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
                    MachineSource::Item(_)
                    | MachineSource::TraitDefault { .. }
                    | MachineSource::MathematicalEquation { .. } => {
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
    // Seed monomorphic operator machines (`machine == ...`) and data automatic
    // cleanup machines (`data T access DroppedBy<drop_t>`) so they are not
    // pruned as unreachable when lowering from an explicit entry specialization.
    if let (Some(snap), Some(appended)) = (prelude_snapshot, appended_sources_slice) {
        for &candidate in snap.prefix_public_operator_sources.iter() {
            enqueue(candidate, &mut reachable, &mut worklist);
        }
        for &(sid, candidate) in snap.prefix_private_operator_sources.iter() {
            if seed_source_id.is_none_or(|seed| sid == seed) {
                enqueue(candidate, &mut reachable, &mut worklist);
            }
        }
        let mut cleanup_symbols: FlatFnvMap<u32, ()> = FlatFnvMap::new();
        for &sym in snap.prefix_auto_cleanup_symbols.iter() {
            cleanup_symbols.insert(sym, ());
            if let Some(candidate) = context.machine_source_for_symbol(sym)
                && let Some(cand_decl) = context.machine_decl(candidate)
                && cand_decl.type_parameters.is_empty()
            {
                enqueue(candidate, &mut reachable, &mut worklist);
            }
        }
        for &extent_sym in snap.prefix_array_extent_symbols.iter() {
            cleanup_symbols.insert(extent_sym.raw(), ());
            if let Some(candidate) = context.machine_source_for_symbol(extent_sym.raw())
                && let Some(cand_decl) = context.machine_decl(candidate)
                && cand_decl.type_parameters.is_empty()
            {
                enqueue(candidate, &mut reachable, &mut worklist);
            }
        }
        for &(symbol, candidate) in appended {
            if let Some(cand_decl) = context.machine_decl(candidate)
                && cand_decl.type_parameters.is_empty()
                && !reachable.contains_key(candidate)
            {
                let is_operator_in_primary = cand_decl.spelling.is_some()
                    && (cand_decl.is_public
                        || seed_source_id
                            .is_none_or(|sid| cand_decl.name.source_span().source_id == sid));
                let is_cleanup = cleanup_symbols.contains_key(symbol);
                if is_operator_in_primary || is_cleanup {
                    enqueue(candidate, &mut reachable, &mut worklist);
                }
            }
        }
    } else {
        let mut cleanup_symbols: FlatFnvMap<u32, ()> = FlatFnvMap::new();
        for item in context.syntax.root_items() {
            let Item::Data(definition) = item else {
                continue;
            };
            let Some(policy) = definition.access_policy.as_deref() else {
                continue;
            };
            let Some(plan) = super::super::access::policy_plan(context, policy) else {
                continue;
            };
            let Some(cleanup) = plan.auto_cleanup else {
                continue;
            };
            if let Some((sym, _)) = super::super::access::callable_symbol(context, cleanup) {
                cleanup_symbols.insert(sym.raw(), ());
            }
        }
        // Also seed zero-argument machines referenced in fixed-array length expressions
        // on authored data declarations (e.g. `bytes: [u8; extent()]`).
        for extent_sym in collect_array_extent_machine_symbols_in_root_items(context) {
            cleanup_symbols.insert(extent_sym.raw(), ());
        }
        for &(symbol, candidate) in all_sources {
            if let Some(cand_decl) = context.machine_decl(candidate)
                && cand_decl.type_parameters.is_empty()
                && !reachable.contains_key(candidate)
            {
                let is_operator_in_primary = cand_decl.spelling.is_some()
                    && (cand_decl.is_public
                        || seed_source_id
                            .is_none_or(|sid| cand_decl.name.source_span().source_id == sid));
                let is_cleanup = cleanup_symbols.contains_key(symbol);
                if is_operator_in_primary || is_cleanup {
                    enqueue(candidate, &mut reachable, &mut worklist);
                }
            }
        }
    }

    if reachable.is_empty() {
        if seed_primary_file {
            for &(_, source) in all_sources {
                reachable.insert(source, ());
            }
        }
        let empty_edges = ClosedCallEdges {
            offsets: Vec::new(),
            targets: Vec::new(),
        };
        let canonical_live_slots = canonical_live_spec_order(
            context,
            entry_spec,
            &empty_edges,
            &[],
            &reachable,
            &all_symbols,
        );
        return ReachableProgramInfo {
            inactive_specs: Vec::new(),
            sources: reachable,
            symbols: all_symbols,
            canonical_live_slots,
        };
    }

    // A primary helper retained for checking may have received an imported
    // callback only through a now-folded initializer.
    if seed_primary_file {
        let selected_source = |spec| {
            let declaration = context.prepared.specialization(spec)?;
            context.machine_source_for_symbol(declaration.declaration_symbol_id)
        };
        for &(callee, _, callback) in &context.prepared.initializer_callbacks {
            if let Some(helper) = selected_source(callee)
                && reachable.contains_key(helper)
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
    // Group symbol aliases by the machine source they resolve to.
    // Link in reverse so each source still visits slots in preparation order.
    let mut first_slot = FlatFnvMap::new();
    let mut next_slot = vec![None; context.prepared.specs.len()];
    for (slot, spec) in context.prepared.specs.iter().enumerate().rev() {
        if let Some(source) = context.machine_source_for_symbol(spec.declaration_symbol_id) {
            next_slot[slot] = first_slot.insert(source, slot);
        }
    }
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
        let mut current = first_slot.get(source).copied();
        while let Some(spec_slot) = current {
            current = next_slot[spec_slot];
            let spec_id = SpecId::from_zero_based(spec_slot);
            let spec_entry = context.prepared.specs[spec_slot];
            // Only default providers split one source across competing targets.
            // Test liveness here because earlier worklist entries can activate slots.
            if !default_methods.is_empty()
                && !inactive_specs.is_empty()
                && !spec_entry.type_args.is_empty()
                && inactive_specs[spec_slot]
                && Some(spec_id) != entry_spec
            {
                continue;
            }
            if !inactive_specs.is_empty() {
                pending.push(spec_slot);
            }
            // A generic call through an implementation binder names a trait
            // requirement in the syntax. Preparation knows the selected member
            // separately for each specialization of the reachable caller.
            for &target_raw in edges.targets_for(spec_slot) {
                let target = SpecId::from_zero_based(target_raw as usize);
                if let Some(target) = context.prepared.specialization(target)
                    && let Some(candidate) =
                        context.machine_source_for_symbol(target.declaration_symbol_id)
                {
                    let should_enqueue = match candidate {
                        MachineSource::MathematicalEquation { .. } => true,
                        MachineSource::ConformanceMember { .. }
                        | MachineSource::TraitDefault { .. } => !spec_entry.type_args.is_empty(),
                        MachineSource::Item(_) => false,
                    };
                    if should_enqueue {
                        enqueue(candidate, &mut reachable, &mut worklist);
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
                    && let Some(candidates) =
                        conformance_sources.get((selected.arena_index(), selected.generation()))
                {
                    for &candidate in candidates {
                        if matches!(candidate, MachineSource::ConformanceMember { .. }) {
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
        // A bare call can select a sibling through the enclosing block.
        // Other methods of a dependency default stay deferred.
        referenced_symbols.clear();

        let active = first_slot.get(source).copied().map(SpecId::from_zero_based);
        let mut sites = CallSites {
            owner: context.enclosing_conformance(source, active),
            ..CallSites::default()
        };
        for state in (0..).map_while(|index| context.machine_state(source, index)) {
            for &stmt_handle in context.syntax.items.statements(state.statements) {
                if has_generic_defaults || sites.owner.is_some() {
                    collect_refs_in_stmt(
                        context,
                        stmt_handle,
                        &mut referenced_symbols,
                        Some(&mut sites),
                    );
                } else {
                    collect_machine_refs_in_stmt(context, stmt_handle, &mut referenced_symbols);
                }
            }
        }
        for target in sites.siblings.drain(..) {
            enqueue(target, &mut reachable, &mut worklist);
        }
        // Initializers have their own lexical scope.
        sites.owner = None;
        if has_generic_defaults {
            for &(sym, call_expr) in &sites.providers {
                if let Some(methods) = default_methods_by_member.get(sym) {
                    for &(implementation, is_generic) in methods {
                        if is_generic
                            && default_method_matches_call_site(context, implementation, call_expr)
                        {
                            enqueue(implementation, &mut reachable, &mut worklist);
                        }
                    }
                }
            }
        }

        // Lowering unfolds non-folded constants at their uses. Follow those
        // dependencies once, including a constant referenced by another one.
        let mut cursor = 0;
        while let Some(&sym) = referenced_symbols.get(cursor) {
            cursor += 1;
            if all_symbols.insert(sym, ()).is_some() {
                continue;
            }
            referenced_symbols.extend(
                context
                    .checked_numeric
                    .iter()
                    .filter(|row| row.requirement == sym)
                    .map(|row| row.implementation),
            );
            if let Some(methods) = default_methods_by_member.get(sym) {
                for &(implementation, is_generic) in methods {
                    if !is_generic {
                        enqueue(implementation, &mut reachable, &mut worklist);
                    }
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
                if has_generic_defaults {
                    let prev_len = sites.providers.len();
                    collect_refs_in_expr(
                        context,
                        value,
                        &mut referenced_symbols,
                        Some(&mut sites),
                        None,
                    );
                    for &(call_sym, call_expr) in &sites.providers[prev_len..] {
                        if let Some(methods) = default_methods_by_member.get(call_sym) {
                            for &(implementation, is_generic) in methods {
                                if is_generic
                                    && default_method_matches_call_site(
                                        context,
                                        implementation,
                                        call_expr,
                                    )
                                {
                                    enqueue(implementation, &mut reachable, &mut worklist);
                                }
                            }
                        }
                    }
                } else {
                    collect_machine_refs_in_expr(context, value, &mut referenced_symbols);
                }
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
    for (member, implementation, _) in default_methods {
        if reachable.contains_key(implementation) {
            all_symbols.insert(member, ());
        }
    }
    let canonical_live_slots = canonical_live_spec_order(
        context,
        entry_spec,
        &edges,
        &inactive_specs,
        &reachable,
        &all_symbols,
    );
    ReachableProgramInfo {
        inactive_specs,
        sources: reachable,
        symbols: all_symbols,
        canonical_live_slots,
    }
}

/// Orders live Stage 04 specialization slots by live-only breadth-first closure
/// over frozen AST declarations and `ClosedCallEdges`.
///
/// Unreachable machines (for example, unreferenced stdlib helpers skipped when
/// verified stdlib deferral is active) must never perturb the `MachineId` or
/// `StructuralTypeId` numbering of live specializations they happen to share.
fn canonical_live_spec_order(
    context: &SideTableContext<'_>,
    entry_spec: Option<SpecId>,
    edges: &ClosedCallEdges,
    inactive_specs: &[bool],
    reachable_sources: &FlatFnvMap<MachineSource, ()>,
    live_symbols: &FlatFnvMap<u32, ()>,
) -> Box<[usize]> {
    let spec_count = context.prepared.specialization_count();
    if spec_count == 0 {
        return Box::new([]);
    }
    let is_live = |slot: usize| -> bool {
        if inactive_specs.get(slot) == Some(&true) {
            return false;
        }
        let entry = context.prepared.specs[slot];
        context
            .machine_source_for_symbol(entry.declaration_symbol_id)
            .is_some_and(|source| reachable_sources.contains_key(source))
    };

    let mut seen = vec![false; spec_count];
    let mut queue: Vec<usize> = Vec::new();
    let push_live = |slot: usize, seen: &mut [bool], queue: &mut Vec<usize>| {
        if slot < spec_count && !seen[slot] && is_live(slot) {
            seen[slot] = true;
            queue.push(slot);
        }
    };

    // 1. Seed live monomorphic specializations in AST declaration order.
    //    Regular root/nested/conformance machines already appear in frozen AST
    //    order in `specs`; zero-generic trait defaults are appended from typed
    //    call sites and are canonicalized by conformance source span.
    let mut trait_default_monomorphic: Vec<((u32, usize, usize), usize)> = Vec::new();
    for slot in 0..spec_count {
        let entry = context.prepared.specs[slot];
        if !entry.type_args.is_empty() || !is_live(slot) {
            continue;
        }
        if let Some(MachineSource::TraitDefault {
            conformance_item,
            index,
        }) = context.machine_source_for_symbol(entry.declaration_symbol_id)
        {
            let span = if let Item::Conformance(conformance) =
                context.syntax.items.item(conformance_item)
            {
                conformance.trait_name.source_span()
            } else {
                source_text::SourceSpan::default()
            };
            trait_default_monomorphic
                .push(((span.source_id.0 as u32, span.span.start, index), slot));
        } else {
            push_live(slot, &mut seen, &mut queue);
        }
    }
    if !trait_default_monomorphic.is_empty() {
        trait_default_monomorphic.sort_unstable_by_key(|&(key, _)| key);
        for (_, slot) in trait_default_monomorphic {
            push_live(slot, &mut seen, &mut queue);
        }
    }

    // 2. Seed an explicit generic entry specialization and live non-folded
    //    constant initializer callees in frozen AST order.
    if let Some(spec) = entry_spec {
        push_live(spec.zero_based_index(), &mut seen, &mut queue);
    }
    for &item_handle in context.syntax.root_item_handles() {
        if matches!(context.syntax.root_item(item_handle), Item::Const(_))
            && let Some(symbol) = context
                .resolved
                .item_symbol(context.dense_index, item_handle)
            && live_symbols.contains_key(symbol.raw())
            && context.prepared.symbol_const_value(symbol.raw()).is_none()
        {
            for callee in context.prepared.initializer_callees(symbol.raw()) {
                push_live(callee.zero_based_index(), &mut seen, &mut queue);
            }
        }
    }

    // 3. Breadth-first closure over live specializations following each live
    //    caller's AST call order and static callable arguments.
    let drain_bfs = |cursor: &mut usize, seen: &mut [bool], queue: &mut Vec<usize>| {
        while *cursor < queue.len() {
            let caller = queue[*cursor];
            *cursor += 1;
            for &callee_raw in edges.targets_for(caller) {
                push_live(callee_raw as usize, seen, queue);
            }
            let caller_spec = SpecId::from_zero_based(caller);
            for &raw_argument in context.prepared.specialization_type_args(caller_spec) {
                if let Some(argument_spec) =
                    prepared_source::side_table::decode_spec_callable(raw_argument)
                {
                    push_live(argument_spec.zero_based_index(), seen, queue);
                }
            }
        }
    };
    let mut cursor = 0usize;
    drain_bfs(&mut cursor, &mut seen, &mut queue);

    // 4. Deterministic AST-span tail for any remaining live generic specs not
    //    reached through direct calls (such as `LayoutStorage::plan`, finite
    //    callable rows, adapter requests, or provider visitors).
    let mut remaining: Vec<((u32, usize, usize), usize)> = Vec::new();
    for slot in 0..spec_count {
        if !seen[slot] && is_live(slot) {
            let entry = context.prepared.specs[slot];
            let key = context
                .machine_source_for_symbol(entry.declaration_symbol_id)
                .and_then(|source| context.machine_decl(source))
                .map(|decl| {
                    let span = decl.name.source_span();
                    (span.source_id.0 as u32, span.span.start, slot)
                })
                .unwrap_or((u32::MAX, usize::MAX, slot));
            remaining.push((key, slot));
        }
    }
    if !remaining.is_empty() {
        remaining.sort_unstable_by_key(|&(key, _)| key);
        for (_, slot) in remaining {
            push_live(slot, &mut seen, &mut queue);
            drain_bfs(&mut cursor, &mut seen, &mut queue);
        }
    }

    queue.into_boxed_slice()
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
                let target_index = offsets[caller] as usize;
                targets[target_index] = next as u32;
                offsets[caller] = (target_index + 1) as u32;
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

fn default_method_matches_call_site(
    context: &SideTableContext<'_>,
    implementation: MachineSource,
    call_expression: Option<syntax_trees::expression::ExpressionHandle>,
) -> bool {
    let Some(call_expression) = call_expression else {
        return true;
    };
    let syntax_trees::expression::ExpressionNode::Call(call) =
        context.syntax.expressions.expression(call_expression)
    else {
        return true;
    };
    let Some(state) = context.machine_state(implementation, 0) else {
        return true;
    };
    if state.return_type.is_valid()
        && let Some(impl_ret) = context.type_reference_type(state.return_type)
        && !super::boundary_methods::type_contains_generic_param(context.typed, impl_ret)
        && let Some(call_ret) = context
            .dense_index
            .expression_slot(call_expression)
            .and_then(|slot| context.typed.expression_type(slot))
        && !super::boundary_methods::type_contains_generic_param(context.typed, call_ret)
        && impl_ret != call_ret
    {
        return false;
    }
    let parameters = context.syntax.items.state_parameters(state.parameters);
    let arguments = context
        .syntax
        .expressions
        .expression_handles(call.arguments);
    if parameters.len() == arguments.len() {
        for (&param_handle, &arg_handle) in parameters.iter().zip(arguments.iter()) {
            let parameter = context.syntax.items.state_parameter(param_handle);
            if let Some(impl_param) = context.type_reference_type(parameter.type_reference)
                && !super::boundary_methods::type_contains_generic_param(context.typed, impl_param)
                && let Some(call_arg) = context
                    .dense_index
                    .expression_slot(arg_handle)
                    .and_then(|slot| context.typed.expression_type(slot))
                && !super::boundary_methods::type_contains_generic_param(context.typed, call_arg)
                && impl_param != call_arg
            {
                return false;
            }
        }
    }
    true
}

pub(super) fn collect_machine_refs_in_stmt(
    context: &SideTableContext<'_>,
    stmt_handle: syntax_trees::statement::StatementHandle,
    symbols: &mut Vec<u32>,
) {
    collect_refs_in_stmt(context, stmt_handle, symbols, None);
}

#[derive(Default)]
struct CallSites {
    owner: Option<ItemHandle>,
    siblings: Vec<MachineSource>,
    providers: Vec<(u32, Option<syntax_trees::expression::ExpressionHandle>)>,
}

fn collect_refs_in_stmt(
    context: &SideTableContext<'_>,
    stmt_handle: syntax_trees::statement::StatementHandle,
    symbols: &mut Vec<u32>,
    mut call_sites: Option<&mut CallSites>,
) {
    use syntax_trees::statement::{StatementNode, TransitionGuardNode};
    if !stmt_handle.is_valid() {
        return;
    }
    match context.syntax.statements.statement(stmt_handle) {
        StatementNode::LocalData(local_handle) => {
            let local = context.syntax.statements.local_data(*local_handle);
            collect_refs_in_expr(
                context,
                local.initial_value,
                symbols,
                call_sites.as_deref_mut(),
                None,
            );
        }
        StatementNode::Assignment(assignment) => {
            collect_refs_in_expr(
                context,
                assignment.target,
                symbols,
                call_sites.as_deref_mut(),
                None,
            );
            collect_refs_in_expr(
                context,
                assignment.value,
                symbols,
                call_sites.as_deref_mut(),
                None,
            );
        }
        StatementNode::Call(call) => {
            collect_refs_in_expr(
                context,
                call.expression,
                symbols,
                call_sites.as_deref_mut(),
                None,
            );
        }
        StatementNode::ProofOutputBindingStatement(proof_stmt) => {
            collect_refs_in_expr(
                context,
                proof_stmt.call,
                symbols,
                call_sites.as_deref_mut(),
                None,
            );
        }
        StatementNode::Expression(expr) => {
            collect_refs_in_expr(context, *expr, symbols, call_sites.as_deref_mut(), None);
        }
        StatementNode::Transition(transition_handle) => {
            let transition = context.syntax.statements.transition(*transition_handle);
            if let TransitionGuardNode::When(expr) = transition.guard {
                collect_refs_in_expr(context, expr, symbols, call_sites.as_deref_mut(), None);
            }
            if let Some(expr) = context
                .syntax
                .statements
                .transition_target(transition.target)
                .expression()
            {
                collect_refs_in_expr(context, expr, symbols, call_sites.as_deref_mut(), None);
            }
        }
        StatementNode::Dispatch(dispatch_handle) => {
            let dispatch = context.syntax.statements.dispatch(*dispatch_handle);
            for &subject in context
                .syntax
                .statements
                .expression_handles(dispatch.subjects)
            {
                collect_refs_in_expr(context, subject, symbols, call_sites.as_deref_mut(), None);
            }
            for arm in dispatch.arms.iter() {
                for pattern in arm.patterns.iter() {
                    collect_refs_in_pattern(
                        context,
                        pattern.pattern,
                        symbols,
                        call_sites.as_deref_mut(),
                    );
                }
                if let TransitionGuardNode::When(expr) = arm.guard {
                    collect_refs_in_expr(context, expr, symbols, call_sites.as_deref_mut(), None);
                }
                if let Some(expr) = context
                    .syntax
                    .statements
                    .transition_target(arm.target)
                    .expression()
                {
                    collect_refs_in_expr(context, expr, symbols, call_sites.as_deref_mut(), None);
                }
            }
        }
        StatementNode::AuthoredAssembly(authored_handle) => {
            let authored = context
                .syntax
                .statements
                .authored_assembly(*authored_handle);
            let asm_source_id = authored.source_span.source_id;
            for (_, register_expression) in authored.registers.iter() {
                collect_refs_in_expr(
                    context,
                    *register_expression,
                    symbols,
                    call_sites.as_deref_mut(),
                    None,
                );
            }
            for block in authored.blocks.iter() {
                for instr in block.instructions.iter() {
                    if let syntax_trees::statement::AssemblyOperands::Expressions(ref operands) =
                        instr.operands
                    {
                        for &operand in operands.as_ref() {
                            collect_refs_in_expr(
                                context,
                                operand,
                                symbols,
                                call_sites.as_deref_mut(),
                                None,
                            );
                            if operand.is_valid()
                                && let syntax_trees::expression::ExpressionNode::Name {
                                    members,
                                    application: None,
                                } = context.syntax.expressions.expression(operand)
                                && let [ident] =
                                    context.syntax.expressions.identifier_path_members(*members)
                            {
                                if let Some(sym) = context
                                    .resolved
                                    .expression_symbol(context.dense_index, operand)
                                    && let Some(item) = context.item_for_symbol(sym.raw())
                                    && matches!(context.syntax.items.item(item), Item::Machine(_))
                                {
                                    symbols.push(sym.raw());
                                    if let Some(sites) = call_sites.as_deref_mut() {
                                        sites.providers.push((sym.raw(), None));
                                    }
                                } else {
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
                                            if let Some(sites) = call_sites.as_deref_mut() {
                                                sites.providers.push((sym.raw(), None));
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        StatementNode::Assembly(_)
        | StatementNode::RootBinding(_)
        | StatementNode::AssemblyFact(_) => {}
    }
}

fn collect_refs_in_pattern(
    context: &SideTableContext<'_>,
    pattern: syntax_trees::expression::MatchPattern,
    symbols: &mut Vec<u32>,
    mut call_sites: Option<&mut CallSites>,
) {
    use syntax_trees::expression::{MatchFieldAction, MatchPattern};
    match pattern {
        MatchPattern::Wildcard => {}
        MatchPattern::Value(value) => {
            collect_refs_in_expr(context, value, symbols, call_sites.as_deref_mut(), None);
        }
        MatchPattern::Destructure(pattern) => {
            for field in context.syntax.expressions.match_fields(pattern.fields) {
                if let MatchFieldAction::Equal(value) = field.action {
                    collect_refs_in_expr(context, value, symbols, call_sites.as_deref_mut(), None);
                }
            }
            collect_refs_in_expr(context, pattern.guard, symbols, call_sites, None);
        }
    }
}

pub(in crate::side_table_lowering) fn collect_machine_refs_in_expr(
    context: &SideTableContext<'_>,
    expression_handle: syntax_trees::expression::ExpressionHandle,
    symbols: &mut Vec<u32>,
) {
    collect_refs_in_expr(context, expression_handle, symbols, None, None);
}

fn collect_refs_in_expr(
    context: &SideTableContext<'_>,
    expression_handle: syntax_trees::expression::ExpressionHandle,
    symbols: &mut Vec<u32>,
    mut call_sites: Option<&mut CallSites>,
    suppress_symbol: Option<u32>,
) {
    use syntax_trees::expression::ExpressionNode;
    if !expression_handle.is_valid() {
        return;
    }
    // These routes consume a declaration or feature case directly. There
    // is no executable call to the core signature or to its operand.
    if matches!(
        context
            .resolved
            .call_route_for_expression(context.dense_index, expression_handle)
            .map(|route| route.kind),
        Some(
            symbol_resolved_trees::side_table::CallRouteKind::InstalledBuild(_)
                | symbol_resolved_trees::side_table::CallRouteKind::CpuSupports(_)
        )
    ) {
        return;
    }
    if let Some(call) = context
        .syntax
        .expressions
        .call_if_present(expression_handle)
        && super::super::structural_laws::quotient_induct::is_quotient_induct_call(context, call)
    {
        return;
    }
    let mut call_target_for_callee_suppress = None;
    if let Some(slot) = context.dense_index.expression_slot(expression_handle)
        && let Some(default) = context.typed.trait_default_call(slot)
    {
        let symbol = prepared_source::side_table::encode_conformance_method_symbol(
            default.conformance_symbol,
            default.member_index as usize,
        );
        symbols.push(symbol);
        if Some(symbol) != suppress_symbol
            && let Some(sites) = call_sites.as_deref_mut()
        {
            sites.providers.push((symbol, None));
        }
    } else if let Some(slot) = context.dense_index.expression_slot(expression_handle)
        && let Some(call_sym) = context.typed.call_target_for_expression(slot)
    {
        symbols.push(call_sym);
        if matches!(
            context.syntax.expressions.expression(expression_handle),
            ExpressionNode::Call(_)
        ) {
            call_target_for_callee_suppress = Some(call_sym);
            if let Some(sites) = call_sites.as_deref_mut() {
                sites.providers.push((call_sym, Some(expression_handle)));
            }
        } else if Some(call_sym) != suppress_symbol
            && let Some(sites) = call_sites.as_deref_mut()
        {
            sites.providers.push((call_sym, None));
        }
    } else if let Some(symbol) = context.effective_expression_symbol(None, expression_handle) {
        symbols.push(symbol.raw());
        if Some(symbol.raw()) != suppress_symbol
            && let Some(sites) = call_sites.as_deref_mut()
        {
            sites.providers.push((symbol.raw(), None));
        }
    }
    match context.syntax.expressions.expression(expression_handle) {
        ExpressionNode::Call(call) => {
            if let Some(sites) = call_sites.as_deref_mut()
                && let Some(owner) = sites.owner
                && let Some(target) = context.sibling_call_source(owner, expression_handle)
            {
                sites.siblings.push(target);
            }
            if let Some(operation) =
                super::super::build_ops::designated_call(context, expression_handle)
            {
                if let Some((_, encoder)) =
                    super::super::build_ops::exclusion_encoder(context, operation)
                {
                    // Enum exclusions evaluate their value and call the installed encoder.
                    symbols.push(encoder);
                    if let Some(sites) = call_sites.as_deref_mut() {
                        sites.providers.push((encoder, None));
                    }
                    for &argument in context
                        .syntax
                        .expressions
                        .expression_handles(call.arguments)
                    {
                        collect_refs_in_expr(
                            context,
                            argument,
                            symbols,
                            call_sites.as_deref_mut(),
                            None,
                        );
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
                    collect_refs_in_expr(
                        context,
                        builder_arg,
                        symbols,
                        call_sites.as_deref_mut(),
                        None,
                    );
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
                        if let Some(sites) = call_sites.as_deref_mut() {
                            sites.providers.push((machine.raw(), None));
                        }
                    }
                };
            for arg in call.machine_arguments.iter() {
                record_static_arg(arg);
            }
            if call.callee.is_valid()
                && let ExpressionNode::Name {
                    application: Some(app),
                    ..
                } = context.syntax.expressions.expression(call.callee)
            {
                for arg in app.arguments.iter() {
                    record_static_arg(arg);
                }
            }
            collect_refs_in_expr(
                context,
                call.receiver,
                symbols,
                call_sites.as_deref_mut(),
                None,
            );
            collect_refs_in_expr(
                context,
                call.callee,
                symbols,
                call_sites.as_deref_mut(),
                call_target_for_callee_suppress,
            );
            for &arg in context
                .syntax
                .expressions
                .expression_handles(call.arguments)
            {
                collect_refs_in_expr(context, arg, symbols, call_sites.as_deref_mut(), None);
            }
        }
        ExpressionNode::Binary(bin) => {
            collect_refs_in_expr(context, bin.left, symbols, call_sites.as_deref_mut(), None);
            collect_refs_in_expr(context, bin.right, symbols, call_sites.as_deref_mut(), None);
        }
        ExpressionNode::Unary(unary) => {
            collect_refs_in_expr(
                context,
                unary.operand,
                symbols,
                call_sites.as_deref_mut(),
                None,
            );
        }
        ExpressionNode::Cast(cast_handle) => {
            let cast = context.syntax.expressions.cast(*cast_handle);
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
                    .effective_expression_type(None, expression_handle)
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
                    if let Some(sites) = call_sites.as_deref_mut() {
                        sites.providers.push((declaration.raw(), None));
                    }
                }
            }
            collect_refs_in_expr(
                context,
                cast.value,
                symbols,
                call_sites.as_deref_mut(),
                None,
            );
        }
        ExpressionNode::Borrow(borrow) => {
            collect_refs_in_expr(
                context,
                borrow.target,
                symbols,
                call_sites.as_deref_mut(),
                None,
            );
        }
        ExpressionNode::Member(member_handle) => {
            let member = context.syntax.expressions.member(*member_handle);
            collect_refs_in_expr(
                context,
                member.receiver,
                symbols,
                call_sites.as_deref_mut(),
                None,
            );
        }
        ExpressionNode::Indexed(indexed) => {
            collect_refs_in_expr(
                context,
                indexed.collection,
                symbols,
                call_sites.as_deref_mut(),
                None,
            );
            collect_refs_in_expr(
                context,
                indexed.index,
                symbols,
                call_sites.as_deref_mut(),
                None,
            );
        }
        ExpressionNode::ArrayLiteral(elements) => {
            for &elem in context.syntax.expressions.expression_handles(*elements) {
                collect_refs_in_expr(context, elem, symbols, call_sites.as_deref_mut(), None);
            }
        }
        ExpressionNode::StructLiteral(lit_handle) => {
            let literal = context.syntax.expressions.struct_literal(*lit_handle);
            for field in context.syntax.expressions.struct_fields(literal.fields) {
                collect_refs_in_expr(
                    context,
                    field.value,
                    symbols,
                    call_sites.as_deref_mut(),
                    None,
                );
            }
        }
        ExpressionNode::Block(block) => {
            for &stmt in context.syntax.statements.block_statements(block.statements) {
                collect_refs_in_stmt(context, stmt, symbols, call_sites.as_deref_mut());
            }
            collect_refs_in_expr(
                context,
                block.tail,
                symbols,
                call_sites.as_deref_mut(),
                None,
            );
        }
        ExpressionNode::Match(match_expr) => {
            for &capture_handle in context.syntax.expressions.match_captures(*match_expr) {
                let capture = context.syntax.expressions.match_subject(capture_handle);
                collect_refs_in_expr(
                    context,
                    capture.subject,
                    symbols,
                    call_sites.as_deref_mut(),
                    None,
                );
            }
            for arm in context.syntax.expressions.match_arms(match_expr.arms) {
                for &pattern in context.syntax.expressions.match_patterns(arm.patterns) {
                    collect_refs_in_pattern(context, pattern, symbols, call_sites.as_deref_mut());
                }
                collect_refs_in_expr(context, arm.guard, symbols, call_sites.as_deref_mut(), None);
                collect_refs_in_expr(context, arm.value, symbols, call_sites.as_deref_mut(), None);
            }
        }
        ExpressionNode::Membership(membership_handle) => {
            let membership = context.syntax.expressions.membership(*membership_handle);
            collect_refs_in_expr(
                context,
                membership.value,
                symbols,
                call_sites.as_deref_mut(),
                None,
            );
        }
        ExpressionNode::Range(range) => {
            collect_refs_in_expr(
                context,
                range.start,
                symbols,
                call_sites.as_deref_mut(),
                None,
            );
            collect_refs_in_expr(context, range.end, symbols, call_sites.as_deref_mut(), None);
        }
        ExpressionNode::RequirementBinding(binding) if binding.machine.is_valid() => {
            collect_refs_in_expr(context, binding.machine, symbols, call_sites, None);
        }
        ExpressionNode::SavedSubject(_)
        | ExpressionNode::Atomic(_)
        | ExpressionNode::Boolean(_)
        | ExpressionNode::Float(_)
        | ExpressionNode::UndeterminedNaN(_)
        | ExpressionNode::Integer(_)
        | ExpressionNode::Name { .. }
        | ExpressionNode::RequirementBinding(_)
        | ExpressionNode::String(_)
        | ExpressionNode::TypeExpression(_)
        | ExpressionNode::ZeroValue(_) => {}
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
        let state_signature = context.syntax.items.state_signature(sig_handle);
        if state_signature.name.as_str(context.syntax) != method_name {
            continue;
        }
        let req_allows_abort = context
            .syntax
            .items
            .capability_contracts(state_signature.contracts)
            .iter()
            .any(|contract| {
                matches!(
                    contract.kind,
                    syntax_trees::item::CapabilityContractKind::Crashes {
                        cause: syntax_trees::item::CrashCause::Abort,
                        ..
                    } | syntax_trees::item::CapabilityContractKind::CallbackDelegation {
                        axis: syntax_trees::item::BoundaryDelegatedAxis::Crashes(
                            syntax_trees::item::CrashCause::Abort,
                        ),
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

pub(in super::super) fn preregister_builtin_atomic_in_type_ref(
    context: &mut SideTableContext<'_>,
    type_ref: syntax_trees::types::TypeReferenceHandle,
) -> Option<(u32, String, AtomicCellType)> {
    if !type_ref.is_valid() {
        return None;
    }
    let syntax_trees::types::TypeReferenceNode::Named(ident) =
        context.syntax.type_references.type_reference(type_ref)
    else {
        return None;
    };
    let name = ident.as_str(context.syntax);
    let cell = builtin_atomic_cell_for_name(name)?;
    let type_id = context.type_reference_type(type_ref)?;
    let row = context.typed.type_pool.row(type_id)?;
    if row.kind != typed_trees::side_table::TypeKind::Data {
        return None;
    }
    let symbol_id = row.data_first;
    if symbol_id == 0
        || context.record_for_symbol(symbol_id).is_some()
        || context.item_for_symbol(symbol_id).is_some()
    {
        return None;
    }
    let record_id = context.push_derived_record(RecordType::structural(
        std::sync::Arc::from(name),
        terminal_psi::StructuralMultiplicity::Affine,
        StorageShape::AtomicCell(cell, crate::body::Qualification::NONE),
    ));
    context.bind_symbol_record(symbol_id, record_id);
    Some((symbol_id, name.to_owned(), cell))
}

pub(super) fn preregister_builtin_atomic_records(context: &mut SideTableContext<'_>) {
    // Visit every typed reference in the frozen syntax arena so builtin atomic
    // shorthands lower uniformly across locals, fields, variant payloads,
    // signatures, aliases, arrays, slices, references, and generic arguments.
    let dense_index = context.dense_index;
    for (_, type_ref) in dense_index.type_references.handles() {
        let _ = preregister_builtin_atomic_in_type_ref(context, type_ref);
    }
    // Also record builtin generic owner symbols (`Atomic<T>`, `u<N>`, `i<N>`)
    // that have no user `Item::Data` declaration.
    use symbol_resolved_trees::side_table::IntrinsicDeclaration as Intrinsic;
    for &(owner, kind) in &context.resolved.intrinsics {
        match kind {
            Intrinsic::Atomic => context.register_builtin_atomic_generic_symbol(owner.raw()),
            Intrinsic::Unsigned => context.register_builtin_unsigned_width_symbol(owner.raw()),
            Intrinsic::Signed => context.register_builtin_signed_width_symbol(owner.raw()),
            Intrinsic::BuildFacet(_)
            | Intrinsic::BuildFacetMethod(_)
            | Intrinsic::CompositionMode
            | Intrinsic::TypeWitness
            | Intrinsic::Strict
            | Intrinsic::Binary32
            | Intrinsic::Binary64
            | Intrinsic::Old
            | Intrinsic::IntegerBounds
            | Intrinsic::IntegerCarrier
            | Intrinsic::FixedWidthInteger
            | Intrinsic::IntegerQuotient
            | Intrinsic::IntegerRemainder
            | Intrinsic::Wrapping
            | Intrinsic::Saturating
            | Intrinsic::Trapping
            | Intrinsic::MathematicalInteger
            | Intrinsic::Natural
            | Intrinsic::NaturalZero
            | Intrinsic::NaturalSuccessor
            | Intrinsic::FloatMeaning
            | Intrinsic::FloatClass
            | Intrinsic::FloatProjection32
            | Intrinsic::FloatProjection64
            | Intrinsic::FloatSemantics
            | Intrinsic::FloatComparison
            | Intrinsic::Proposition
            | Intrinsic::UniverseLevel
            | Intrinsic::Identity
            | Intrinsic::ProofEmpty
            | Intrinsic::ProofAbsurd
            | Intrinsic::ProofBoxIntro
            | Intrinsic::ProofUnbox
            | Intrinsic::ProofOpenBox
            | Intrinsic::ProofSquashIntro
            | Intrinsic::ProofOpenSquash
            | Intrinsic::ProofReflexivity
            | Intrinsic::ProofEliminateIdentity
            | Intrinsic::ProofMaximumLevel
            | Intrinsic::Boolean
            | Intrinsic::Accessor
            | Intrinsic::LayoutStorage
            | Intrinsic::CodeLayout
            | Intrinsic::CodeLayoutRecord
            | Intrinsic::Predicate
            | Intrinsic::Snapshot
            | Intrinsic::Remainder
            | Intrinsic::Embed
            | Intrinsic::AddressBound
            | Intrinsic::Extent
            | Intrinsic::Address
            | Intrinsic::Reflection
            | Intrinsic::InspectRecordFields
            | Intrinsic::VisitRuntimeFields
            | Intrinsic::VisitRuntimeFieldsMut
            | Intrinsic::VisitActiveFields
            | Intrinsic::VisitActiveFieldsMut
            | Intrinsic::FieldInfo
            | Intrinsic::CaseInfo
            | Intrinsic::AtomicFence
            | Intrinsic::AtomicOutcome(_)
            | Intrinsic::Quantity
            | Intrinsic::IntervalSet
            | Intrinsic::MachineControl
            | Intrinsic::Resident
            | Intrinsic::EachQuantity
            | Intrinsic::Each
            | Intrinsic::EachAt
            | Intrinsic::SparseEach
            | Intrinsic::SparseEachAt
            | Intrinsic::ActivationClaim
            | Intrinsic::BorrowingOpaqueActivation
            | Intrinsic::IsMere
            | Intrinsic::MereEquivalence
            | Intrinsic::QuotientLift
            | Intrinsic::UnsafeAtom(_)
            | Intrinsic::BuildPlan
            | Intrinsic::AssemblyMachineControl
            | Intrinsic::AssemblyPortIo
            | Intrinsic::AssemblyInterruptControl
            | Intrinsic::CryptoRound(_)
            | Intrinsic::Secrecy
            | Intrinsic::Classified
            | Intrinsic::SecretAlias
            | Intrinsic::SecretSelect
            | Intrinsic::SecretDeclassify
            | Intrinsic::DeclassificationService => {}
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
    machine_declaration: &Machine,
    skipped_data_symbols: &[u32],
) -> bool {
    for &state_handle in context
        .syntax
        .items
        .state_handles(machine_declaration.states)
    {
        let state = context.syntax.items.state(state_handle);
        for &param_handle in context.syntax.items.state_parameters(state.parameters) {
            let parameter = context.syntax.items.state_parameter(param_handle);
            if let Some(ty) = context.type_reference_type(parameter.type_reference)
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
    spec_type_arguments: &[u32],
) -> bool {
    type_id_has_uninstantiated_generic_param_depth(context, type_id, spec_type_arguments, 0)
}

pub(super) fn type_id_has_uninstantiated_generic_param_depth(
    context: &SideTableContext<'_>,
    type_id: TypeId,
    spec_type_arguments: &[u32],
    depth: usize,
) -> bool {
    if depth > 32 {
        return false;
    }
    let Some(row) = context.typed.type_pool.row(type_id) else {
        return false;
    };
    match row.kind {
        typed_trees::side_table::TypeKind::GenericParam => spec_type_arguments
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
                    spec_type_arguments,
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
                    spec_type_arguments,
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
                    spec_type_arguments,
                    depth + 1,
                )
            }),
        _ => false,
    }
}

pub(super) fn machine_has_uninstantiated_generic_param(
    context: &SideTableContext<'_>,
    machine_declaration: &Machine,
    spec_type_arguments: &[u32],
) -> bool {
    for &state_handle in context
        .syntax
        .items
        .state_handles(machine_declaration.states)
    {
        let state = context.syntax.items.state(state_handle);
        for &param_handle in context.syntax.items.state_parameters(state.parameters) {
            let parameter = context.syntax.items.state_parameter(param_handle);
            if let Some(ty) = context.type_reference_type(parameter.type_reference)
                && type_id_has_uninstantiated_generic_param(context, ty, spec_type_arguments)
            {
                return true;
            }
        }
        if state.return_type.is_valid()
            && let Some(ty) = context.type_reference_type(state.return_type)
            && type_id_has_uninstantiated_generic_param(context, ty, spec_type_arguments)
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
                    let source_id = ident.source_span().source_id;
                    for &item_handle in context.syntax.root_item_handles() {
                        if let Item::Machine(machine) = context.syntax.items.item(item_handle)
                            && machine.name.as_str(context.syntax) == name
                            && machine.name.source_span().source_id == source_id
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
            | Item::Machine(_)
            | Item::Const(_)
            | Item::Trait(_)
            | Item::Conformance(_)
            | Item::Domain(_) => {}
        }
    }
    out
}
