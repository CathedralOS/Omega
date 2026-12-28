use super::super::SideTableProviderSelection;
use prepared_source::side_table::{PreparedSideTable, SpecId};
use symbol_resolved_trees_to_typed_trees::TypedSyntaxProgram;
use syntax_trees::item::{
    ConformanceItem, ConformanceMember, ConstDefinition, DataDefinition, Item, Machine,
    TraitDefinition, TypeAliasDefinition,
};

#[derive(Clone, Copy)]
enum LayoutDeclaration<'syntax> {
    Machine(&'syntax Machine),
    Conformance(&'syntax ConformanceItem),
    Constant(&'syntax ConstDefinition),
    Data(&'syntax DataDefinition),
    Alias(&'syntax TypeAliasDefinition),
    Trait(&'syntax TraitDefinition),
    Method { owner: u32, ordinal: u32 },
}

fn member_machine(member: &ConformanceMember) -> Option<&Machine> {
    match member {
        ConformanceMember::Machine(machine)
        | ConformanceMember::TraitDefault { machine, .. }
        | ConformanceMember::Synthesized(machine) => Some(machine),
        ConformanceMember::Selection { .. } => None,
    }
}

// Index the frozen declarations once. Local references have no layout work of
// their own, and synthesized specializations can have high-bit symbol IDs, so
// use compact sorted rows rather than allocating up to the largest raw ID.
struct LayoutDemandIndex<'syntax> {
    declarations: Vec<(u32, LayoutDeclaration<'syntax>)>,
    specializations: Vec<(u32, SpecId)>,
}

impl<'syntax> LayoutDemandIndex<'syntax> {
    fn new(typed: &'syntax TypedSyntaxProgram, prepared: &PreparedSideTable) -> Self {
        let mut declarations = Vec::with_capacity(typed.ast.root_item_handles().len());
        for &handle in typed.ast.root_item_handles() {
            let Some(symbol) = typed.resolved.item_symbol(&typed.dense_index, handle) else {
                continue;
            };
            let declaration = match typed.ast.root_item(handle) {
                Item::Machine(machine) => LayoutDeclaration::Machine(machine),
                Item::Conformance(conformance) => {
                    for (ordinal, member) in typed
                        .ast
                        .items
                        .conformance_members(conformance.members)
                        .iter()
                        .enumerate()
                    {
                        if let Some(machine) = member_machine(member)
                            && let Some(member_symbol) = typed
                                .resolved
                                .conformance_member_symbol(symbol.raw(), ordinal)
                        {
                            declarations
                                .push((member_symbol.raw(), LayoutDeclaration::Machine(machine)));
                        }
                    }
                    LayoutDeclaration::Conformance(conformance)
                }
                Item::Const(constant) => LayoutDeclaration::Constant(constant),
                Item::Data(data) => LayoutDeclaration::Data(data),
                Item::TypeAlias(alias) => LayoutDeclaration::Alias(alias),
                Item::Trait(definition) => LayoutDeclaration::Trait(definition),
                Item::Use(_)
                | Item::Measure(_)
                | Item::Package(_)
                | Item::Domain(_)
                | Item::Capability(_) => continue,
            };
            declarations.push((symbol.raw(), declaration));
        }
        // Stage 02 records both boundary and ordinary methods with their
        // nominal owner. Identical signatures on different traits stay distinct.
        for &(member, owner, ordinal) in &typed.resolved.trait_members {
            declarations.push((
                member.raw(),
                LayoutDeclaration::Method {
                    owner: owner.raw(),
                    ordinal,
                },
            ));
        }
        declarations.sort_unstable_by_key(|&(symbol, _)| symbol);
        let mut specializations: Vec<_> = prepared
            .specs
            .iter()
            .enumerate()
            .map(|(slot, spec)| (spec.declaration_symbol_id, SpecId::from_zero_based(slot)))
            .collect();
        specializations.sort_by_key(|&(symbol, _)| symbol);
        Self {
            declarations,
            specializations,
        }
    }

    fn slot(&self, symbol: u32) -> Option<usize> {
        self.declarations
            .binary_search_by_key(&symbol, |&(key, _)| key)
            .ok()
    }

    fn declaration(&self, symbol: u32) -> Option<LayoutDeclaration<'syntax>> {
        self.slot(symbol).map(|slot| self.declarations[slot].1)
    }
}

// A declaration may already be queued as a root when a reference first
// selects its provider. Track the two events independently in each scope.
struct LayoutVisits {
    declarations: Vec<u64>,
    pending_references: Vec<u64>,
}

impl LayoutVisits {
    fn include_reference(&mut self, symbol: u32) {
        if let Some(word) = self.pending_references.get_mut(symbol as usize / 64) {
            *word |= 1u64 << (symbol % 64);
        }
    }

    fn take_reference(&mut self, symbol: u32) -> bool {
        // Bound scratch by the expression table. Sparse synthetic symbols
        // outside it still take the full lookup path.
        let Some(word) = self.pending_references.get_mut(symbol as usize / 64) else {
            return true;
        };
        let bit = 1u64 << (symbol % 64);
        let pending = *word & bit != 0;
        *word &= !bit;
        pending
    }
}

pub(in super::super) enum LayoutRoots<'a> {
    Product {
        entry: Option<SpecId>,
        symbols: &'a [u32],
    },
    Inspection(&'a [u32]),
    // Package declarations need proof for storage views, but merely
    // mentioning a layout in a signature or constant demands no geometry.
    Recasts(&'a [u32]),
}

#[inline]
fn bit_test_and_set(words: &mut [u64], index: usize) -> bool {
    let word = index >> 6;
    if word >= words.len() {
        return false;
    }
    let mask = 1u64 << (index & 63);
    let was_set = (words[word] & mask) != 0;
    words[word] |= mask;
    !was_set
}

// Only inspect arguments of calls reached by a layout walk. The generic
// arguments can be written on the call or on its callee name.
fn static_arguments<'syntax>(
    typed: &'syntax TypedSyntaxProgram,
    call: &'syntax syntax_trees::expression::TableCallExpression,
) -> &'syntax [syntax_trees::expression::StaticMachineArgument] {
    if !call.machine_arguments.is_empty() {
        return &call.machine_arguments;
    }
    if call.callee.is_valid()
        && let syntax_trees::expression::ExpressionNode::Name {
            application: Some(application),
            ..
        } = typed.ast.expressions.expression(call.callee)
    {
        return &application.arguments;
    }
    &[]
}

struct MachineAstSummary {
    ref_symbols: Box<[u32]>,
    seed_types: Box<[typed_trees::side_table::TypeId]>,
    recast_types: Box<[typed_trees::side_table::TypeId]>,
    const_calls: Box<[syntax_trees::expression::ExpressionHandle]>,
}

/// The declaration index and call graph are shared across all target scopes.
/// Only machines reached by a root walk need a body summary.
pub(in super::super) struct LayoutDemandShared<'syntax> {
    index: LayoutDemandIndex<'syntax>,
    specs_count: usize,
    spec_call_offsets: Box<[usize]>,
    spec_call_targets: Box<[prepared_source::side_table::PreparedCallTarget]>,
    layout_storage_symbols_sorted: Box<[u32]>,
    base_reference_filter: Box<[u64]>,
    machine_summaries: Box<[std::cell::OnceCell<MachineAstSummary>]>,
}

impl<'syntax> LayoutDemandShared<'syntax> {
    fn build_spec_call_csr(
        prepared: &PreparedSideTable,
    ) -> (
        Box<[usize]>,
        Box<[prepared_source::side_table::PreparedCallTarget]>,
    ) {
        use prepared_source::side_table::PreparedCallTarget;
        let spec_count = prepared.specs.len();
        let mut spec_call_offsets = vec![0usize; spec_count + 1];
        for entry in &prepared.closed_calls {
            let slot = entry.caller_spec.raw().saturating_sub(1) as usize;
            if slot < spec_count {
                spec_call_offsets[slot + 1] += 1;
            }
        }
        for slot in 0..spec_count {
            spec_call_offsets[slot + 1] += spec_call_offsets[slot];
        }
        let mut spec_call_targets = vec![PreparedCallTarget::Missing; prepared.closed_calls.len()];
        let mut spec_call_cursors = spec_call_offsets[..spec_count].to_vec();
        for entry in &prepared.closed_calls {
            let slot = entry.caller_spec.raw().saturating_sub(1) as usize;
            if slot < spec_count {
                let cursor = spec_call_cursors[slot];
                spec_call_targets[cursor] = entry.target;
                spec_call_cursors[slot] = cursor + 1;
            }
        }
        (
            spec_call_offsets.into_boxed_slice(),
            spec_call_targets.into_boxed_slice(),
        )
    }

    pub(in super::super) fn new(
        typed: &'syntax TypedSyntaxProgram,
        prepared: &PreparedSideTable,
    ) -> Self {
        let index = LayoutDemandIndex::new(typed, prepared);
        let specs_count = prepared.specs.len();
        let (spec_call_offsets, spec_call_targets) = Self::build_spec_call_csr(prepared);
        let mut layout_storage_symbols_sorted: Vec<u32> = typed
            .resolved
            .layout_storage_symbols
            .iter()
            .map(|symbol| symbol.raw())
            .collect();
        layout_storage_symbols_sorted.sort_unstable();
        layout_storage_symbols_sorted.dedup();
        let mut base_reference_filter =
            vec![0u64; typed.resolved.expr_syms.as_slice().len().div_ceil(64)];
        for &(symbol, _) in &index.declarations {
            if let Some(word) = base_reference_filter.get_mut(symbol as usize / 64) {
                *word |= 1u64 << (symbol % 64);
            }
        }
        for &(symbol, _) in &index.specializations {
            if let Some(word) = base_reference_filter.get_mut(symbol as usize / 64) {
                *word |= 1u64 << (symbol % 64);
            }
        }
        let declaration_count = index.declarations.len();
        let machine_summaries: Box<[std::cell::OnceCell<MachineAstSummary>]> = (0
            ..declaration_count)
            .map(|_| std::cell::OnceCell::new())
            .collect();
        Self {
            index,
            specs_count,
            spec_call_offsets,
            spec_call_targets,
            layout_storage_symbols_sorted: layout_storage_symbols_sorted.into_boxed_slice(),
            base_reference_filter: base_reference_filter.into_boxed_slice(),
            machine_summaries,
        }
    }

    #[inline]
    pub(in super::super) fn specs_count(&self) -> usize {
        self.specs_count
    }

    /// Refresh specialization-dependent call and symbol indices after layout
    /// settlement appends new specializations, preserving frozen declaration
    /// indices and already-built per-machine AST summaries across targets.
    pub(in super::super) fn update_prepared(&mut self, prepared: &PreparedSideTable) {
        let new_specs_count = prepared.specs.len();
        if new_specs_count == self.specs_count {
            return;
        }
        let mut specializations: Vec<(u32, SpecId)> = prepared
            .specs
            .iter()
            .enumerate()
            .map(|(slot, spec)| (spec.declaration_symbol_id, SpecId::from_zero_based(slot)))
            .collect();
        specializations.sort_by_key(|&(symbol, _)| symbol);
        for &(symbol, _) in &specializations {
            if let Some(word) = self.base_reference_filter.get_mut(symbol as usize / 64) {
                *word |= 1u64 << (symbol % 64);
            }
        }
        self.index.specializations = specializations;
        let (spec_call_offsets, spec_call_targets) = Self::build_spec_call_csr(prepared);
        self.spec_call_offsets = spec_call_offsets;
        self.spec_call_targets = spec_call_targets;
        self.specs_count = new_specs_count;
    }
}

#[cfg(test)]
pub(in super::super) fn collect_demanded_layout_storage_types_for_scope(
    typed: &TypedSyntaxProgram,
    prepared: &PreparedSideTable,
    roots: LayoutRoots<'_>,
    scope_providers: &[SideTableProviderSelection],
    prepared_provider_selections: &[prepared_typed_trees_to_lowered_program::side_table_lowering::PreparedProviderSelection],
    scope_target: Option<&str>,
) -> Vec<crate::compile_time_invocations::DemandedLayoutStorage> {
    if typed.resolved.layout_storage_symbols.is_empty() {
        return Vec::new();
    }
    let shared = LayoutDemandShared::new(typed, prepared);
    collect_demanded_layout_storage_types_with_shared(
        typed,
        prepared,
        &shared,
        roots,
        scope_providers,
        prepared_provider_selections,
        scope_target,
    )
}

pub(in super::super) fn collect_demanded_layout_storage_types_with_shared(
    typed: &TypedSyntaxProgram,
    prepared: &PreparedSideTable,
    shared: &LayoutDemandShared<'_>,
    roots: LayoutRoots<'_>,
    scope_providers: &[SideTableProviderSelection],
    prepared_provider_selections: &[prepared_typed_trees_to_lowered_program::side_table_lowering::PreparedProviderSelection],
    scope_target: Option<&str>,
) -> Vec<crate::compile_time_invocations::DemandedLayoutStorage> {
    use crate::compile_time_invocations::DemandedLayoutStorage;
    use prepared_source::side_table::PreparedCallTarget;
    use syntax_trees::expression::{ExpressionHandle, ExpressionNode};
    use syntax_trees::item::DataMember;
    use syntax_trees::statement::{StatementHandle, StatementNode};
    use typed_trees::side_table::{TypeId, TypeKind};

    if shared.layout_storage_symbols_sorted.is_empty() {
        return Vec::new();
    }

    let inspecting = !matches!(roots, LayoutRoots::Product { .. });
    let recasts_only = matches!(roots, LayoutRoots::Recasts(_));
    let (entry_specialization, root_symbols) = match roots {
        LayoutRoots::Product { entry, symbols } => (entry, symbols),
        LayoutRoots::Inspection(symbols) | LayoutRoots::Recasts(symbols) => (None, symbols),
    };
    let index = &shared.index;
    let spec_call_offsets = shared.spec_call_offsets.as_ref();
    let spec_call_targets = shared.spec_call_targets.as_ref();
    let layout_storage_symbols_sorted = shared.layout_storage_symbols_sorted.as_ref();
    let spec_count = prepared.specs.len();
    let type_row_count = typed.typed.type_pool.rows.len();
    let declaration_count = index.declarations.len();
    let mut visited_specs = vec![0u64; spec_count.div_ceil(64)];
    let mut spec_worklist: Vec<SpecId> = Vec::new();
    let mut visited_types = vec![0u64; type_row_count.div_ceil(64)];
    let mut type_worklist: Vec<TypeId> = Vec::new();
    let mut visited_data_symbols = vec![0u64; declaration_count.div_ceil(64)];
    let mut visited_symbols = LayoutVisits {
        declarations: vec![0u64; declaration_count.div_ceil(64)],
        pending_references: shared.base_reference_filter.to_vec(),
    };
    // Only these symbols can add a declaration, specialization or provider.
    // Trait members are indexed as declarations. A provider subject can
    // also be imported without a declaration in this syntax tree.
    for choice in scope_providers {
        visited_symbols.include_reference(choice.subject.symbol.raw());
    }
    for selection in prepared_provider_selections {
        visited_symbols.include_reference(selection.trait_symbol_id);
    }
    let mut scope_provider_index: Vec<(u32, u32)> = Vec::with_capacity(scope_providers.len());
    for choice in scope_providers {
        let conformance_raw = choice.provider.symbol.raw();
        if conformance_raw != 0 {
            scope_provider_index.push((choice.subject.symbol.raw(), conformance_raw));
        }
    }
    scope_provider_index.sort_unstable_by_key(|&(subject, _)| subject);
    let mut selection_index: Vec<(u32, u32)> =
        Vec::with_capacity(prepared_provider_selections.len());
    for selection in prepared_provider_selections {
        if !selection.selected || selection.conformance_symbol_id == 0 {
            continue;
        }
        if let Some(target_name) = scope_target
            && !selection.target_name.is_empty()
            && selection.target_name.as_ref() != target_name
        {
            continue;
        }
        selection_index.push((selection.trait_symbol_id, selection.conformance_symbol_id));
    }
    selection_index.sort_unstable_by_key(|&(trait_symbol, _)| trait_symbol);

    let mut demanded_plain_seen = if layout_storage_symbols_sorted.is_empty() {
        Vec::new()
    } else {
        vec![0u64; type_row_count.div_ceil(64)]
    };
    let mut symbol_worklist = Vec::new();
    let mut demanded: Vec<DemandedLayoutStorage> = Vec::new();
    let carries_layout = |type_id| {
        matches!(
            typed.typed.type_pool.kind(type_id),
            Some(
                TypeKind::Reference
                    | TypeKind::Slice
                    | TypeKind::Array
                    | TypeKind::Tuple
                    | TypeKind::GenericInstance
                    | TypeKind::Data
            )
        )
    };

    let enqueue_spec = |spec_id: SpecId, visited: &mut [u64], queue: &mut Vec<SpecId>| {
        let slot = spec_id.raw().saturating_sub(1) as usize;
        if slot < spec_count && bit_test_and_set(visited, slot) {
            queue.push(spec_id);
        }
    };
    let enqueue_type = |type_id: TypeId, visited: &mut [u64], queue: &mut Vec<TypeId>| {
        let slot = type_id.raw().saturating_sub(1) as usize;
        if slot < type_row_count && carries_layout(type_id) && bit_test_and_set(visited, slot) {
            queue.push(type_id);
        }
    };
    let seed_type = |ty, visited: &mut [u64], worklist: &mut Vec<TypeId>| {
        if !recasts_only {
            enqueue_type(ty, visited, worklist);
        }
    };
    let enqueue_symbol = |symbol_raw: u32,
                          visited_syms: &mut LayoutVisits,
                          sym_queue: &mut Vec<usize>,
                          visited_specs: &mut [u64],
                          spec_worklist: &mut Vec<SpecId>| {
        if symbol_raw == 0 {
            return;
        }
        if let Some(slot) = index.slot(symbol_raw) {
            if !bit_test_and_set(&mut visited_syms.declarations, slot) {
                return;
            }
            sym_queue.push(slot);
        }
        // A prepared specialization can exist without a root syntax item.
        let first = index
            .specializations
            .partition_point(|&(symbol, _)| symbol < symbol_raw);
        for &(symbol, spec) in &index.specializations[first..] {
            if symbol != symbol_raw {
                break;
            }
            enqueue_spec(spec, visited_specs, spec_worklist);
        }
    };

    let resolve_trait_member = |symbol: u32| -> Option<(u32, &str)> {
        let LayoutDeclaration::Method { owner, ordinal } = index.declaration(symbol)? else {
            return None;
        };
        let LayoutDeclaration::Trait(definition) = index.declaration(owner)? else {
            return None;
        };
        let signature = *typed
            .ast
            .items
            .state_signatures(definition.machines)
            .get(ordinal as usize)?;
        Some((
            owner,
            typed
                .ast
                .items
                .state_signature(signature)
                .name
                .as_str(&typed.ast),
        ))
    };

    // Resolve active provider conformance symbols for a trait or trait-member symbol in this scope.
    let collect_sorted_matches = |table: &[(u32, u32)], key: u32, out: &mut Vec<u32>| {
        let start = table.partition_point(|&(subject, _)| subject < key);
        for &(subject, conformance_raw) in &table[start..] {
            if subject != key {
                break;
            }
            if !out.contains(&conformance_raw) {
                out.push(conformance_raw);
            }
        }
    };
    let provider_conformances_for_symbol = |symbol_raw: u32| -> Vec<u32> {
        let owner_trait_raw = resolve_trait_member(symbol_raw).map(|(owner, _)| owner);
        let mut conformances = Vec::new();
        if !scope_provider_index.is_empty() {
            collect_sorted_matches(&scope_provider_index, symbol_raw, &mut conformances);
            if let Some(owner_raw) = owner_trait_raw
                && owner_raw != symbol_raw
            {
                collect_sorted_matches(&scope_provider_index, owner_raw, &mut conformances);
            }
        }
        if conformances.is_empty() && !selection_index.is_empty() {
            collect_sorted_matches(&selection_index, symbol_raw, &mut conformances);
            if let Some(owner_raw) = owner_trait_raw
                && owner_raw != symbol_raw
            {
                collect_sorted_matches(&selection_index, owner_raw, &mut conformances);
            }
        }
        conformances
    };

    // An uncalled helper is still lowered for proof. Follow just the
    // concrete member it calls, including calls made by that member.
    // A trait reference alone cannot demand a whole provider, and only
    // executable roots instantiate generic provider applications.
    let provider_roots = |symbol: u32| -> Vec<u32> {
        if !inspecting {
            return provider_conformances_for_symbol(symbol);
        }
        let Some((_, method)) = resolve_trait_member(symbol) else {
            return Vec::new();
        };
        provider_conformances_for_symbol(symbol)
            .into_iter()
            .filter_map(|owner| {
                let LayoutDeclaration::Conformance(provider) = index.declaration(owner)? else {
                    return None;
                };
                if !provider.type_parameters.is_empty() {
                    return None;
                }
                let ordinal = typed
                    .ast
                    .items
                    .conformance_members(provider.members)
                    .iter()
                    .position(|member| {
                        member_machine(member).is_some_and(|machine| {
                            machine.type_parameters.is_empty()
                                && machine.name.as_str(&typed.ast) == method
                        })
                    })?;
                typed
                    .resolved
                    .conformance_member_symbol(owner, ordinal)
                    .map(|symbol| symbol.raw())
            })
            .collect()
    };

    let enqueue_reference = |symbol,
                             visited_syms: &mut LayoutVisits,
                             sym_queue: &mut Vec<usize>,
                             visited_specs: &mut [u64],
                             spec_worklist: &mut Vec<SpecId>| {
        // Body walks and specializations share the same provider choices.
        // Keep per-call layout arguments in the expression walk below.
        if !visited_syms.take_reference(symbol) {
            return;
        }
        enqueue_symbol(
            symbol,
            visited_syms,
            sym_queue,
            visited_specs,
            spec_worklist,
        );
        for implementation in provider_roots(symbol) {
            enqueue_symbol(
                implementation,
                visited_syms,
                sym_queue,
                visited_specs,
                spec_worklist,
            );
        }
    };

    let extract_call_const_u64_args =
        |call: &syntax_trees::expression::TableCallExpression| -> Vec<(usize, u64)> {
            let static_args = static_arguments(typed, call);
            let mut const_args = Vec::new();
            for (argument_index, argument) in static_args.iter().enumerate() {
                if let Some(lit) = &argument.const_literal {
                    if let Some(const_value) = lit.value_u64() {
                        const_args.push((argument_index, const_value));
                    }
                } else if argument.type_reference.is_valid()
                    && let syntax_trees::types::TypeReferenceNode::ConstExpression(expr_handle) =
                        *typed
                            .ast
                            .type_references
                            .type_reference(argument.type_reference)
                {
                    if let ExpressionNode::Integer(lit) =
                        typed.ast.expressions.expression(expr_handle)
                    {
                        if let Some(const_value) = lit.value_u64() {
                            const_args.push((argument_index, const_value));
                        }
                    } else if let Some(slot) = typed.dense_index.expression_slot(expr_handle)
                        && let Some(prepared_source::side_table::PreparedConstValue::Uint(
                            const_value,
                        )) = prepared.expression_const_value(slot)
                    {
                        const_args.push((argument_index, const_value));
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
            let mut constant_value_by_parameter_symbol: Vec<(u32, u64)> = Vec::new();
            for &(arg_idx, const_value) in const_args {
                if let Some(tp) = member_tparams.get(arg_idx)
                    && let Some(tp_sym) = typed.resolved.parameter_symbol(tp.name.source_span())
                {
                    constant_value_by_parameter_symbol.push((tp_sym.raw(), const_value));
                }
            }
            let mut inspect_ty = |ty: TypeId| {
                let Some(row) = typed.typed.type_pool.row(ty) else {
                    return;
                };
                if row.kind != TypeKind::GenericInstance
                    || layout_storage_symbols_sorted
                        .binary_search(&row.data_first)
                        .is_err()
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
                let policy_arguments = typed
                    .typed
                    .type_pool
                    .arguments_slice(policy_row.data_second, policy_row.data_third);
                let mut overrides = Vec::new();
                for (p_idx, &p_raw) in policy_arguments.iter().enumerate() {
                    if let Some(p_ty) = TypeId::new(p_raw)
                        && let Some(p_row) = typed.typed.type_pool.row(p_ty)
                        && matches!(p_row.kind, TypeKind::GenericParam | TypeKind::Data)
                    {
                        if let Some(&(_, const_value)) = constant_value_by_parameter_symbol
                            .iter()
                            .find(|&&(sym_raw, _)| sym_raw == p_row.data_first)
                        {
                            overrides.push((p_idx, const_value));
                        } else if p_row.kind == TypeKind::GenericParam
                            && let Some(&(_, const_value)) = const_args
                                .iter()
                                .find(|&&(arg_idx, _)| arg_idx == p_row.data_second as usize)
                        {
                            overrides.push((p_idx, const_value));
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
                    let parameter = typed.ast.items.state_parameter(param_handle);
                    if let Some(slot) = typed
                        .dense_index
                        .type_reference_slot(parameter.type_reference)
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
                    if let StatementNode::LocalData(local_handle) =
                        typed.ast.statements.statement(stmt_handle)
                        && {
                            let local = typed.ast.statements.local_data(*local_handle);
                            local.type_reference.is_valid()
                        }
                        && let Some(slot) = typed.dense_index.type_reference_slot(
                            typed
                                .ast
                                .statements
                                .local_data(*local_handle)
                                .type_reference,
                        )
                        && let Some(ty) = typed.typed.type_reference_type(slot)
                    {
                        inspect_ty(ty);
                    }
                }
            }
        };

    let collect_generic_provider_call_layouts =
        |expr_handle: ExpressionHandle, demanded: &mut Vec<DemandedLayoutStorage>| {
            if recasts_only {
                return;
            }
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
                if inspecting {
                    return;
                }
                for conf_raw in provider_conformances_for_symbol(callee_sym_raw) {
                    let Some(LayoutDeclaration::Conformance(conformance)) =
                        index.declaration(conf_raw)
                    else {
                        continue;
                    };
                    for machine in typed
                        .ast
                        .items
                        .conformance_members(conformance.members)
                        .iter()
                        .filter_map(member_machine)
                    {
                        if machine.name.as_str(&typed.ast) == method_name {
                            collect_machine_const_override_layouts(machine, &const_args, demanded);
                        }
                    }
                }
            } else if let Some(LayoutDeclaration::Machine(machine)) =
                index.declaration(callee_sym_raw)
            {
                collect_machine_const_override_layouts(machine, &const_args, demanded);
            }
        };

    // Walk all AST statements & expressions of a reachable machine so monomorphic
    // machines (whose PreparedSideTable specs have `body_expression_count == 0`)
    // and alternate-target provider defaults still contribute their full layout demand.
    // Each walk drains these stacks, so retain their capacity across declarations.
    let mut stmt_stack: Vec<StatementHandle> = Vec::new();
    let mut expression_stack: Vec<ExpressionHandle> = Vec::new();
    let mut visit_machine_ast =
        |machine: &Machine,
         visited_syms: &mut LayoutVisits,
         sym_queue: &mut Vec<usize>,
         visited_specs: &mut [u64],
         spec_worklist: &mut Vec<SpecId>,
         visited_types: &mut [u64],
         type_worklist: &mut Vec<TypeId>,
         demanded: &mut Vec<DemandedLayoutStorage>| {
            let mut machine_stack: Vec<&Machine> = vec![machine];

            while let Some(cur_machine) = machine_stack.pop() {
                for &state_handle in typed.ast.items.state_handles(cur_machine.states) {
                    let state = typed.ast.items.state(state_handle);
                    for &param_handle in typed.ast.items.state_parameters(state.parameters) {
                        let parameter = typed.ast.items.state_parameter(param_handle);
                        if let Some(slot) = typed
                            .dense_index
                            .type_reference_slot(parameter.type_reference)
                            && let Some(ty) = typed.typed.type_reference_type(slot)
                        {
                            seed_type(ty, visited_types, type_worklist);
                        }
                    }
                    if state.return_type.is_valid()
                        && let Some(slot) = typed.dense_index.type_reference_slot(state.return_type)
                        && let Some(ty) = typed.typed.type_reference_type(slot)
                    {
                        seed_type(ty, visited_types, type_worklist);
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

            while !stmt_stack.is_empty() || !expression_stack.is_empty() {
                while let Some(stmt_handle) = stmt_stack.pop() {
                    match typed.ast.statements.statement(stmt_handle) {
                        StatementNode::LocalData(local_handle) => {
                            let local = typed.ast.statements.local_data(*local_handle);
                            if local.type_reference.is_valid()
                                && let Some(slot) =
                                    typed.dense_index.type_reference_slot(local.type_reference)
                                && let Some(ty) = typed.typed.type_reference_type(slot)
                            {
                                seed_type(ty, visited_types, type_worklist);
                            }
                            if local.initial_value.is_valid() {
                                expression_stack.push(local.initial_value);
                            }
                        }
                        StatementNode::Assignment(assign) => {
                            if assign.target.is_valid() {
                                expression_stack.push(assign.target);
                            }
                            if assign.value.is_valid() {
                                expression_stack.push(assign.value);
                            }
                        }
                        StatementNode::Call(call_stmt) => {
                            if call_stmt.expression.is_valid() {
                                expression_stack.push(call_stmt.expression);
                            }
                        }
                        StatementNode::Expression(expr) => {
                            if expr.is_valid() {
                                expression_stack.push(*expr);
                            }
                        }
                        StatementNode::ProofOutputBindingStatement(binding) => {
                            if binding.call.is_valid() {
                                expression_stack.push(binding.call);
                            }
                        }
                        StatementNode::Dispatch(dispatch_handle) => {
                            let dispatch = typed.ast.statements.dispatch(*dispatch_handle);
                            dispatch.visit_operands(&typed.ast, |expr| {
                                if expr.is_valid() {
                                    expression_stack.push(expr);
                                }
                            });
                        }
                        StatementNode::Transition(transition_handle) => {
                            let transition = typed.ast.statements.transition(*transition_handle);
                            for pat in typed
                                .ast
                                .statements
                                .transition_patterns(transition.patterns)
                            {
                                if pat.subject.is_valid() {
                                    expression_stack.push(pat.subject);
                                }
                            }
                            if let syntax_trees::statement::TransitionGuardNode::When(guard) =
                                transition.guard
                                && guard.is_valid()
                            {
                                expression_stack.push(guard);
                            }
                            if let Some(expr) = typed
                                .ast
                                .statements
                                .transition_target(transition.target)
                                .expression()
                                && expr.is_valid()
                            {
                                expression_stack.push(expr);
                            }
                        }
                        StatementNode::Assembly(_)
                        | StatementNode::RootBinding(_)
                        | StatementNode::AssemblyFact(_)
                        | StatementNode::AuthoredAssembly(_) => {}
                    }
                }
                while let Some(expr_handle) = expression_stack.pop() {
                    if !expr_handle.is_valid() {
                        continue;
                    }
                    if let Some(expr_slot) = typed.dense_index.expression_slot(expr_handle) {
                        if let Some(ty) = typed.typed.expression_type(expr_slot) {
                            seed_type(ty, visited_types, type_worklist);
                        }
                        if let Some(sym_raw) =
                            typed.resolved.expr_syms.get_raw_slot(expr_slot as usize)
                        {
                            enqueue_reference(
                                sym_raw,
                                visited_syms,
                                sym_queue,
                                visited_specs,
                                spec_worklist,
                            );
                        }
                    }
                    match typed.ast.expressions.expression(expr_handle) {
                        ExpressionNode::Call(call) => {
                            if typed.dense_index.expression_slot(expr_handle).is_some() {
                                collect_generic_provider_call_layouts(expr_handle, demanded);
                            }
                            if call.callee.is_valid() {
                                expression_stack.push(call.callee);
                            }
                            if call.receiver.is_valid() {
                                expression_stack.push(call.receiver);
                            }
                            for &argument in
                                typed.ast.expressions.expression_handles(call.arguments)
                            {
                                expression_stack.push(argument);
                            }
                        }
                        ExpressionNode::Block(block) => {
                            for &stmt in typed.ast.statements.block_statements(block.statements) {
                                stmt_stack.push(stmt);
                            }
                            if block.tail.is_valid() {
                                expression_stack.push(block.tail);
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
                                    expression_stack.push(cap.subject);
                                }
                            }
                            for arm in typed.ast.expressions.match_arms(match_expr.arms) {
                                if arm.guard.is_valid() {
                                    expression_stack.push(arm.guard);
                                }
                                if arm.value.is_valid() {
                                    expression_stack.push(arm.value);
                                }
                            }
                        }
                        ExpressionNode::Binary(bin) => {
                            expression_stack.push(bin.left);
                            expression_stack.push(bin.right);
                        }
                        ExpressionNode::Unary(un) => expression_stack.push(un.operand),
                        ExpressionNode::Cast(cast_handle) => {
                            let cast = typed.ast.expressions.cast(*cast_handle);
                            expression_stack.push(cast.value);
                            // Only a reached storage recast needs both exact
                            // representations during declaration inspection.
                            if recasts_only && cast.form.recast_access().is_some() {
                                for endpoint in [cast.value, expr_handle] {
                                    if let Some(slot) = typed.dense_index.expression_slot(endpoint)
                                        && let Some(ty) = typed.typed.expression_type(slot)
                                    {
                                        enqueue_type(ty, visited_types, type_worklist);
                                    }
                                }
                            }
                            if cast.target_type.is_valid()
                                && let Some(slot) =
                                    typed.dense_index.type_reference_slot(cast.target_type)
                                && let Some(ty) = typed.typed.type_reference_type(slot)
                            {
                                seed_type(ty, visited_types, type_worklist);
                            }
                        }
                        ExpressionNode::Indexed(indexed) => {
                            expression_stack.push(indexed.collection);
                            expression_stack.push(indexed.index);
                        }
                        ExpressionNode::Member(mem_handle) => expression_stack
                            .push(typed.ast.expressions.member(*mem_handle).receiver),
                        ExpressionNode::Borrow(borrow) => expression_stack.push(borrow.target),
                        ExpressionNode::ArrayLiteral(span) => {
                            for &elem in typed.ast.expressions.expression_handles(*span) {
                                expression_stack.push(elem);
                            }
                        }
                        ExpressionNode::StructLiteral(lit_handle) => {
                            let lit = typed.ast.expressions.struct_literal(*lit_handle);
                            for field in typed.ast.expressions.struct_fields(lit.fields) {
                                expression_stack.push(field.value);
                            }
                        }
                        ExpressionNode::Range(range) => {
                            expression_stack.push(range.start);
                            expression_stack.push(range.end);
                        }
                        ExpressionNode::Membership(mem_handle) => expression_stack
                            .push(typed.ast.expressions.membership(*mem_handle).value),
                        ExpressionNode::Atomic(atomic) => {
                            expression_stack.push(atomic.value);
                            expression_stack.push(atomic.result);
                        }
                        ExpressionNode::RequirementBinding(rb) => expression_stack.push(rb.machine),
                        ExpressionNode::TypeExpression(tref) | ExpressionNode::ZeroValue(tref) => {
                            if tref.is_valid()
                                && let Some(slot) = typed.dense_index.type_reference_slot(*tref)
                                && let Some(ty) = typed.typed.type_reference_type(slot)
                            {
                                seed_type(ty, visited_types, type_worklist);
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

    let mut summary_stmt_stack: Vec<StatementHandle> = Vec::new();
    let mut summary_expr_stack: Vec<ExpressionHandle> = Vec::new();
    while !spec_worklist.is_empty() || !symbol_worklist.is_empty() {
        while let Some(slot) = symbol_worklist.pop() {
            let (symbol_raw, declaration) = index.declarations[slot];
            match declaration {
                LayoutDeclaration::Machine(machine) => {
                    let summary = shared.machine_summaries[slot].get_or_init(|| {
                        let mut ref_symbols: Vec<u32> = Vec::new();
                        let mut seed_types: Vec<typed_trees::side_table::TypeId> = Vec::new();
                        let mut recast_types: Vec<typed_trees::side_table::TypeId> = Vec::new();
                        let mut const_calls: Vec<syntax_trees::expression::ExpressionHandle> =
                            Vec::new();
                        let mut machine_stack: Vec<&Machine> = vec![machine];
                        while let Some(cur_machine) = machine_stack.pop() {
                            for &state_handle in typed.ast.items.state_handles(cur_machine.states) {
                                let state = typed.ast.items.state(state_handle);
                                for &param_handle in
                                    typed.ast.items.state_parameters(state.parameters)
                                {
                                    let parameter = typed.ast.items.state_parameter(param_handle);
                                    if let Some(t_slot) = typed
                                        .dense_index
                                        .type_reference_slot(parameter.type_reference)
                                        && let Some(ty) = typed.typed.type_reference_type(t_slot)
                                        && carries_layout(ty)
                                    {
                                        seed_types.push(ty);
                                    }
                                }
                                if state.return_type.is_valid()
                                    && let Some(t_slot) =
                                        typed.dense_index.type_reference_slot(state.return_type)
                                    && let Some(ty) = typed.typed.type_reference_type(t_slot)
                                    && carries_layout(ty)
                                {
                                    seed_types.push(ty);
                                }
                                for &stmt_handle in typed.ast.items.statements(state.statements) {
                                    summary_stmt_stack.push(stmt_handle);
                                }
                            }
                            for nested_handle in cur_machine.nested_machines.handles() {
                                if let Item::Machine(nested) = typed.ast.items.item(nested_handle) {
                                    machine_stack.push(nested);
                                }
                            }
                        }
                        while !summary_stmt_stack.is_empty() || !summary_expr_stack.is_empty() {
                            while let Some(stmt_handle) = summary_stmt_stack.pop() {
                                match typed.ast.statements.statement(stmt_handle) {
                                    StatementNode::LocalData(local_handle) => {
                                        let local = typed.ast.statements.local_data(*local_handle);
                                        if local.type_reference.is_valid()
                                            && let Some(t_slot) = typed
                                                .dense_index
                                                .type_reference_slot(local.type_reference)
                                            && let Some(ty) =
                                                typed.typed.type_reference_type(t_slot)
                                            && carries_layout(ty)
                                        {
                                            seed_types.push(ty);
                                        }
                                        if local.initial_value.is_valid() {
                                            summary_expr_stack.push(local.initial_value);
                                        }
                                    }
                                    StatementNode::Assignment(assign) => {
                                        if assign.target.is_valid() {
                                            summary_expr_stack.push(assign.target);
                                        }
                                        if assign.value.is_valid() {
                                            summary_expr_stack.push(assign.value);
                                        }
                                    }
                                    StatementNode::Call(call_stmt) => {
                                        if call_stmt.expression.is_valid() {
                                            summary_expr_stack.push(call_stmt.expression);
                                        }
                                    }
                                    StatementNode::Expression(expr) => {
                                        if expr.is_valid() {
                                            summary_expr_stack.push(*expr);
                                        }
                                    }
                                    StatementNode::ProofOutputBindingStatement(binding) => {
                                        if binding.call.is_valid() {
                                            summary_expr_stack.push(binding.call);
                                        }
                                    }
                                    StatementNode::Dispatch(dispatch_handle) => {
                                        let dispatch =
                                            typed.ast.statements.dispatch(*dispatch_handle);
                                        dispatch.visit_operands(&typed.ast, |expr| {
                                            if expr.is_valid() {
                                                summary_expr_stack.push(expr);
                                            }
                                        });
                                    }
                                    StatementNode::Transition(transition_handle) => {
                                        let transition =
                                            typed.ast.statements.transition(*transition_handle);
                                        for pat in typed
                                            .ast
                                            .statements
                                            .transition_patterns(transition.patterns)
                                        {
                                            if pat.subject.is_valid() {
                                                summary_expr_stack.push(pat.subject);
                                            }
                                        }
                                        if let syntax_trees::statement::TransitionGuardNode::When(
                                            guard,
                                        ) = transition.guard
                                            && guard.is_valid()
                                        {
                                            summary_expr_stack.push(guard);
                                        }
                                        if let Some(expr) = typed
                                            .ast
                                            .statements
                                            .transition_target(transition.target)
                                            .expression()
                                            && expr.is_valid()
                                        {
                                            summary_expr_stack.push(expr);
                                        }
                                    }
                                    StatementNode::Assembly(_)
                                    | StatementNode::RootBinding(_)
                                    | StatementNode::AssemblyFact(_)
                                    | StatementNode::AuthoredAssembly(_) => {}
                                }
                            }
                            while let Some(expr_handle) = summary_expr_stack.pop() {
                                if !expr_handle.is_valid() {
                                    continue;
                                }
                                let expr_slot = typed.dense_index.expression_slot(expr_handle);
                                if let Some(e_slot) = expr_slot {
                                    if let Some(ty) = typed.typed.expression_type(e_slot)
                                        && carries_layout(ty)
                                    {
                                        seed_types.push(ty);
                                    }
                                    if let Some(sym_raw) =
                                        typed.resolved.expr_syms.get_raw_slot(e_slot as usize)
                                        && sym_raw != 0
                                    {
                                        ref_symbols.push(sym_raw);
                                    }
                                }
                                match typed.ast.expressions.expression(expr_handle) {
                                    ExpressionNode::Call(call) => {
                                        if expr_slot.is_some()
                                            && !static_arguments(typed, call).is_empty()
                                        {
                                            const_calls.push(expr_handle);
                                        }
                                        if call.callee.is_valid() {
                                            summary_expr_stack.push(call.callee);
                                        }
                                        if call.receiver.is_valid() {
                                            summary_expr_stack.push(call.receiver);
                                        }
                                        for &argument in
                                            typed.ast.expressions.expression_handles(call.arguments)
                                        {
                                            summary_expr_stack.push(argument);
                                        }
                                    }
                                    ExpressionNode::Block(block) => {
                                        for &stmt in
                                            typed.ast.statements.block_statements(block.statements)
                                        {
                                            summary_stmt_stack.push(stmt);
                                        }
                                        if block.tail.is_valid() {
                                            summary_expr_stack.push(block.tail);
                                        }
                                    }
                                    ExpressionNode::Match(match_expr) => {
                                        for &cap_handle in typed
                                            .ast
                                            .expressions
                                            .match_capture_handles(match_expr.subjects)
                                        {
                                            let cap =
                                                typed.ast.expressions.match_subject(cap_handle);
                                            if cap.subject.is_valid() {
                                                summary_expr_stack.push(cap.subject);
                                            }
                                        }
                                        for arm in typed.ast.expressions.match_arms(match_expr.arms)
                                        {
                                            if arm.guard.is_valid() {
                                                summary_expr_stack.push(arm.guard);
                                            }
                                            if arm.value.is_valid() {
                                                summary_expr_stack.push(arm.value);
                                            }
                                        }
                                    }
                                    ExpressionNode::Binary(bin) => {
                                        summary_expr_stack.push(bin.left);
                                        summary_expr_stack.push(bin.right);
                                    }
                                    ExpressionNode::Unary(un) => {
                                        summary_expr_stack.push(un.operand)
                                    }
                                    ExpressionNode::Cast(cast_handle) => {
                                        let cast = typed.ast.expressions.cast(*cast_handle);
                                        summary_expr_stack.push(cast.value);
                                        if cast.form.recast_access().is_some() {
                                            for endpoint in [cast.value, expr_handle] {
                                                if let Some(ep_slot) =
                                                    typed.dense_index.expression_slot(endpoint)
                                                    && let Some(ty) =
                                                        typed.typed.expression_type(ep_slot)
                                                    && carries_layout(ty)
                                                {
                                                    recast_types.push(ty);
                                                }
                                            }
                                        }
                                        if cast.target_type.is_valid()
                                            && let Some(t_slot) = typed
                                                .dense_index
                                                .type_reference_slot(cast.target_type)
                                            && let Some(ty) =
                                                typed.typed.type_reference_type(t_slot)
                                            && carries_layout(ty)
                                        {
                                            seed_types.push(ty);
                                        }
                                    }
                                    ExpressionNode::Indexed(idx) => {
                                        summary_expr_stack.push(idx.collection);
                                        summary_expr_stack.push(idx.index);
                                    }
                                    ExpressionNode::Member(mem_handle) => summary_expr_stack
                                        .push(typed.ast.expressions.member(*mem_handle).receiver),
                                    ExpressionNode::Borrow(borrow) => {
                                        summary_expr_stack.push(borrow.target)
                                    }
                                    ExpressionNode::ArrayLiteral(span) => {
                                        for &elem in typed.ast.expressions.expression_handles(*span)
                                        {
                                            summary_expr_stack.push(elem);
                                        }
                                    }
                                    ExpressionNode::StructLiteral(lit_handle) => {
                                        let lit = typed.ast.expressions.struct_literal(*lit_handle);
                                        for field in typed.ast.expressions.struct_fields(lit.fields)
                                        {
                                            summary_expr_stack.push(field.value);
                                        }
                                    }
                                    ExpressionNode::Range(range) => {
                                        summary_expr_stack.push(range.start);
                                        summary_expr_stack.push(range.end);
                                    }
                                    ExpressionNode::Membership(mem_handle) => summary_expr_stack
                                        .push(typed.ast.expressions.membership(*mem_handle).value),
                                    ExpressionNode::Atomic(atomic) => {
                                        summary_expr_stack.push(atomic.value);
                                        summary_expr_stack.push(atomic.result);
                                    }
                                    ExpressionNode::RequirementBinding(rb) => {
                                        summary_expr_stack.push(rb.machine)
                                    }
                                    ExpressionNode::TypeExpression(tref)
                                    | ExpressionNode::ZeroValue(tref) => {
                                        if tref.is_valid()
                                            && let Some(t_slot) =
                                                typed.dense_index.type_reference_slot(*tref)
                                            && let Some(ty) =
                                                typed.typed.type_reference_type(t_slot)
                                            && carries_layout(ty)
                                        {
                                            seed_types.push(ty);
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
                        ref_symbols.sort_unstable();
                        ref_symbols.dedup();
                        seed_types.sort_unstable_by_key(|ty| ty.raw());
                        seed_types.dedup();
                        recast_types.sort_unstable_by_key(|ty| ty.raw());
                        recast_types.dedup();
                        MachineAstSummary {
                            ref_symbols: ref_symbols.into_boxed_slice(),
                            seed_types: seed_types.into_boxed_slice(),
                            recast_types: recast_types.into_boxed_slice(),
                            const_calls: const_calls.into_boxed_slice(),
                        }
                    });
                    if !recasts_only {
                        for &ty in summary.seed_types.iter() {
                            enqueue_type(ty, &mut visited_types, &mut type_worklist);
                        }
                    } else {
                        for &ty in summary.recast_types.iter() {
                            enqueue_type(ty, &mut visited_types, &mut type_worklist);
                        }
                    }
                    for &sym_raw in summary.ref_symbols.iter() {
                        enqueue_reference(
                            sym_raw,
                            &mut visited_symbols,
                            &mut symbol_worklist,
                            &mut visited_specs,
                            &mut spec_worklist,
                        );
                    }
                    for &call_handle in summary.const_calls.iter() {
                        collect_generic_provider_call_layouts(call_handle, &mut demanded);
                    }
                }
                LayoutDeclaration::Conformance(conformance) => {
                    for (ordinal, member) in typed
                        .ast
                        .items
                        .conformance_members(conformance.members)
                        .iter()
                        .enumerate()
                    {
                        if let Some(member_symbol) = typed
                            .resolved
                            .conformance_member_symbol(symbol_raw, ordinal)
                        {
                            enqueue_symbol(
                                member_symbol.raw(),
                                &mut visited_symbols,
                                &mut symbol_worklist,
                                &mut visited_specs,
                                &mut spec_worklist,
                            );
                        } else if let Some(machine) = member_machine(member) {
                            // An unbound member has no worklist key. Walk its body here.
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
                    }
                }
                LayoutDeclaration::Constant(const_def) => {
                    if const_def.type_reference.is_valid()
                        && let Some(slot) = typed
                            .dense_index
                            .type_reference_slot(const_def.type_reference)
                        && let Some(ty) = typed.typed.type_reference_type(slot)
                    {
                        seed_type(ty, &mut visited_types, &mut type_worklist);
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
                }
                LayoutDeclaration::Data(_)
                | LayoutDeclaration::Alias(_)
                | LayoutDeclaration::Trait(_)
                | LayoutDeclaration::Method { .. } => {}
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

            let argument_start = entry.type_args.offset as usize;
            let argument_end = argument_start + entry.type_args.length as usize;
            for &raw_type in &prepared.spec_type_args[argument_start..argument_end] {
                if let Some(type_id) = TypeId::new(raw_type) {
                    seed_type(type_id, &mut visited_types, &mut type_worklist);
                }
            }

            let type_start = entry.specialized_types.offset as usize;
            let type_end = type_start + entry.specialized_types.length as usize;
            for &raw_type in &prepared.spec_expr_types[type_start..type_end] {
                if let Some(type_id) = TypeId::new(raw_type) {
                    seed_type(type_id, &mut visited_types, &mut type_worklist);
                }
            }

            let symbol_start = entry.specialized_symbols.offset as usize;
            let symbol_end = symbol_start + entry.specialized_symbols.length as usize;
            for &symbol_raw in &prepared.spec_expr_symbols[symbol_start..symbol_end] {
                if symbol_raw != 0 {
                    enqueue_reference(
                        symbol_raw,
                        &mut visited_symbols,
                        &mut symbol_worklist,
                        &mut visited_specs,
                        &mut spec_worklist,
                    );
                }
            }

            let expression_base = entry.body_expression_base;
            let expression_end = expression_base.saturating_add(entry.body_expression_count);
            for expr_slot in expression_base..expression_end {
                if let Some(type_id) = typed.typed.expression_type(expr_slot) {
                    seed_type(type_id, &mut visited_types, &mut type_worklist);
                }
                if let Some(call_target) = typed.typed.call_target_for_expression(expr_slot) {
                    enqueue_reference(
                        call_target,
                        &mut visited_symbols,
                        &mut symbol_worklist,
                        &mut visited_specs,
                        &mut spec_worklist,
                    );
                }
                if let Some(symbol_raw) = typed.resolved.expr_syms.get_raw_slot(expr_slot as usize)
                {
                    enqueue_reference(
                        symbol_raw,
                        &mut visited_symbols,
                        &mut symbol_worklist,
                        &mut visited_specs,
                        &mut spec_worklist,
                    );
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
                            for conf_raw in provider_roots(binding.requirement_symbol_id) {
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
                                visited_data: &mut [u64],
                                visited_types: &mut [u64],
                                type_worklist: &mut Vec<TypeId>| {
        let Some(slot) = index.slot(data_sym) else {
            return;
        };
        if !bit_test_and_set(visited_data, slot) {
            return;
        }
        match index.declarations[slot].1 {
            LayoutDeclaration::Data(data) => {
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
                                    && let Some(field_ty) = typed.typed.type_reference_type(slot)
                                {
                                    enqueue_type(field_ty, visited_types, type_worklist);
                                }
                            }
                        }
                        DataMember::Retired(_) => {}
                    }
                }
            }
            LayoutDeclaration::Alias(alias) => {
                if let Some(slot) = typed.dense_index.type_reference_slot(alias.expansion)
                    && let Some(target_ty) = typed.typed.type_reference_type(slot)
                {
                    enqueue_type(target_ty, visited_types, type_worklist);
                }
            }
            LayoutDeclaration::Conformance(_)
            | LayoutDeclaration::Machine(_)
            | LayoutDeclaration::Constant(_)
            | LayoutDeclaration::Trait(_)
            | LayoutDeclaration::Method { .. } => {}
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
                for &argument in typed
                    .typed
                    .type_pool
                    .arguments_slice(row.data_first, row.data_second)
                {
                    if let Some(arg_type) = TypeId::new(argument) {
                        enqueue_type(arg_type, &mut visited_types, &mut type_worklist);
                    }
                }
            }
            TypeKind::GenericInstance => {
                if layout_storage_symbols_sorted
                    .binary_search(&row.data_first)
                    .is_ok()
                {
                    let type_index = type_id.raw().saturating_sub(1) as usize;
                    if type_index < type_row_count && !demanded_plain_seen.is_empty() {
                        if bit_test_and_set(&mut demanded_plain_seen, type_index) {
                            demanded.push(DemandedLayoutStorage {
                                layout_type_id: type_id,
                                policy_const_overrides: Vec::new(),
                            });
                        }
                    } else {
                        let item = DemandedLayoutStorage {
                            layout_type_id: type_id,
                            policy_const_overrides: Vec::new(),
                        };
                        if !demanded.contains(&item) {
                            demanded.push(item);
                        }
                    }
                }
                for &argument in typed
                    .typed
                    .type_pool
                    .arguments_slice(row.data_second, row.data_third)
                {
                    if let Some(arg_type) = TypeId::new(argument) {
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
            TypeKind::Machine => {
                for &param in typed
                    .typed
                    .type_pool
                    .arguments_slice(row.data_first, row.data_second)
                {
                    if let Some(param_type) = TypeId::new(param) {
                        enqueue_type(param_type, &mut visited_types, &mut type_worklist);
                    }
                }
                if let Some(result_type) = TypeId::new(row.data_third) {
                    enqueue_type(result_type, &mut visited_types, &mut type_worklist);
                }
            }
            TypeKind::Unit
            | TypeKind::Bool
            | TypeKind::Never
            | TypeKind::Str
            | TypeKind::Int
            | TypeKind::Float
            | TypeKind::UntypedInt
            | TypeKind::UntypedFloat
            | TypeKind::GenericParam
            | TypeKind::MathematicalSort
            | TypeKind::MathematicalInteger
            | TypeKind::PolicyInteger
            | TypeKind::ConstInteger => {}
        }
    }

    demanded
}

#[test]
fn exported_layout_demand_with_many_boundary_methods_and_repeated_calls() {
    use std::fmt::Write;

    // A shared library can expose a small reachable body amid thousands of
    // boundary methods. Looking up every local by scanning all signatures and
    // then all boundary bindings makes this case cubic as the input grows.
    let mut source = String::from("public boundary trait Service {\n");
    for ordinal in 0..2048 {
        writeln!(source, "machine method{ordinal}() reaches none;").unwrap();
    }
    source.push_str(
        "}
        data Storage<Value, Policy> { value: Value; }
        data Policy {}
        machine consume(value: u32) { mutable slot: Storage<u32, Policy>; }
        machine unrelated() { mutable slot: Storage<u64, Policy>; }
        public machine exported(value: u32) {\n",
    );
    source.push_str(&"consume(value);\n".repeat(4096));
    source.push('}');

    let mut sources = crate::source_inputs::SourceMap::default();
    let file = sources.add_with_metadata(
        "export.omg".into(),
        source,
        ".".into(),
        None,
        source_admission::SourceOrigin::User,
    );
    let mut syntax = syntax_trees::SyntaxTrees::new(file.source_id);
    let mut scratch = tokens::TokenScratch::default();
    let tokens = source_lexer::lex_unit_reusing(&file.source, &mut scratch).unwrap();
    source_parser::parse_with_shared_source(
        &mut syntax,
        file.source_id,
        file.source.clone(),
        &tokens,
    )
    .unwrap();
    let resolved = syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(
        syntax_trees_to_symbol_resolved_trees::ResolutionRequest::new(syntax),
    );
    assert!(resolved.is_ok());
    let mut typed = symbol_resolved_trees_to_typed_trees::type_resolved_syntax_program(resolved);
    assert!(typed.is_ok());
    let symbol = |name: &str| {
        typed
            .ast
            .root_item_handles()
            .iter()
            .find_map(|&handle| {
                let identifier = match typed.ast.root_item(handle) {
                    Item::Data(data) => &data.name,
                    Item::Machine(machine) => &machine.name,
                    _ => return None,
                };
                (identifier.as_str(&typed.ast) == name).then(|| {
                    typed
                        .resolved
                        .item_symbol(&typed.dense_index, handle)
                        .unwrap()
                })
            })
            .unwrap()
    };
    let exported = symbol("exported");
    let unrelated = symbol("unrelated");
    let storage = symbol("Storage");
    typed.resolved.layout_storage_symbols.push(storage);
    let prepared = typed_trees_to_prepared_typed_trees::prepare_syntax_side_table(
        &typed.ast,
        &typed.dense_index,
        &typed.resolved,
        &typed.typed,
    );
    let demand = |root| {
        collect_demanded_layout_storage_types_for_scope(
            &typed,
            &prepared,
            LayoutRoots::Product {
                entry: None,
                symbols: &[root],
            },
            &[],
            &[],
            Some("windows_x86_64"),
        )
    };
    // Bound only the walk. Parsing, typing and preparation have separate costs.
    let start = std::time::Instant::now();
    let reachable = demand(exported.raw());
    let elapsed = start.elapsed();
    assert!(
        elapsed < std::time::Duration::from_secs(2),
        "repeated calls took {elapsed:?} to resolve layout demand"
    );
    let other = demand(unrelated.raw());
    assert_eq!(reachable.len(), 1);
    assert_eq!(other.len(), 1);
    assert_ne!(reachable[0].layout_type_id, other[0].layout_type_id);
}
