// Pass 2 of Stage 02's additive side-table resolver: links type-alias and conformance targets, then resolves declaration headers, statements, locals, expressions, patterns, and call routes into `ResolvedSideTable` using per-body transient scopes.

use super::ResolveSink;
use super::declarations::item_source_id;
use super::symbols::{
    NS_CONFORMANCE, NS_DOMAIN, NS_FIELD, NS_MATHEMATICAL, NS_TYPE, NS_VALUE, QualifiedNameLookup,
    SideTableSymbolIndex, SideTableSymbolKind, contains_double_colon, hash_and_check_sep,
    names_file_alias, with_identifier_path_segments, with_prefix_and_str_path_segments,
    with_str_path_segments,
};
use language_core::build_operations::BuildOperation;
use source_text::{SourceId, SourceSpan};
use symbol_resolved_trees::side_table::{
    CallRoute, CallRouteKind, ResolveRefusal, ResolveRefusalKind, StaticDescriptor, SymbolId,
    TypeLookup,
};
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::{
    ExpressionHandle, ExpressionNode, MatchFieldAction, MatchPattern, StaticMachineArgument,
    TableCallExpression, TableDestructurePattern, TableStructLiteral,
};
use syntax_trees::item::{
    CapabilityContract, CapabilityContractKind, CapabilityMember, ConformanceMember, DataMember,
    Item, ItemHandle, Machine, MachineParameterContract, MathematicalDefinitionBody,
    MathematicalTypeHandle, MathematicalTypeNode, ProofFact, StateSignature, TypeParameterKind,
};
use syntax_trees::statement::{StatementHandle, StatementNode, TransitionGuardNode};
use syntax_trees::types::{FixedArrayLength, TypeReferenceHandle, TypeReferenceNode};

#[derive(Debug, Clone, Copy)]
enum DeferredItemKind {
    FreeMachine,
    AttachedMachine {
        member_name_id: u32,
    },
    NamedConformance {
        members_start: u32,
        members_len: u32,
        selected_start: u32,
        selected_len: u32,
    },
}

#[derive(Debug, Clone, Copy)]
struct DeferredEntry {
    item_handle: ItemHandle,
    symbol: SymbolId,
    kind: DeferredItemKind,
}

/// Retained deferred-body wake tables between initial Stage 02 resolution and
/// Product policy symbol pinning (`finish_deferred_stdlib_resolution`).
pub(super) struct DeferredBodyState {
    remaining_deferred: Vec<DeferredEntry>,
    conformance_member_pool: Box<[SymbolId]>,
    conformance_selected_pool: Box<[SymbolId]>,
    referenced_symbols: Box<[u64]>,
    referenced_member_names: Box<[u64]>,
}

impl DeferredBodyState {
    fn mark_symbol_with_overloads(&mut self, symbols: &SideTableSymbolIndex, symbol: SymbolId) {
        let raw = symbol.raw() as usize;
        if let Some(word) = self.referenced_symbols.get_mut(raw / 64) {
            let mask = 1u64 << (raw % 64);
            if *word & mask != 0 {
                return;
            }
            *word |= mask;
        } else {
            return;
        }
        symbols.for_each_overload_sibling(symbol, |sibling| {
            let sibling_raw = sibling.raw() as usize;
            if let Some(word) = self.referenced_symbols.get_mut(sibling_raw / 64) {
                *word |= 1u64 << (sibling_raw % 64);
            }
        });
    }

    #[inline]
    fn mark_member_name(&mut self, name_id: u32) {
        let idx = name_id as usize;
        if let Some(word) = self.referenced_member_names.get_mut(idx / 64) {
            *word |= 1u64 << (idx % 64);
        }
    }

    fn drain_sink_wakes(&mut self, sink: &mut ResolveSink<'_>, symbols: &SideTableSymbolIndex) {
        if let Some(wakes) = sink.deferred_wakes.as_mut() {
            for symbol in wakes.symbols.drain(..) {
                self.mark_symbol_with_overloads(symbols, symbol);
            }
            for name_id in wakes.member_names.drain(..) {
                self.mark_member_name(name_id);
            }
        }
    }

    fn wake_loop(
        &mut self,
        ast: &SyntaxTrees,
        sink: &mut ResolveSink<'_>,
        symbols: &mut SideTableSymbolIndex,
    ) {
        let mut woken: Vec<BodyTask> = Vec::new();
        let mut woken_selected: Vec<SymbolId> = Vec::new();
        while !self.remaining_deferred.is_empty() {
            self.drain_sink_wakes(sink, symbols);
            woken.clear();
            woken_selected.clear();
            let referenced_symbols = &self.referenced_symbols;
            let referenced_member_names = &self.referenced_member_names;
            let member_pool = &self.conformance_member_pool;
            let selected_pool = &self.conformance_selected_pool;
            let is_sym_live = |symbol: SymbolId| -> bool {
                let raw = symbol.raw() as usize;
                referenced_symbols
                    .get(raw / 64)
                    .is_some_and(|word| word & (1u64 << (raw % 64)) != 0)
            };
            self.remaining_deferred.retain(|entry| {
                let live = is_sym_live(entry.symbol)
                    || match entry.kind {
                        DeferredItemKind::FreeMachine => false,
                        DeferredItemKind::AttachedMachine { member_name_id } => {
                            let idx = member_name_id as usize;
                            referenced_member_names
                                .get(idx / 64)
                                .is_some_and(|word| word & (1u64 << (idx % 64)) != 0)
                        }
                        DeferredItemKind::NamedConformance {
                            members_start,
                            members_len,
                            ..
                        } => {
                            let start = members_start as usize;
                            let end = start + members_len as usize;
                            member_pool[start..end]
                                .iter()
                                .any(|&member| is_sym_live(member))
                        }
                    };
                if live {
                    let part = match entry.kind {
                        DeferredItemKind::FreeMachine
                        | DeferredItemKind::AttachedMachine { .. } => BodyPart::Whole,
                        DeferredItemKind::NamedConformance {
                            selected_start,
                            selected_len,
                            ..
                        } => {
                            let start = selected_start as usize;
                            let end = start + selected_len as usize;
                            woken_selected.extend_from_slice(&selected_pool[start..end]);
                            BodyPart::Members
                        }
                    };
                    let source = item_source_id(ast, ast.root_item(entry.item_handle));
                    woken.push((
                        entry.item_handle,
                        symbols.ensure_source_module(source),
                        part,
                    ));
                }
                !live
            });
            if woken.is_empty() {
                break;
            }
            for target in woken_selected.drain(..) {
                self.mark_symbol_with_overloads(symbols, target);
            }
            resolve_body_wave(ast, sink, symbols, &woken);
        }
    }

    fn push_deferred_nested_machines(
        ast: &SyntaxTrees,
        sink: &mut ResolveSink<'_>,
        referenced_symbols: &mut [u64],
        machine: &Machine,
    ) {
        for nested_handle in machine.nested_machines.handles() {
            if let Some(nested_symbol) = sink.item_symbol(nested_handle) {
                let raw = nested_symbol.raw() as usize;
                if let Some(word) = referenced_symbols.get_mut(raw / 64) {
                    let mask = 1u64 << (raw % 64);
                    if *word & mask == 0 {
                        *word |= mask;
                        sink.side_table.deferred_body_symbols.push(nested_symbol);
                    }
                }
            }
            if let Item::Machine(nested_machine) = ast.items.item(nested_handle) {
                Self::push_deferred_nested_machines(ast, sink, referenced_symbols, nested_machine);
            }
        }
    }

    fn finalize_deferred_symbols(&mut self, ast: &SyntaxTrees, sink: &mut ResolveSink<'_>) {
        if self.remaining_deferred.is_empty() {
            return;
        }
        // Remaining declarations have no reference bit. Reuse `referenced_symbols`
        // for duplicate suppression when appending to an existing program.
        for &existing in &sink.side_table.deferred_body_symbols {
            let raw = existing.raw() as usize;
            if let Some(word) = self.referenced_symbols.get_mut(raw / 64) {
                *word |= 1u64 << (raw % 64);
            }
        }
        for entry in self.remaining_deferred.drain(..) {
            let mut push_unique = |symbol: SymbolId| {
                let raw = symbol.raw() as usize;
                if let Some(word) = self.referenced_symbols.get_mut(raw / 64) {
                    let mask = 1u64 << (raw % 64);
                    if *word & mask == 0 {
                        *word |= mask;
                        sink.side_table.deferred_body_symbols.push(symbol);
                    }
                }
            };
            push_unique(entry.symbol);
            match entry.kind {
                DeferredItemKind::FreeMachine | DeferredItemKind::AttachedMachine { .. } => {
                    if let Item::Machine(machine) = ast.root_item(entry.item_handle) {
                        Self::push_deferred_nested_machines(
                            ast,
                            sink,
                            &mut self.referenced_symbols,
                            machine,
                        );
                    }
                }
                DeferredItemKind::NamedConformance {
                    members_start,
                    members_len,
                    ..
                } => {
                    let start = members_start as usize;
                    let end = start + members_len as usize;
                    for &member in &self.conformance_member_pool[start..end] {
                        push_unique(member);
                    }
                    if let Item::Conformance(conformance) = ast.root_item(entry.item_handle) {
                        for member in ast.items.conformance_members(conformance.members) {
                            match member {
                                ConformanceMember::Machine(machine)
                                | ConformanceMember::TraitDefault { machine, .. }
                                | ConformanceMember::Synthesized(machine) => {
                                    Self::push_deferred_nested_machines(
                                        ast,
                                        sink,
                                        &mut self.referenced_symbols,
                                        machine,
                                    );
                                }
                                ConformanceMember::Selection { .. } => {}
                            }
                        }
                    }
                }
            }
        }
    }

    pub(super) fn wake_and_finalize(
        &mut self,
        ast: &SyntaxTrees,
        sink: &mut ResolveSink<'_>,
        symbols: &mut SideTableSymbolIndex,
        pinned_symbols: &[SymbolId],
    ) {
        for &symbol in pinned_symbols {
            self.mark_symbol_with_overloads(symbols, symbol);
        }
        self.wake_loop(ast, sink, symbols);
        self.finalize_deferred_symbols(ast, sink);
    }
}

pub(crate) fn resolve_all_bodies(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    deferred_body_items: &[ItemHandle],
) {
    let _ = resolve_all_bodies_pausable(ast, sink, symbols, deferred_body_items, None, false);
}

#[derive(Clone, Copy)]
enum BodyPart {
    Whole,
    Header(usize),
    Members,
}

type BodyTask = (ItemHandle, SymbolId, BodyPart);
// Header lengths in root order, followed by the two contiguous symbol pools.
type HeaderResults = (Vec<(usize, u32, u32)>, Vec<SymbolId>, Vec<SymbolId>);

fn resolve_body_chunk(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    items: &[BodyTask],
    headers: &mut HeaderResults,
) {
    for &(item, scope, part) in items {
        if let Some(overlay) = &mut sink.parallel_overlay {
            overlay.begin_body();
        }
        symbols.begin_body_scope();
        match part {
            BodyPart::Whole => resolve_item_body(ast, sink, symbols, scope, item),
            BodyPart::Members => resolve_conformance_member_bodies(ast, sink, symbols, scope, item),
            BodyPart::Header(entry_index) => {
                let Item::Conformance(conformance) = ast.root_item(item) else {
                    unreachable!("only named conformances defer their members")
                };
                let (lengths, members, selected) = headers;
                let start = (members.len(), selected.len());
                resolve_conformance_header_only(
                    ast,
                    sink,
                    symbols,
                    scope,
                    item,
                    conformance,
                    members,
                    selected,
                );
                lengths.push((
                    entry_index,
                    (members.len() - start.0) as u32,
                    (selected.len() - start.1) as u32,
                ));
            }
        }
        symbols.reset_body_scope(&mut sink.pending_expressions);
    }
}

fn resolve_body_wave(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    items: &[BodyTask],
) -> HeaderResults {
    let mut results = HeaderResults::default();
    let workers = worker_budget::current_workers();
    if workers <= 1 || items.len() < 16 {
        resolve_body_chunk(ast, sink, symbols, items, &mut results);
        return results;
    }
    // Indexed collection preserves root order for diagnostics and transient IDs.
    // Keep prior waves' builtin IDs out of each worker clone.
    let mut merged_builtins = symbols.take_transient_builtin_types();
    let shared = symbols.share_body_declarations();
    let transient_base = symbols.next_transient_symbol_index();
    let track_wakes = sink.deferred_wakes.is_some();
    let chunk_count = workers.saturating_mul(4).min(items.len());
    let chunk_size = items.len().div_ceil(chunk_count);
    let dense_index = sink.dense_index;
    let base_side_table: &symbol_resolved_trees::side_table::ResolvedSideTable = &*sink.side_table;
    let base_symbols: &SideTableSymbolIndex = &*symbols;

    use worker_budget::prelude::*;
    let chunk_results: Vec<_> = items
        .par_chunks(chunk_size)
        .map(|chunk_items| {
            let mut local_symbols = base_symbols.clone();
            local_symbols.set_transient_symbol_index(transient_base);
            let mut local_side_table = base_side_table.fork_for_body_chunk();
            let mut local_sink = ResolveSink {
                dense_index,
                side_table: &mut local_side_table,
                member_types: None,
                deferred_wakes: track_wakes.then(super::DeferredWakeTracker::default),
                parallel_overlay: Some(super::BodyLocalScope::new(base_side_table)),
                pending_expressions: Vec::new(),
                recursion_depth: 0,
                current_item: None,
            };
            let mut headers = HeaderResults::default();
            resolve_body_chunk(
                ast,
                &mut local_sink,
                &mut local_symbols,
                chunk_items,
                &mut headers,
            );
            let wakes = local_sink.deferred_wakes.take().map(|mut wakes| {
                wakes.compact(base_symbols.declaration_count());
                wakes
            });
            let writes = local_sink
                .parallel_overlay
                .take()
                .expect("parallel chunk holds body overlay");
            let writes = (
                writes.expr_writes,
                writes.type_writes,
                writes.local_writes,
                writes.item_writes,
            );
            drop(local_sink);
            let emitted = local_symbols
                .next_transient_symbol_index()
                .saturating_sub(transient_base);
            let builtins = local_symbols.take_transient_builtin_types();
            (local_side_table, writes, emitted, builtins, wakes, headers)
        })
        .collect();

    let mut transient_delta = 0usize;
    for (
        chunk_table,
        (expr_writes, type_writes, local_writes, item_writes),
        emitted,
        builtins,
        wakes,
        headers,
    ) in chunk_results
    {
        sink.side_table.merge_body_chunk(
            chunk_table,
            0,
            symbol_resolved_trees::side_table::BodyChunkWrites {
                expr_writes: &expr_writes,
                type_writes: &type_writes,
                local_writes: &local_writes,
                item_writes: &item_writes,
            },
            transient_base,
            transient_delta,
        );
        if let Some(wakes) = wakes {
            sink.deferred_wakes
                .as_mut()
                .expect("wave tracks wakes")
                .merge(wakes);
        }
        results.0.extend(headers.0);
        results.1.extend(headers.1);
        results.2.extend(headers.2);
        for builtin in builtins {
            let slot = builtin.zero_based_index();
            let remapped = if slot >= transient_base {
                SymbolId::from_zero_based(slot + transient_delta)
            } else {
                builtin
            };
            merged_builtins.push(remapped);
        }
        transient_delta += emitted;
    }
    symbols.adopt_parallel_body_transients(transient_base + transient_delta, merged_builtins);
    if shared {
        symbols.restore_body_declarations();
    }
    results
}

pub(super) fn resolve_all_bodies_pausable(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    deferred_body_items: &[ItemHandle],
    deferred_stdlib_sources: Option<&[bool]>,
    pause_before_finalize: bool,
) -> Option<DeferredBodyState> {
    let has_deferred_stdlib =
        deferred_stdlib_sources.is_some_and(|sources| sources.iter().any(|&eligible| eligible));
    let track_wakes = !deferred_body_items.is_empty() || has_deferred_stdlib;
    if track_wakes {
        sink.deferred_wakes = Some(super::DeferredWakeTracker::default());
    }

    // First link type aliases to their nominal target symbols and conformances to their
    // trait symbols so `Alias::Variant` and inherited trait default methods (`Chosen::floor`)
    // resolve cleanly during body traversal.
    let root_items = ast.root_item_handles();
    for &item_handle in root_items {
        match ast.root_item(item_handle) {
            Item::TypeAlias(alias) => {
                if let Some(alias_symbol) = sink.item_symbol(item_handle) {
                    let source_id = alias.name.source_span().source_id;
                    let expansion = if alias.authored_expansion.is_valid() {
                        alias.authored_expansion
                    } else {
                        alias.expansion
                    };
                    if let Some(target_symbol) = resolve_type_reference(
                        ast,
                        sink,
                        symbols,
                        alias_symbol,
                        source_id,
                        expansion,
                    ) && let Some(record) = symbols.record_mut(alias_symbol)
                    {
                        record.set_alias_target_symbol(Some(target_symbol));
                    }
                    if alias.expansion.is_valid() && alias.expansion != expansion {
                        resolve_type_reference(
                            ast,
                            sink,
                            symbols,
                            alias_symbol,
                            source_id,
                            alias.expansion,
                        );
                    }
                }
            }
            Item::Trait(trait_def) => {
                if let Some(trait_symbol) = sink.item_symbol(item_handle) {
                    let source_id = trait_def.name.source_span().source_id;
                    if let Some(refines) = trait_def.refines
                        && let Some(target_symbol) = resolve_type_reference(
                            ast,
                            sink,
                            symbols,
                            trait_symbol,
                            source_id,
                            refines,
                        )
                    {
                        if let Some(record) = symbols.record_mut(trait_symbol) {
                            record.set_alias_target_symbol(Some(target_symbol));
                        }
                        symbols.record_trait_parent(trait_symbol, target_symbol);
                    }
                    for &parent_type in ast
                        .type_references
                        .type_reference_handles(trait_def.parents)
                    {
                        if let Some(parent_symbol) = resolve_type_reference(
                            ast,
                            sink,
                            symbols,
                            trait_symbol,
                            source_id,
                            parent_type,
                        ) {
                            symbols.record_trait_parent(trait_symbol, parent_symbol);
                        }
                    }
                }
            }
            Item::Conformance(conformance) => {
                if let Some(conf_symbol) = sink.item_symbol(item_handle) {
                    let source_id = conformance.trait_name.source_span().source_id;
                    let trait_text = conformance.trait_name.as_str(ast);
                    if !trait_text.is_empty()
                        && let QualifiedNameLookup::Resolved { symbol, .. } = symbols
                            .resolve_path_str(
                                sink.read_side_table(),
                                conf_symbol,
                                source_id,
                                trait_text,
                                NS_TYPE | NS_CONFORMANCE,
                            )
                        && let Some(record) = symbols.record_mut(conf_symbol)
                    {
                        record.set_alias_target_symbol(Some(symbol));
                        // Keep the declared implementation even if no caller instantiates it.
                        if conformance.alias.is_some()
                            && !sink.side_table.bind_static_descriptor(
                                conformance.trait_name.source_span(),
                                StaticDescriptor::Conformance {
                                    symbol: conf_symbol,
                                    implemented_trait: Some(symbol),
                                },
                            )
                        {
                            SideTableSymbolIndex::record_refusal(
                                sink.side_table,
                                ResolveRefusalKind::InvalidHandle,
                                conformance.trait_name.source_span(),
                                Some(conf_symbol),
                                None,
                            );
                        }
                        sink.side_table
                            .conformance_traits
                            .push((conf_symbol, symbol));
                    }
                }
            }
            Item::Capability(_)
            | Item::Const(_)
            | Item::Data(_)
            | Item::Domain(_)
            | Item::Machine(_)
            | Item::Measure(_)
            | Item::Package(_)
            | Item::Use(_) => {}
        }
    }

    let mut deferred_test_bits = Vec::new();
    if !deferred_body_items.is_empty() {
        deferred_test_bits.resize(
            sink.dense_index.table_counts().item_count.div_ceil(64),
            0u64,
        );
        for &handle in deferred_body_items {
            let Some(slot) = sink.dense_index.item_index(handle) else {
                SideTableSymbolIndex::record_refusal(
                    sink.side_table,
                    ResolveRefusalKind::InvalidHandle,
                    SourceSpan::default(),
                    None,
                    None,
                );
                return None;
            };
            deferred_test_bits[slot / 64] |= 1u64 << (slot % 64);
        }
    }

    let mut intrinsic_bits = Vec::new();
    if has_deferred_stdlib {
        intrinsic_bits.resize((symbols.declaration_count() + 1).div_ceil(64), 0u64);
        for &(symbol, _) in &sink.side_table.intrinsics {
            let raw = symbol.raw() as usize;
            if let Some(word) = intrinsic_bits.get_mut(raw / 64) {
                *word |= 1u64 << (raw % 64);
            }
        }
        for &(_, symbol) in &sink.side_table.natural_order_lemmas {
            let raw = symbol.raw() as usize;
            if let Some(word) = intrinsic_bits.get_mut(raw / 64) {
                *word |= 1u64 << (raw % 64);
            }
        }
    }
    let is_pinned_intrinsic = |symbol: SymbolId| -> bool {
        let raw = symbol.raw() as usize;
        intrinsic_bits
            .get(raw / 64)
            .is_some_and(|word| word & (1u64 << (raw % 64)) != 0)
    };

    let mut remaining_deferred: Vec<DeferredEntry> = Vec::with_capacity(deferred_body_items.len());
    let mut active_items = Vec::with_capacity(root_items.len());
    for &item_handle in root_items {
        if !deferred_test_bits.is_empty()
            && let Some(slot) = sink.dense_index.item_index(item_handle)
            && deferred_test_bits[slot / 64] & (1u64 << (slot % 64)) != 0
            && let Some(symbol) = sink.item_symbol(item_handle)
        {
            remaining_deferred.push(DeferredEntry {
                item_handle,
                symbol,
                kind: DeferredItemKind::FreeMachine,
            });
            continue;
        }
        if let Some(stdlib_sources) = deferred_stdlib_sources
            && let Some(symbol) = sink.item_symbol(item_handle)
        {
            match ast.root_item(item_handle) {
                Item::Machine(machine) => {
                    let source_id = machine.name.source_span().source_id;
                    if stdlib_sources.get(source_id.0).copied().unwrap_or(false)
                        && !machine.bodyless
                        && !machine.boundary
                        && machine.spelling.is_none()
                        && !is_pinned_intrinsic(symbol)
                    {
                        let kind = if machine.attached_data.is_some() {
                            let member_name_id = symbols.intern_identifier(ast, &machine.name);
                            DeferredItemKind::AttachedMachine { member_name_id }
                        } else {
                            DeferredItemKind::FreeMachine
                        };
                        remaining_deferred.push(DeferredEntry {
                            item_handle,
                            symbol,
                            kind,
                        });
                        continue;
                    }
                }
                Item::Conformance(conformance) => {
                    let source_id = conformance.trait_name.source_span().source_id;
                    if conformance.alias.is_some()
                        && stdlib_sources.get(source_id.0).copied().unwrap_or(false)
                    {
                        let module_scope = symbols.ensure_source_module(source_id);
                        // Keep headers interleaved with active bodies for diagnostic order.
                        active_items.push((
                            item_handle,
                            module_scope,
                            BodyPart::Header(remaining_deferred.len()),
                        ));
                        remaining_deferred.push(DeferredEntry {
                            item_handle,
                            symbol,
                            kind: DeferredItemKind::NamedConformance {
                                members_start: 0,
                                members_len: 0,
                                selected_start: 0,
                                selected_len: 0,
                            },
                        });
                        continue;
                    }
                }
                Item::Capability(_)
                | Item::Const(_)
                | Item::Data(_)
                | Item::Domain(_)
                | Item::Measure(_)
                | Item::Package(_)
                | Item::Trait(_)
                | Item::TypeAlias(_)
                | Item::Use(_) => {}
            }
        }
        let source_id = item_source_id(ast, ast.root_item(item_handle));
        let module_scope = symbols.ensure_source_module(source_id);
        active_items.push((item_handle, module_scope, BodyPart::Whole));
    }
    let (lengths, conformance_member_pool, conformance_selected_pool) =
        resolve_body_wave(ast, sink, symbols, &active_items);
    let (mut members_start, mut selected_start) = (0, 0);
    for (entry_index, members_len, selected_len) in lengths {
        remaining_deferred[entry_index].kind = DeferredItemKind::NamedConformance {
            members_start,
            members_len,
            selected_start,
            selected_len,
        };
        members_start += members_len;
        selected_start += selected_len;
    }

    // Resolve mathematical definitions BEFORE the wake loop so stdlib machines
    // referenced inside mathematical definitions wake transitively.
    for &math_handle in ast.root_mathematical_definition_handles() {
        let definition = ast.root_mathematical_definition(math_handle);
        let source_id = definition.name.source_span().source_id;
        let module_scope = symbols.ensure_source_module(source_id);
        let name_id = symbols.intern_identifier(ast, &definition.name);
        let definition_symbol =
            symbols.find_direct_child_in_namespace(module_scope, name_id, NS_MATHEMATICAL);
        if let Some(symbol) = definition_symbol {
            sink.side_table
                .mathematical_definitions
                .push((symbol, math_handle));
        }
        let scope = definition_symbol.unwrap_or(module_scope);

        symbols.begin_body_scope();
        resolve_type_parameter_types(
            ast,
            sink,
            symbols,
            scope,
            source_id,
            definition.type_parameters,
        );
        for &param_handle in ast.items.mathematical_parameters(definition.parameters) {
            let parameter = ast.items.mathematical_parameter(param_handle);
            resolve_mathematical_type(ast, sink, symbols, scope, source_id, parameter.ty);
            let parameter_name = symbols.intern_identifier(ast, &parameter.name);
            let symbol = symbols.insert_symbol(
                SideTableSymbolKind::GenericConstParam,
                Some(scope),
                parameter_name,
                source_id,
                false,
                None,
            );
            sink.side_table
                .bind_parameter_symbol(parameter.name.source_span(), symbol);
        }
        resolve_mathematical_type(ast, sink, symbols, scope, source_id, definition.result);
        match definition.body {
            MathematicalDefinitionBody::Definition(expr) => {
                resolve_expression(ast, sink, symbols, scope, source_id, expr, false);
            }
            MathematicalDefinitionBody::DependentArrow { binders, body } => {
                let arrow_scope = symbols.insert_symbol(
                    SideTableSymbolKind::BlockScope,
                    Some(scope),
                    0,
                    source_id,
                    false,
                    None,
                );
                for &binder_handle in ast.items.mathematical_parameters(binders) {
                    let binder = ast.items.mathematical_parameter(binder_handle);
                    resolve_mathematical_type(
                        ast,
                        sink,
                        symbols,
                        arrow_scope,
                        source_id,
                        binder.ty,
                    );
                    let binder_name = symbols.intern_identifier(ast, &binder.name);
                    let symbol = symbols.insert_symbol(
                        SideTableSymbolKind::Parameter,
                        Some(arrow_scope),
                        binder_name,
                        source_id,
                        false,
                        None,
                    );
                    sink.side_table
                        .bind_parameter_symbol(binder.name.source_span(), symbol);
                }
                resolve_expression(ast, sink, symbols, arrow_scope, source_id, body, false);
            }
            MathematicalDefinitionBody::Assumption => {}
        }
        symbols.reset_body_scope(&mut sink.pending_expressions);
    }

    if remaining_deferred.is_empty() {
        sink.deferred_wakes = None;
        return None;
    }

    let mut state = DeferredBodyState {
        remaining_deferred,
        conformance_member_pool: conformance_member_pool.into_boxed_slice(),
        conformance_selected_pool: conformance_selected_pool.into_boxed_slice(),
        referenced_symbols: vec![0u64; (symbols.declaration_count() + 1).div_ceil(64)]
            .into_boxed_slice(),
        referenced_member_names: vec![0u64; (symbols.names.len() + 1).div_ceil(64)]
            .into_boxed_slice(),
    };
    for &(_, relation) in &sink.side_table.quotient_relations {
        state.mark_symbol_with_overloads(symbols, relation);
    }
    state.wake_loop(ast, sink, symbols);
    if pause_before_finalize && !state.remaining_deferred.is_empty() {
        sink.deferred_wakes = None;
        return Some(state);
    }
    state.finalize_deferred_symbols(ast, sink);
    sink.deferred_wakes = None;
    None
}

#[allow(clippy::too_many_arguments)]
fn resolve_conformance_header_only(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    parent_scope: SymbolId,
    item_handle: ItemHandle,
    conformance: &syntax_trees::item::ConformanceItem,
    member_symbols: &mut Vec<SymbolId>,
    selected_targets: &mut Vec<SymbolId>,
) {
    let previous_item = sink.current_item;
    sink.current_item = Some(item_handle);
    let item_scope = sink.item_symbol(item_handle).unwrap_or(parent_scope);
    let source_id = conformance.trait_name.source_span().source_id;
    resolve_type_parameter_types(
        ast,
        sink,
        symbols,
        item_scope,
        source_id,
        conformance.type_parameters,
    );
    let trait_text = conformance.trait_name.as_str(ast);
    if !trait_text.is_empty()
        && matches!(
            symbols.resolve_path_str(
                sink.read_side_table(),
                item_scope,
                source_id,
                trait_text,
                NS_TYPE | NS_CONFORMANCE,
            ),
            QualifiedNameLookup::NotFound | QualifiedNameLookup::UnknownMember { .. }
        )
    {
        sink.side_table.record_refusal(ResolveRefusal {
            kind: ResolveRefusalKind::UndeclaredType,
            span: conformance.trait_name.source_span(),
            existing_symbol: None,
            related_symbol: None,
            type_lookup: Some(TypeLookup::ConformanceTrait(item_handle)),
        });
    }
    for &arg in ast
        .type_references
        .type_reference_handles(conformance.trait_arguments)
    {
        resolve_generic_argument_type_reference(ast, sink, symbols, item_scope, source_id, arg);
    }

    for (ordinal, member) in ast
        .items
        .conformance_members(conformance.members)
        .iter()
        .enumerate()
    {
        match member {
            ConformanceMember::Machine(machine)
            | ConformanceMember::TraitDefault { machine, .. }
            | ConformanceMember::Synthesized(machine) => {
                if let Some(member_symbol) = sink
                    .read_side_table()
                    .conformance_member_symbol(item_scope.raw(), ordinal)
                {
                    member_symbols.push(member_symbol);
                } else {
                    let name_id = symbols.intern_identifier(ast, &machine.name);
                    if let Some(member_symbol) = symbols.find_direct_child_by_name_and_kind(
                        item_scope,
                        name_id,
                        SideTableSymbolKind::Machine,
                    ) {
                        member_symbols.push(member_symbol);
                    }
                }
            }
            ConformanceMember::Selection {
                declaring_trait,
                requirement,
                target,
            } => {
                let target_path = ast.items.identifier_path_members(*target);
                let parent = symbols
                    .record(item_scope)
                    .and_then(|record| record.parent())
                    .unwrap_or(item_scope);
                let declared = symbols.resolve_path_str(
                    sink.read_side_table(),
                    parent,
                    source_id,
                    declaring_trait.as_str(ast),
                    NS_TYPE,
                );
                let selected = with_identifier_path_segments(ast, target_path, |segments| {
                    symbols.resolve_qualified_path(
                        sink.read_side_table(),
                        parent,
                        source_id,
                        segments,
                        NS_VALUE,
                    )
                });
                if let QualifiedNameLookup::Resolved { symbol: owner, .. } = declared
                    && sink.read_side_table().conformance_trait(item_scope) == Some(owner)
                    && let QualifiedNameLookup::Resolved { symbol, .. } = selected
                    && symbols
                        .record(symbol)
                        .is_some_and(|record| record.kind == SideTableSymbolKind::Machine)
                    && let Some(member) = sink
                        .read_side_table()
                        .conformance_member_symbol(item_scope.raw(), ordinal)
                {
                    sink.side_table.selected_machines.push((member, symbol));
                    selected_targets.push(symbol);
                } else {
                    sink.side_table.record_refusal(ResolveRefusal {
                        kind: ResolveRefusalKind::UndeclaredIdentifier,
                        span: requirement.source_span(),
                        existing_symbol: None,
                        related_symbol: Some(item_scope),
                        type_lookup: Some(TypeLookup::ConformanceSelection {
                            conformance: item_handle,
                            ordinal: ordinal as u32,
                        }),
                    });
                }
            }
        }
    }
    sink.current_item = previous_item;
}

fn resolve_conformance_member_bodies(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    parent_scope: SymbolId,
    item_handle: ItemHandle,
) {
    let Item::Conformance(conformance) = ast.root_item(item_handle) else {
        return;
    };
    let previous_item = sink.current_item;
    sink.current_item = Some(item_handle);
    let item_scope = sink.item_symbol(item_handle).unwrap_or(parent_scope);
    for (ordinal, member) in ast
        .items
        .conformance_members(conformance.members)
        .iter()
        .enumerate()
    {
        match member {
            ConformanceMember::Machine(machine)
            | ConformanceMember::TraitDefault { machine, .. }
            | ConformanceMember::Synthesized(machine) => {
                let name_id = symbols.intern_identifier(ast, &machine.name);
                let member_scope = symbols
                    .find_direct_child_by_name_and_kind(
                        item_scope,
                        name_id,
                        SideTableSymbolKind::Machine,
                    )
                    .unwrap_or(item_scope);
                resolve_machine_body_with_conformance(
                    ast,
                    sink,
                    symbols,
                    member_scope,
                    machine,
                    conformance
                        .is_public
                        .then_some((item_handle, ordinal as u32)),
                );
            }
            ConformanceMember::Selection { .. } => {}
        }
    }
    sink.current_item = previous_item;
}

pub(super) fn resolve_item_body(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    parent_scope: SymbolId,
    item_handle: ItemHandle,
) {
    let previous_item = sink.current_item;
    sink.current_item = Some(item_handle);
    resolve_item_body_inner(ast, sink, symbols, parent_scope, item_handle);
    sink.current_item = previous_item;
}

fn resolve_item_body_inner(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    parent_scope: SymbolId,
    item_handle: ItemHandle,
) {
    let item_scope = sink.item_symbol(item_handle).unwrap_or(parent_scope);
    match ast.root_item(item_handle) {
        Item::Machine(machine) => {
            resolve_machine_body(ast, sink, symbols, item_scope, machine);
        }
        Item::Data(data) => {
            let source_id = data.name.source_span().source_id;
            if let Some(policy) = data.access_policy.as_deref() {
                if policy.application.is_none() {
                    resolve_static_machine_argument(
                        ast,
                        sink,
                        symbols,
                        item_scope,
                        source_id,
                        policy,
                        NS_CONFORMANCE,
                    );
                }
                if let Some(application) = policy.application.as_ref() {
                    for argument in application.arguments.iter() {
                        if argument.type_reference.is_valid()
                            && let TypeReferenceNode::ConstExpression(expression) =
                                ast.type_references.type_reference(argument.type_reference)
                        {
                            resolve_expression(
                                ast,
                                sink,
                                symbols,
                                item_scope,
                                source_id,
                                *expression,
                                false,
                            );
                        }
                    }
                }
            }
            resolve_type_parameter_types(
                ast,
                sink,
                symbols,
                item_scope,
                source_id,
                data.type_parameters,
            );
            if let Some(generic_instance) = data.generic_instance {
                resolve_type_reference(ast, sink, symbols, item_scope, source_id, generic_instance);
            }
            if let Some(quotient) = &data.quotient {
                resolve_type_reference(ast, sink, symbols, item_scope, source_id, quotient.carrier);
                for &arg in ast
                    .type_references
                    .type_reference_handles(quotient.relation_arguments)
                {
                    resolve_generic_argument_type_reference(
                        ast, sink, symbols, item_scope, source_id, arg,
                    );
                }
                if let Some(carrier) = sink.type_symbol(quotient.carrier) {
                    sink.side_table
                        .quotient_carriers
                        .push((item_scope, carrier));
                }
                let mut resolve_relation = |path| {
                    let identifiers = ast.items.identifier_path_members(path);
                    with_identifier_path_segments(ast, identifiers, |segments| {
                        match symbols.resolve_qualified_path(
                            sink.read_side_table(),
                            item_scope,
                            source_id,
                            segments,
                            NS_VALUE | NS_MATHEMATICAL,
                        ) {
                            QualifiedNameLookup::Resolved { symbol, .. } => Some(symbol),
                            QualifiedNameLookup::NotFound
                            | QualifiedNameLookup::UnknownMember { .. } => None,
                        }
                    })
                };
                let relation = resolve_relation(quotient.relation);
                let selected_relation = quotient
                    .equivalence
                    .as_ref()
                    .and_then(|selection| resolve_relation(selection.relation));
                if let Some(symbol) = relation {
                    sink.side_table
                        .quotient_relations
                        .push((item_scope, symbol));
                }
                if let Some(selection) = &quotient.equivalence
                    && relation.is_some()
                    && selected_relation == relation
                    && let QualifiedNameLookup::Resolved {
                        symbol: selected_trait,
                        ..
                    } = symbols.resolve_path_str(
                        sink.read_side_table(),
                        item_scope,
                        source_id,
                        selection.trait_name.as_str(ast),
                        NS_TYPE,
                    )
                    && let QualifiedNameLookup::Resolved {
                        symbol: conformance,
                        ..
                    } = symbols.resolve_path_str(
                        sink.read_side_table(),
                        item_scope,
                        source_id,
                        selection.conformance_name.as_str(ast),
                        NS_CONFORMANCE,
                    )
                    && sink.read_side_table().conformance_trait(conformance) == Some(selected_trait)
                {
                    sink.side_table
                        .quotient_equivalences
                        .push((item_scope, conformance));
                }
                if let Some(equivalence) = &quotient.equivalence {
                    for &arg in ast
                        .type_references
                        .type_reference_handles(equivalence.relation_arguments)
                    {
                        resolve_generic_argument_type_reference(
                            ast, sink, symbols, item_scope, source_id, arg,
                        );
                    }
                    for &arg in ast
                        .type_references
                        .type_reference_handles(equivalence.trait_arguments)
                    {
                        resolve_generic_argument_type_reference(
                            ast, sink, symbols, item_scope, source_id, arg,
                        );
                    }
                    for &arg in ast
                        .type_references
                        .type_reference_handles(equivalence.conformance_arguments)
                    {
                        resolve_generic_argument_type_reference(
                            ast, sink, symbols, item_scope, source_id, arg,
                        );
                    }
                }
            }
            let mut field_names = std::mem::take(&mut symbols.pending_fields);
            let data_field_scope = symbols.insert_symbol(
                SideTableSymbolKind::BlockScope,
                Some(item_scope),
                0,
                source_id,
                false,
                None,
            );
            for member in ast.items.data_members(data.members) {
                match member {
                    DataMember::Field(field) => {
                        let field_name_id = symbols.intern_identifier(ast, &field.name);
                        field_names.push(field_name_id);
                        if field.type_reference.is_valid() {
                            resolve_type_reference(
                                ast,
                                sink,
                                symbols,
                                data_field_scope,
                                source_id,
                                field.type_reference,
                            );
                        }
                        if let Some(math_ty) = field.mathematical_type {
                            resolve_mathematical_type(
                                ast,
                                sink,
                                symbols,
                                data_field_scope,
                                source_id,
                                math_ty,
                            );
                        }
                        symbols.insert_symbol(
                            SideTableSymbolKind::GenericConstParam,
                            Some(data_field_scope),
                            field_name_id,
                            source_id,
                            false,
                            None,
                        );
                    }
                    DataMember::Variant(variant) => {
                        let variant_fact_scope = symbols.insert_symbol(
                            SideTableSymbolKind::BlockScope,
                            Some(item_scope),
                            0,
                            source_id,
                            false,
                            None,
                        );
                        let self_name = symbols.self_name_id();
                        symbols.insert_symbol(
                            SideTableSymbolKind::Parameter,
                            Some(variant_fact_scope),
                            self_name,
                            source_id,
                            false,
                            None,
                        );
                        for payload_field in ast.items.data_payload_fields(variant.payload) {
                            let field_name = symbols.intern_identifier(ast, &payload_field.name);
                            symbols.insert_symbol(
                                SideTableSymbolKind::Parameter,
                                Some(variant_fact_scope),
                                field_name,
                                source_id,
                                false,
                                None,
                            );
                            if payload_field.type_reference.is_valid() {
                                resolve_type_reference(
                                    ast,
                                    sink,
                                    symbols,
                                    variant_fact_scope,
                                    source_id,
                                    payload_field.type_reference,
                                );
                            }
                        }
                        resolve_proof_facts(
                            ast,
                            sink,
                            symbols,
                            variant_fact_scope,
                            source_id,
                            variant.requires_facts,
                        );
                    }
                    DataMember::Retired(_) => {}
                }
            }
            let fact_scope = symbols.insert_symbol(
                SideTableSymbolKind::BlockScope,
                Some(item_scope),
                0,
                source_id,
                false,
                None,
            );
            let self_name = symbols.self_name_id();
            symbols.insert_symbol(
                SideTableSymbolKind::Parameter,
                Some(fact_scope),
                self_name,
                source_id,
                false,
                None,
            );
            for field_name in field_names.drain(..) {
                symbols.insert_symbol(
                    SideTableSymbolKind::Parameter,
                    Some(fact_scope),
                    field_name,
                    source_id,
                    false,
                    None,
                );
            }
            symbols.pending_fields = field_names;
            resolve_proof_facts(
                ast,
                sink,
                symbols,
                fact_scope,
                source_id,
                data.requires_facts,
            );
        }
        Item::Trait(trait_def) => {
            let source_id = trait_def.name.source_span().source_id;
            resolve_type_parameter_types(
                ast,
                sink,
                symbols,
                item_scope,
                source_id,
                trait_def.type_parameters,
            );
            if trait_def.name.as_str(ast) == "Calling"
                && let Some(calling) = sink.item_symbol(item_handle)
            {
                let contract = (|| {
                    let [parameter] = ast.items.type_parameters(trait_def.type_parameters) else {
                        return None;
                    };
                    let TypeParameterKind::Const { type_reference } = parameter.kind else {
                        return None;
                    };
                    if !type_reference.is_valid() {
                        return None;
                    }
                    let policy = sink.type_symbol(type_reference)?;
                    let declaration = symbols.record(policy)?;
                    let Item::Trait(definition) = ast.root_item(symbols.item_handle(policy)?)
                    else {
                        return None;
                    };
                    (declaration.source_id() == source_id
                        && definition.name.as_str(ast) == "CallingPolicy")
                        .then_some(policy)
                })();
                sink.side_table.calling_contracts.push((calling, contract));
            }
            if let Some(refines) = trait_def.refines {
                resolve_type_reference(ast, sink, symbols, item_scope, source_id, refines);
            }
            for clause in &trait_def.refinement_clauses {
                // A refinement can add predicates without repeating the
                // inherited signature. Only the named requirement supplies
                // the missing parameter names, scoped to this one clause.
                let mut scope = item_scope;
                if clause.signature.parameters.is_empty()
                    && let Some(required) = clause.requirement.as_ref()
                    && let Some(parent) = trait_def
                        .refines
                        .and_then(|reference| sink.type_symbol(reference))
                    && let Some(Item::Trait(base)) = sink
                        .read_side_table()
                        .unique_item_for_symbol(ast, parent)
                        .map(|handle| ast.root_item(handle))
                {
                    let mut declarations = ast
                        .items
                        .state_signatures(base.machines)
                        .iter()
                        .map(|&handle| ast.items.state_signature(handle))
                        .filter(|signature| signature.name.as_str(ast) == required.as_str(ast));
                    if let (Some(signature), None) = (declarations.next(), declarations.next()) {
                        scope = symbols.insert_symbol(
                            SideTableSymbolKind::BlockScope,
                            Some(item_scope),
                            0,
                            source_id,
                            false,
                            None,
                        );
                        for &handle in ast.items.state_parameters(signature.parameters) {
                            let name = symbols
                                .intern_identifier(ast, &ast.items.state_parameter(handle).name);
                            symbols.insert_symbol(
                                SideTableSymbolKind::Parameter,
                                Some(scope),
                                name,
                                source_id,
                                false,
                                None,
                            );
                        }
                    }
                }
                resolve_state_signature(ast, sink, symbols, scope, source_id, &clause.signature);
            }
            for &parent_type in ast
                .type_references
                .type_reference_handles(trait_def.parents)
            {
                resolve_type_reference(ast, sink, symbols, item_scope, source_id, parent_type);
            }
            for &sig_handle in ast.items.state_signatures(trait_def.machines) {
                let signature = ast.items.state_signature(sig_handle);
                resolve_state_signature(ast, sink, symbols, item_scope, source_id, signature);
            }
            let mut field_names = std::mem::take(&mut symbols.pending_fields);
            for field in ast.items.trait_fields(trait_def.fields) {
                field_names.push(symbols.intern_identifier(ast, &field.name));
                if field.type_reference.is_valid() {
                    resolve_type_reference(
                        ast,
                        sink,
                        symbols,
                        item_scope,
                        source_id,
                        field.type_reference,
                    );
                }
                if let Some(math_ty) = field.mathematical_type {
                    resolve_mathematical_type(ast, sink, symbols, item_scope, source_id, math_ty);
                }
            }
            let fact_scope = symbols.insert_symbol(
                SideTableSymbolKind::BlockScope,
                Some(item_scope),
                0,
                source_id,
                false,
                None,
            );
            let self_name = symbols.self_name_id();
            symbols.insert_symbol(
                SideTableSymbolKind::Parameter,
                Some(fact_scope),
                self_name,
                source_id,
                false,
                None,
            );
            for field_name in field_names.drain(..) {
                symbols.insert_symbol(
                    SideTableSymbolKind::Parameter,
                    Some(fact_scope),
                    field_name,
                    source_id,
                    false,
                    None,
                );
            }
            symbols.pending_fields = field_names;
            resolve_proof_facts(
                ast,
                sink,
                symbols,
                fact_scope,
                source_id,
                trait_def.requires_facts,
            );
        }
        Item::TypeAlias(alias) => {
            let source_id = alias.name.source_span().source_id;
            resolve_type_parameter_types(
                ast,
                sink,
                symbols,
                item_scope,
                source_id,
                alias.type_parameters,
            );
        }
        Item::Const(constant) => {
            let source_id = constant.name.source_span().source_id;
            if constant.type_reference.is_valid() {
                resolve_type_reference(
                    ast,
                    sink,
                    symbols,
                    parent_scope,
                    source_id,
                    constant.type_reference,
                );
            }
            let initializer = constant.value();
            if initializer.is_valid() {
                resolve_expression(
                    ast,
                    sink,
                    symbols,
                    parent_scope,
                    source_id,
                    initializer,
                    false,
                );
            }
        }
        Item::Domain(domain) => {
            let source_id = domain.name.source_span().source_id;
            resolve_type_parameter_types(
                ast,
                sink,
                symbols,
                item_scope,
                source_id,
                domain.type_parameters,
            );
            if domain.target_type.is_valid() {
                let carrier = resolve_domain_carrier(ast, sink, symbols, item_scope, domain);
                if let (Some(owner), Some(member)) = (carrier, domain.qualified_member.as_deref())
                    && let Some(name) = symbols.names.lookup(member.as_str(ast))
                    && let Some(existing) = symbols.find_direct_child_by_name_and_kind(
                        owner,
                        name,
                        SideTableSymbolKind::Variant,
                    )
                {
                    SideTableSymbolIndex::record_refusal(
                        sink.side_table,
                        ResolveRefusalKind::DuplicateMember,
                        member.source_span(),
                        Some(existing),
                        Some(owner),
                    );
                }
            }
            if let Some(policy) = domain.access_policy.as_deref()
                && policy.application.is_none()
            {
                resolve_static_machine_argument(
                    ast,
                    sink,
                    symbols,
                    item_scope,
                    source_id,
                    policy,
                    NS_CONFORMANCE,
                );
            }
            if let Some(application) = domain
                .access_policy
                .as_deref()
                .and_then(|policy| policy.application.as_ref())
            {
                for argument in application.arguments.iter() {
                    if argument.type_reference.is_valid()
                        && let TypeReferenceNode::ConstExpression(expression) =
                            ast.type_references.type_reference(argument.type_reference)
                    {
                        resolve_expression(
                            ast,
                            sink,
                            symbols,
                            item_scope,
                            source_id,
                            *expression,
                            false,
                        );
                    }
                }
            }
            for &arg in ast
                .type_references
                .type_reference_handles(domain.index_arguments)
            {
                resolve_type_reference(ast, sink, symbols, item_scope, source_id, arg);
            }
            let fact_scope = symbols.insert_symbol(
                SideTableSymbolKind::BlockScope,
                Some(item_scope),
                0,
                source_id,
                false,
                None,
            );
            let self_name = symbols.self_name_id();
            symbols.insert_symbol(
                SideTableSymbolKind::Parameter,
                Some(fact_scope),
                self_name,
                source_id,
                false,
                None,
            );
            resolve_proof_facts(ast, sink, symbols, fact_scope, source_id, domain.facts);
        }
        Item::Capability(capability) => {
            let source_id = capability.name.source_span().source_id;
            for member in ast.items.capability_members(capability.members) {
                match member {
                    CapabilityMember::Field(field) => {
                        if field.type_reference.is_valid() {
                            resolve_type_reference(
                                ast,
                                sink,
                                symbols,
                                item_scope,
                                source_id,
                                field.type_reference,
                            );
                        }
                    }
                    CapabilityMember::State(state) => {
                        resolve_state_signature(
                            ast,
                            sink,
                            symbols,
                            item_scope,
                            source_id,
                            &state.signature,
                        );
                        resolve_contracts(
                            ast,
                            sink,
                            symbols,
                            item_scope,
                            source_id,
                            state.contracts,
                        );
                    }
                }
            }
        }
        Item::Conformance(conformance) => {
            let source_id = conformance.trait_name.source_span().source_id;
            resolve_type_parameter_types(
                ast,
                sink,
                symbols,
                item_scope,
                source_id,
                conformance.type_parameters,
            );
            let trait_text = conformance.trait_name.as_str(ast);
            if !trait_text.is_empty()
                && matches!(
                    symbols.resolve_path_str(
                        sink.read_side_table(),
                        item_scope,
                        source_id,
                        trait_text,
                        NS_TYPE | NS_CONFORMANCE,
                    ),
                    QualifiedNameLookup::NotFound | QualifiedNameLookup::UnknownMember { .. }
                )
            {
                sink.side_table.record_refusal(ResolveRefusal {
                    kind: ResolveRefusalKind::UndeclaredType,
                    span: conformance.trait_name.source_span(),
                    existing_symbol: None,
                    related_symbol: None,
                    type_lookup: Some(TypeLookup::ConformanceTrait(item_handle)),
                });
            }
            for &arg in ast
                .type_references
                .type_reference_handles(conformance.trait_arguments)
            {
                resolve_generic_argument_type_reference(
                    ast, sink, symbols, item_scope, source_id, arg,
                );
            }
            for (ordinal, member) in ast
                .items
                .conformance_members(conformance.members)
                .iter()
                .enumerate()
            {
                match member {
                    ConformanceMember::Machine(machine)
                    | ConformanceMember::TraitDefault { machine, .. }
                    | ConformanceMember::Synthesized(machine) => {
                        let name_id = symbols.intern_identifier(ast, &machine.name);
                        let member_scope = symbols
                            .find_direct_child_by_name_and_kind(
                                item_scope,
                                name_id,
                                SideTableSymbolKind::Machine,
                            )
                            .unwrap_or(item_scope);
                        resolve_machine_body_with_conformance(
                            ast,
                            sink,
                            symbols,
                            member_scope,
                            machine,
                            conformance
                                .is_public
                                .then_some((item_handle, ordinal as u32)),
                        );
                    }
                    ConformanceMember::Selection {
                        declaring_trait,
                        requirement,
                        target,
                    } => {
                        let target_path = ast.items.identifier_path_members(*target);
                        let parent = symbols
                            .record(item_scope)
                            .and_then(|record| record.parent())
                            .unwrap_or(item_scope);
                        let declared = symbols.resolve_path_str(
                            sink.read_side_table(),
                            parent,
                            source_id,
                            declaring_trait.as_str(ast),
                            NS_TYPE,
                        );
                        let selected =
                            with_identifier_path_segments(ast, target_path, |segments| {
                                symbols.resolve_qualified_path(
                                    sink.read_side_table(),
                                    parent,
                                    source_id,
                                    segments,
                                    NS_VALUE,
                                )
                            });
                        if let QualifiedNameLookup::Resolved { symbol: owner, .. } = declared
                            && sink.read_side_table().conformance_trait(item_scope) == Some(owner)
                            && let QualifiedNameLookup::Resolved { symbol, .. } = selected
                            && symbols
                                .record(symbol)
                                .is_some_and(|record| record.kind == SideTableSymbolKind::Machine)
                            && let Some(member) = sink
                                .read_side_table()
                                .conformance_member_symbol(item_scope.raw(), ordinal)
                        {
                            sink.side_table.selected_machines.push((member, symbol));
                            sink.note_deferred_symbol(symbol);
                        } else {
                            sink.side_table.record_refusal(ResolveRefusal {
                                kind: ResolveRefusalKind::UndeclaredIdentifier,
                                span: requirement.source_span(),
                                existing_symbol: None,
                                related_symbol: Some(item_scope),
                                type_lookup: Some(TypeLookup::ConformanceSelection {
                                    conformance: item_handle,
                                    ordinal: ordinal as u32,
                                }),
                            });
                        }
                    }
                }
            }
        }
        Item::Measure(measure) => {
            let name_parts = ast.items.identifier_path_members(measure.name);
            let source_id = name_parts
                .first()
                .map_or(ast.source_id, |ident| ident.source_span().source_id);
            let measure_scope = symbols.insert_symbol(
                SideTableSymbolKind::BlockScope,
                Some(item_scope),
                0,
                source_id,
                false,
                None,
            );
            if measure.parameter.is_valid() {
                let param = ast.items.state_parameter(measure.parameter);
                if param.type_reference.is_valid() {
                    resolve_type_reference(
                        ast,
                        sink,
                        symbols,
                        measure_scope,
                        source_id,
                        param.type_reference,
                    );
                }
                let parameter_name = symbols.intern_identifier(ast, &param.name);
                symbols.insert_symbol(
                    SideTableSymbolKind::Parameter,
                    Some(measure_scope),
                    parameter_name,
                    source_id,
                    false,
                    None,
                );
            }
            if measure.return_type.is_valid() {
                resolve_type_reference(
                    ast,
                    sink,
                    symbols,
                    measure_scope,
                    source_id,
                    measure.return_type,
                );
            }
            let lexicographic_owner = if measure.lexicographic && name_parts.len() >= 2 {
                with_identifier_path_segments(
                    ast,
                    &name_parts[..name_parts.len() - 1],
                    |owner_segments| match symbols.resolve_qualified_path(
                        sink.read_side_table(),
                        item_scope,
                        source_id,
                        owner_segments,
                        NS_TYPE,
                    ) {
                        QualifiedNameLookup::Resolved { symbol, .. } => {
                            Some(symbols.follow_alias_target(symbol))
                        }
                        QualifiedNameLookup::NotFound
                        | QualifiedNameLookup::UnknownMember { .. } => None,
                    },
                )
            } else {
                None
            };
            for &expr in ast.expressions.expression_handles(measure.body) {
                if let Some(owner_scope) = lexicographic_owner
                    && let ExpressionNode::Name {
                        members,
                        application: None,
                    } = ast.expressions.expression(expr)
                {
                    let member_idents = ast.expressions.identifier_path_members(*members);
                    if member_idents.len() == 1 {
                        let field_text = member_idents[0].as_str(ast);
                        if let Some(field_name_id) = symbols.names.lookup(field_text)
                            && let Some(field_sym) = symbols.find_direct_child_in_namespace(
                                owner_scope,
                                field_name_id,
                                NS_FIELD,
                            )
                        {
                            sink.bind_expression_symbol(expr, field_sym);
                            continue;
                        }
                    }
                }
                resolve_expression(ast, sink, symbols, measure_scope, source_id, expr, false);
            }
        }
        Item::Use(_) | Item::Package(_) => {}
    }
}

fn check_interface_type(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &SideTableSymbolIndex,
    resolved: Option<SymbolId>,
    span: SourceSpan,
    public_conformance: Option<(ItemHandle, u32)>,
) {
    let Some(symbol) = resolved else { return };
    let Some(record) = symbols.record(symbol) else {
        return;
    };
    if !record.is_public()
        && let Some(handle) = symbols.item_handle(symbol)
    {
        let exposes_private = match ast.root_item(handle) {
            Item::Data(_) | Item::Trait(_) => true,
            Item::TypeAlias(alias) => !matches!(
                ast.type_references.type_reference(alias.expansion),
                TypeReferenceNode::Callable { .. }
            ),
            Item::Capability(_)
            | Item::Conformance(_)
            | Item::Const(_)
            | Item::Domain(_)
            | Item::Machine(_)
            | Item::Measure(_)
            | Item::Package(_)
            | Item::Use(_) => false,
        };
        if exposes_private {
            let type_lookup = match public_conformance {
                Some((conformance, member_ordinal)) => TypeLookup::ConformancePrivateInterface {
                    conformance,
                    member_ordinal,
                    declaration: handle,
                },
                None => TypeLookup::PrivateInterface(handle),
            };
            sink.side_table.record_refusal(ResolveRefusal {
                kind: ResolveRefusalKind::PrivateInterface,
                span,
                existing_symbol: Some(symbol),
                related_symbol: None,
                type_lookup: Some(type_lookup),
            });
        }
    }
}

pub(super) fn resolve_domain_carrier(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    scope: SymbolId,
    domain: &syntax_trees::item::DomainDefinition,
) -> Option<SymbolId> {
    let span = domain.name.source_span();
    let carrier = resolve_type_reference(
        ast,
        sink,
        symbols,
        scope,
        span.source_id,
        domain.target_type,
    )?;
    sink.side_table.domain_carriers.push((span, carrier));
    Some(carrier)
}

/// The declared trait belongs to the machine header. Its type arguments
/// and executable body can remain deferred during test discovery.
pub(super) fn resolve_satisfied_traits(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    machine_scope: SymbolId,
    machine: &Machine,
) {
    if !machine.satisfies.is_empty() {
        sink.side_table.satisfying_machines.push(machine_scope);
    }
    let source_id = machine.name.source_span().source_id;
    for clause in ast.items.satisfies_clauses(machine.satisfies) {
        let span = clause.trait_name.source_span();
        if let QualifiedNameLookup::Resolved { symbol, .. } = symbols.resolve_path_str(
            sink.read_side_table(),
            machine_scope,
            source_id,
            clause.trait_name.as_str(ast),
            NS_TYPE,
        ) {
            sink.side_table.satisfied_traits.push((span, symbol));
        }
    }
}

fn resolve_machine_body(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    machine_scope: SymbolId,
    machine: &Machine,
) {
    resolve_machine_body_with_conformance(ast, sink, symbols, machine_scope, machine, None);
}

fn resolve_machine_body_with_conformance(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    machine_scope: SymbolId,
    machine: &Machine,
    public_conformance: Option<(ItemHandle, u32)>,
) {
    if !sink.enter_depth(machine.name.source_span()) {
        return;
    }
    resolve_machine_body_inner(
        ast,
        sink,
        symbols,
        machine_scope,
        machine,
        public_conformance,
    );
    sink.leave_depth();
}

fn type_ref_is_build_plan(ast: &SyntaxTrees, handle: TypeReferenceHandle) -> bool {
    if !handle.is_valid() {
        return false;
    }
    match ast.type_references.type_reference(handle) {
        TypeReferenceNode::Reference { referee, .. } => type_ref_is_build_plan(ast, *referee),
        TypeReferenceNode::Named(ident) => {
            let span = ident.source_span().span;
            (span.end.saturating_sub(span.start) == 9 || span.is_empty())
                && ident.as_str(ast) == "BuildPlan"
        }
        TypeReferenceNode::Generic { base_name, .. } => {
            let span = base_name.source_span().span;
            (span.end.saturating_sub(span.start) == 9 || span.is_empty())
                && base_name.as_str(ast) == "BuildPlan"
        }
        TypeReferenceNode::Constrained { .. }
        | TypeReferenceNode::FixedArray { .. }
        | TypeReferenceNode::Slice { .. }
        | TypeReferenceNode::StaticSelection(_)
        | TypeReferenceNode::ConstructorCarrier(_)
        | TypeReferenceNode::Callable { .. }
        | TypeReferenceNode::ConstExpression(_)
        | TypeReferenceNode::SomeOpening(_)
        | TypeReferenceNode::Unit => false,
    }
}

fn resolve_machine_body_inner(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    machine_scope: SymbolId,
    machine: &Machine,
    public_conformance: Option<(ItemHandle, u32)>,
) {
    let source_id = machine.name.source_span().source_id;
    // Dual-use files (e.g. a named Build entry sharing a file with its Product entry, or a
    // Build helper package also imported by a Product) contain Build-phase machines taking
    // `BuildPlan`. During Product compilation `BuildPlan` is absent from scope; skip those
    // Build-phase machines here so they do not spuriously fail Product resolution.
    if !symbols.is_build_scope_source(source_id)
        && ast
            .items
            .state_handles(machine.states)
            .iter()
            .any(|&state_handle| {
                let state = ast.items.state(state_handle);
                ast.items
                    .state_parameters(state.parameters)
                    .iter()
                    .any(|&param_handle| {
                        type_ref_is_build_plan(
                            ast,
                            ast.items.state_parameter(param_handle).type_reference,
                        )
                    })
            })
        && symbols
            .lexical_candidate(machine_scope, "BuildPlan", NS_TYPE)
            .is_none()
    {
        sink.side_table.deferred_body_symbols.push(machine_scope);
        return;
    }
    resolve_type_parameter_types(
        ast,
        sink,
        symbols,
        machine_scope,
        source_id,
        machine.type_parameters,
    );
    // The callback contract and the supplied machine can name different declarations
    // with the same spelling. Resolve each supplied index in the machine's scope.
    for clause in ast.items.satisfies_clauses(machine.satisfies) {
        for &argument in ast.type_references.type_reference_handles(clause.arguments) {
            resolve_generic_argument_type_reference(
                ast,
                sink,
                symbols,
                machine_scope,
                source_id,
                argument,
            );
        }
    }

    resolve_satisfied_traits(ast, sink, symbols, machine_scope, machine);

    for &reach in ast
        .type_references
        .type_reference_handles(machine.service_reaches)
    {
        resolve_service_reach_reference(ast, sink, symbols, machine_scope, source_id, reach);
    }

    let mut entry_state_scope: Option<SymbolId> = None;

    for (state_ordinal, &state_handle) in ast.items.state_handles(machine.states).iter().enumerate()
    {
        let state = ast.items.state(state_handle);
        let state_scope = symbols.state_scope(ast, machine_scope, &state.name, source_id);
        if state.name.is_source_backed() {
            sink.side_table
                .state_symbols
                .push((state_handle, state_scope));
        }
        if state_ordinal == 0 {
            entry_state_scope = Some(state_scope);
        }

        // Resolve and register state parameters (rejecting duplicate parameter names).
        for &param_handle in ast.items.state_parameters(state.parameters) {
            let parameter = ast.items.state_parameter(param_handle);
            if parameter.type_reference.is_valid() {
                let resolved = resolve_type_reference(
                    ast,
                    sink,
                    symbols,
                    state_scope,
                    source_id,
                    parameter.type_reference,
                );
                if state_ordinal == 0 && (machine.is_public || public_conformance.is_some()) {
                    check_interface_type(
                        ast,
                        sink,
                        symbols,
                        resolved,
                        parameter.name.source_span(),
                        public_conformance,
                    );
                }
            }
            let parameter_name_id = symbols.intern_identifier(ast, &parameter.name);
            if let Some(existing) = symbols.find_direct_child_by_name_and_kind(
                state_scope,
                parameter_name_id,
                SideTableSymbolKind::Parameter,
            ) {
                SideTableSymbolIndex::record_refusal(
                    sink.side_table,
                    ResolveRefusalKind::DuplicateParameter,
                    parameter.name.source_span(),
                    Some(existing),
                    Some(state_scope),
                );
                continue;
            }
            symbols.insert_symbol(
                SideTableSymbolKind::Parameter,
                Some(state_scope),
                parameter_name_id,
                source_id,
                false,
                None,
            );
        }

        if state.return_type.is_valid() {
            let resolved = resolve_type_reference(
                ast,
                sink,
                symbols,
                state_scope,
                source_id,
                state.return_type,
            );
            if state_ordinal == 0 && (machine.is_public || public_conformance.is_some()) {
                check_interface_type(
                    ast,
                    sink,
                    symbols,
                    resolved,
                    machine.name.source_span(),
                    public_conformance,
                );
            }
        }

        resolve_contracts(ast, sink, symbols, state_scope, source_id, state.contracts);

        for &stmt_handle in ast.items.statements(state.statements) {
            resolve_statement(ast, sink, symbols, state_scope, source_id, stmt_handle);
        }
    }

    let contract_scope = entry_state_scope.unwrap_or(machine_scope);
    for &invoke in ast.type_references.type_reference_handles(machine.invokes) {
        resolve_invocation_reference(ast, sink, symbols, contract_scope, source_id, invoke);
    }
    resolve_contracts(
        ast,
        sink,
        symbols,
        contract_scope,
        source_id,
        machine.contracts,
    );

    for &subject in ast.expressions.expression_handles(machine.ranking_subjects) {
        resolve_expression(
            ast,
            sink,
            symbols,
            contract_scope,
            source_id,
            subject,
            false,
        );
    }
    for &arg in ast
        .expressions
        .expression_handles(machine.ranking_view_arguments)
    {
        resolve_expression(ast, sink, symbols, contract_scope, source_id, arg, false);
    }
    if machine.ranking_range.is_valid() {
        resolve_expression(
            ast,
            sink,
            symbols,
            contract_scope,
            source_id,
            machine.ranking_range,
            false,
        );
    }

    // Resolve nested machines.
    for nested_handle in machine.nested_machines.handles() {
        resolve_item_body(ast, sink, symbols, machine_scope, nested_handle);
    }
}

fn resolve_state_signature(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    owner_scope: SymbolId,
    source_id: SourceId,
    signature: &StateSignature,
) {
    let signature_scope = symbols.insert_symbol(
        SideTableSymbolKind::BlockScope,
        Some(owner_scope),
        0,
        source_id,
        false,
        None,
    );
    for parameter in ast.items.type_parameters(signature.type_parameters) {
        let name_id = symbols.intern_identifier(ast, &parameter.name);
        let kind = if parameter.kind.is_const_or_value() {
            SideTableSymbolKind::GenericConstParam
        } else {
            SideTableSymbolKind::GenericParam
        };
        let symbol =
            symbols.insert_symbol(kind, Some(signature_scope), name_id, source_id, false, None);
        sink.side_table
            .bind_parameter_symbol(parameter.name.source_span(), symbol);
    }
    resolve_type_parameter_types(
        ast,
        sink,
        symbols,
        signature_scope,
        source_id,
        signature.type_parameters,
    );
    let body_scope = symbols.insert_symbol(
        SideTableSymbolKind::BlockScope,
        Some(signature_scope),
        0,
        source_id,
        false,
        None,
    );
    for &param_handle in ast.items.state_parameters(signature.parameters) {
        let parameter = ast.items.state_parameter(param_handle);
        if parameter.type_reference.is_valid() {
            resolve_type_reference(
                ast,
                sink,
                symbols,
                body_scope,
                source_id,
                parameter.type_reference,
            );
        }
        let name_id = symbols.intern_identifier(ast, &parameter.name);
        symbols.insert_symbol(
            SideTableSymbolKind::Parameter,
            Some(body_scope),
            name_id,
            source_id,
            false,
            None,
        );
    }
    for &reach in ast
        .type_references
        .type_reference_handles(signature.service_reaches)
    {
        resolve_service_reach_reference(ast, sink, symbols, body_scope, source_id, reach);
    }
    for &invoke in ast
        .type_references
        .type_reference_handles(signature.invokes)
    {
        resolve_invocation_reference(ast, sink, symbols, body_scope, source_id, invoke);
    }
    if signature.return_type.is_valid() {
        resolve_type_reference(
            ast,
            sink,
            symbols,
            body_scope,
            source_id,
            signature.return_type,
        );
    }
    resolve_contracts(
        ast,
        sink,
        symbols,
        body_scope,
        source_id,
        signature.contracts,
    );
    if let Some(default_body) = signature.default_body {
        for nested_handle in default_body.nested_machines.handles() {
            if let Item::Machine(nested_machine) = ast.root_item(nested_handle) {
                super::declarations::index_machine_item(
                    ast,
                    sink,
                    symbols,
                    body_scope,
                    nested_handle,
                    nested_machine,
                    true,
                );
            }
        }
        for &stmt in ast.items.statements(default_body.statements) {
            resolve_statement(ast, sink, symbols, body_scope, source_id, stmt);
        }
        for nested_handle in default_body.nested_machines.handles() {
            resolve_item_body(ast, sink, symbols, body_scope, nested_handle);
        }
    }
}

pub(super) fn resolve_type_parameter_types(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    scope: SymbolId,
    source_id: SourceId,
    span: arena::HandleSpan<syntax_trees::item::TypeParameter>,
) {
    for param in ast.items.type_parameters(span) {
        match &param.kind {
            TypeParameterKind::Const { type_reference }
            | TypeParameterKind::Value { type_reference } => {
                if type_reference.is_valid()
                    && let Some(target_symbol) = resolve_type_reference(
                        ast,
                        sink,
                        symbols,
                        scope,
                        source_id,
                        *type_reference,
                    )
                {
                    let parameter_name_id = symbols.intern_identifier(ast, &param.name);
                    if let Some(param_sym) = symbols.find_direct_child_by_name_and_kind(
                        scope,
                        parameter_name_id,
                        SideTableSymbolKind::GenericConstParam,
                    ) && let Some(record) = symbols.record_mut(param_sym)
                    {
                        record.set_alias_target_symbol(Some(target_symbol));
                    }
                }
            }
            TypeParameterKind::Proof { contract } => {
                resolve_state_signature(ast, sink, symbols, scope, source_id, contract);
            }
            TypeParameterKind::Machine {
                contract: Some(MachineParameterContract::Structural(sig)),
            } => {
                resolve_state_signature(ast, sink, symbols, scope, source_id, sig);
            }
            TypeParameterKind::Machine {
                contract:
                    Some(MachineParameterContract::Nominal {
                        requirement,
                        trait_arguments,
                        ..
                    }),
            } => {
                let path = ast.items.identifier_path_members(*requirement);
                let selected = with_identifier_path_segments(ast, path, |segments| {
                    symbols.resolve_qualified_path(
                        sink.read_side_table(),
                        scope,
                        source_id,
                        segments,
                        NS_VALUE | NS_TYPE,
                    )
                });
                if let QualifiedNameLookup::Resolved { symbol, .. } = selected
                    && let Some(parameter) = sink.parameter_symbol(param.name.source_span())
                    && sink.read_side_table().trait_method(symbol).is_some()
                {
                    sink.side_table.nominal_contracts.push((parameter, symbol));
                } else {
                    SideTableSymbolIndex::record_refusal(
                        sink.side_table,
                        ResolveRefusalKind::UndeclaredType,
                        param.name.source_span(),
                        None,
                        None,
                    );
                }
                for &arg in ast.type_references.type_reference_handles(*trait_arguments) {
                    resolve_generic_argument_type_reference(
                        ast, sink, symbols, scope, source_id, arg,
                    );
                }
            }
            TypeParameterKind::Proposition {
                contract: Some(prop_sig),
            } => {
                for &handle in ast.items.state_parameters(prop_sig.parameters) {
                    let parameter = ast.items.state_parameter(handle);
                    if parameter.type_reference.is_valid() {
                        resolve_type_reference(
                            ast,
                            sink,
                            symbols,
                            scope,
                            source_id,
                            parameter.type_reference,
                        );
                    }
                }
                if prop_sig.result.is_valid() {
                    resolve_type_reference(ast, sink, symbols, scope, source_id, prop_sig.result);
                }
            }
            TypeParameterKind::Type
            | TypeParameterKind::Implementation
            | TypeParameterKind::Machine {
                contract:
                    None
                    | Some(
                        MachineParameterContract::Inferred
                        | MachineParameterContract::RequirementIdentity,
                    ),
            }
            | TypeParameterKind::Proposition { contract: None }
            | TypeParameterKind::SomeType => {}
        }
    }
}

fn resolve_contracts(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    scope: SymbolId,
    source_id: SourceId,
    contracts: arena::HandleSpan<CapabilityContract>,
) {
    for contract in ast.items.capability_contracts(contracts) {
        if let CapabilityContractKind::EnsuresForResultCase { result_case } = contract.kind {
            let path = ast.items.identifier_path_members(result_case);
            if let Some(member) = path.last() {
                with_identifier_path_segments(ast, path, |segments| {
                    if let QualifiedNameLookup::Resolved { symbol, .. } = symbols
                        .resolve_qualified_path(
                            sink.read_side_table(),
                            scope,
                            source_id,
                            segments,
                            NS_VALUE,
                        )
                        && sink.read_side_table().variant_owner(symbol).is_some()
                    {
                        sink.side_table
                            .proof_memberships
                            .push((member.source_span(), symbol));
                    }
                });
            }
        }
        let is_ensures = matches!(
            contract.kind,
            CapabilityContractKind::Ensures | CapabilityContractKind::EnsuresForResultCase { .. }
        );
        let is_callback_delegation = matches!(
            contract.kind,
            CapabilityContractKind::CallbackDelegation { .. }
        );
        let contract_scope =
            if (!is_callback_delegation && contract.binding.is_some()) || is_ensures {
                let block_scope = symbols.insert_symbol(
                    SideTableSymbolKind::BlockScope,
                    Some(scope),
                    0,
                    source_id,
                    false,
                    None,
                );
                if let Some(binding) = &contract.binding {
                    let name_id = symbols.intern_identifier(ast, binding);
                    symbols.insert_symbol(
                        SideTableSymbolKind::Local,
                        Some(block_scope),
                        name_id,
                        source_id,
                        false,
                        None,
                    );
                }
                if is_ensures {
                    let result_name = symbols.names.intern("result");
                    if symbols
                        .find_direct_child_by_name_and_kind(
                            block_scope,
                            result_name,
                            SideTableSymbolKind::Local,
                        )
                        .is_none()
                    {
                        symbols.insert_symbol(
                            SideTableSymbolKind::Local,
                            Some(block_scope),
                            result_name,
                            source_id,
                            false,
                            None,
                        );
                    }
                }
                block_scope
            } else {
                scope
            };
        resolve_proof_facts(
            ast,
            sink,
            symbols,
            contract_scope,
            source_id,
            contract.facts,
        );
    }
}

fn resolve_proof_facts(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    scope: SymbolId,
    source_id: SourceId,
    facts: arena::HandleSpan<ProofFact>,
) {
    for fact in ast.items.proof_facts(facts) {
        match fact {
            ProofFact::Expression(expr) => {
                if expr.is_valid() {
                    resolve_expression(ast, sink, symbols, scope, source_id, *expr, false);
                }
            }
            ProofFact::Membership(membership) => {
                if membership.value.is_valid() {
                    resolve_expression(
                        ast,
                        sink,
                        symbols,
                        scope,
                        source_id,
                        membership.value,
                        false,
                    );
                }
                let domain_idents = ast.items.identifier_path_members(membership.domain);
                if !domain_idents.is_empty() {
                    let first_span = domain_idents[0].source_span();
                    let last_span = domain_idents.last().unwrap().source_span();
                    let full_span = SourceSpan::new(
                        first_span.source_id,
                        source_text::Span::new(first_span.span.start, last_span.span.end),
                    );
                    with_identifier_path_segments(ast, domain_idents, |segments| {
                        if check_ambiguous_case_domain_membership(
                            ast, sink, symbols, scope, segments, full_span,
                        ) {
                            return;
                        }
                        match symbols.resolve_qualified_path(
                            sink.read_side_table(),
                            scope,
                            source_id,
                            segments,
                            NS_DOMAIN | NS_TYPE | NS_VALUE,
                        ) {
                            QualifiedNameLookup::Resolved { symbol, .. } => {
                                sink.side_table.proof_memberships.push((last_span, symbol));
                            }
                            QualifiedNameLookup::NotFound
                            | QualifiedNameLookup::UnknownMember { .. } => {
                                SideTableSymbolIndex::record_refusal(
                                    sink.side_table,
                                    ResolveRefusalKind::UndeclaredType,
                                    domain_idents[0].source_span(),
                                    None,
                                    None,
                                );
                            }
                        }
                    });
                }
                for &arg in ast
                    .type_references
                    .type_reference_handles(membership.domain_arguments)
                {
                    resolve_generic_argument_type_reference(
                        ast, sink, symbols, scope, source_id, arg,
                    );
                }
            }
        }
    }
}

mod statements_and_expressions;
mod type_references;

use statements_and_expressions::{
    check_ambiguous_case_domain_membership, resolve_expression, resolve_statement,
};
pub(crate) use type_references::resolve_type_reference;
use type_references::{
    TypePosition, private_import, resolve_applied_member, resolve_generic_argument_type_reference,
    resolve_invocation_reference, resolve_mathematical_type, resolve_reference,
    resolve_service_reach_reference, resolve_static_machine_argument,
};
