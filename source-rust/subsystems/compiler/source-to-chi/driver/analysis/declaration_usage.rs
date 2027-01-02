// Tracks advisory unused-declaration and ungranted-boundary-claim warnings merged across Build and Product stages.

use super::advisories::{AdvisoryKey, merge_sorted_advisories};
use diagnostics::{Diagnostic, ResolvedSourceLocation};
use semantic_vocabulary::PackageKeyIdentity;
use source_provenance::DependencyScope;
use std::cmp::Ordering;

/// Roots for unused-declaration reporting only. Product typing can retain
/// Build files, but each pass owns the declarations in its own scope.
#[derive(Clone, Copy)]
pub(crate) enum AdvisoryRoots<'a> {
    Build(source_text::SourceId),
    Product {
        entry: Option<&'a str>,
        bindings: &'a [crate::compile_product::SideTableRootBinding],
        subject: Option<PackageKeyIdentity>,
    },
}

fn merge_owned_advisories<V>(
    target: &mut Vec<(AdvisoryKey, V)>,
    mut incoming: Vec<(AdvisoryKey, V)>,
    mut combine: impl FnMut(&mut V, &V),
) {
    if incoming.is_empty() {
        return;
    }
    incoming.sort_by(|(left, _), (right, _)| left.cmp(right));
    incoming.dedup_by(|(key, value), (previous, retained)| {
        if key != previous {
            return false;
        }
        combine(retained, value);
        true
    });
    if target.is_empty() {
        *target = incoming;
        return;
    }
    let existing = std::mem::take(target);
    target.reserve(existing.len().saturating_add(incoming.len()));
    let mut existing_iter = existing.into_iter().peekable();
    let mut incoming_iter = incoming.into_iter().peekable();
    while let Some(incoming_front) = incoming_iter.peek() {
        let Some(existing_front) = existing_iter.peek() else {
            target.extend(incoming_iter);
            break;
        };
        match existing_front.0.cmp(&incoming_front.0) {
            Ordering::Less => {
                target.push(existing_iter.next().expect("peeked existing entry"));
            }
            Ordering::Greater => {
                target.push(incoming_iter.next().expect("peeked incoming entry"));
            }
            Ordering::Equal => {
                let mut merged = existing_iter.next().expect("peeked existing entry");
                let (_, incoming_value) = incoming_iter.next().expect("peeked incoming entry");
                combine(&mut merged.1, &incoming_value);
                target.push(merged);
            }
        }
    }
    target.extend(existing_iter);
}

/// The same captured file may be checked under Build and Product scopes or across
/// multiple targets. Its path, start byte and source contents identify the authored
/// declaration across those stages, matching `FileImportAdvisories`.
#[derive(Clone, Default)]
pub struct DeclarationUsageAdvisories(
    Vec<(AdvisoryKey, (&'static str, Box<str>, bool))>, // Sorted by `AdvisoryKey`; `(kind, name, used)` OR-merged across stages.
    /// Each own-package admission claim, by the same identity, and whether a
    /// root grant of some stage accepts it.
    Vec<(AdvisoryKey, (Box<str>, bool))>, // Sorted by `AdvisoryKey`; `(name, granted)` OR-merged across stages.
);

/// Side tables consulted for package-private declaration reachability.
#[derive(Clone, Copy)]
pub(crate) struct UsageSideTables<'a> {
    pub(crate) syntax: &'a syntax_trees::SyntaxTrees,
    pub(crate) dense_index: &'a syntax_trees::DenseSyntaxIndex,
    pub(crate) resolved: &'a symbol_resolved_trees::side_table::ResolvedSideTable,
    pub(crate) typed: &'a typed_trees::side_table::TypedSideTable,
    pub(crate) prepared: &'a prepared_source::side_table::PreparedSideTable,
}

/// Side tables and source map consulted when observing boundary admission claims.
#[derive(Clone, Copy)]
pub(crate) struct ClaimObservationTables<'a> {
    pub(crate) syntax: &'a syntax_trees::SyntaxTrees,
    pub(crate) dense_index: &'a syntax_trees::DenseSyntaxIndex,
    pub(crate) resolved: &'a symbol_resolved_trees::side_table::ResolvedSideTable,
    pub(crate) sources: &'a crate::source_inputs::SourceMap,
}

impl DeclarationUsageAdvisories {
    /// Observe package-private top-level declarations (`machine`, `const`, `data`,
    /// `domain`) directly from frozen `SyntaxTrees` + Stage 02/03/04 additive
    /// side-tables (`ResolvedSideTable`, `TypedSideTable`, `PreparedSideTable`).
    pub(crate) fn observe_side_tables(
        &mut self,
        tables: UsageSideTables<'_>,
        sources: &crate::source_inputs::SourceMap,
        roots: AdvisoryRoots<'_>,
    ) {
        let UsageSideTables {
            syntax,
            dense_index,
            resolved,
            typed,
            prepared,
        } = tables;
        use syntax_trees::item::Item;

        let (purpose, subject) = match roots {
            AdvisoryRoots::Build(entry) => (
                DependencyScope::Build,
                sources.get(entry).and_then(|file| file.package_identity),
            ),
            AdvisoryRoots::Product { subject, .. } => (DependencyScope::Product, subject),
        };
        let in_selected_user_scope = |source_id: source_text::SourceId| -> bool {
            sources.get(source_id).is_some_and(|file| {
                file.origin == source_admission::SourceOrigin::User
                    && file.dependency_scope == purpose
                    && sources.source_is_selected(source_id)
                    && file.package_identity == subject
            })
        };
        // Items outside the unused-declaration advisory are always roots.
        let advisory_declaration = |handle| {
            let (kind, name, public) = match syntax.root_item(handle) {
                Item::Machine(machine) => ("machine", &machine.name, machine.is_public),
                Item::Const(constant) => ("const", &constant.name, constant.is_public),
                Item::Data(data) => ("data", &data.name, data.is_public),
                Item::Domain(domain) => ("domain", &domain.name, domain.is_public),
                Item::Conformance(_)
                | Item::Trait(_)
                | Item::TypeAlias(_)
                | Item::Measure(_)
                | Item::Package(_)
                | Item::Use(_) => return None,
            };
            Some((kind, name, name.source_span(), public))
        };
        let item_count = syntax.roots.items.len();
        let mut reachable = vec![false; item_count];
        let mut queue: Vec<usize> = Vec::with_capacity(item_count);

        for (item_idx, &handle) in syntax.roots.items.iter().enumerate() {
            let is_root = advisory_declaration(handle).is_none_or(|(_, name, span, is_public)| {
                // Most items are installed declarations. Settle them without
                // reading their names out of the source text.
                if is_public || !in_selected_user_scope(span.source_id) {
                    return true;
                }
                let is_entry = match (syntax.root_item(handle), roots) {
                    (Item::Machine(machine), AdvisoryRoots::Build(entry)) => {
                        let name = name.as_str(syntax);
                        span.source_id == entry
                            && machine.attached_data.is_none()
                            && (name == "build"
                                || crate::BuildStageSource::named_profile(name, span.span)
                                    .is_some())
                    }
                    (
                        Item::Machine(_),
                        AdvisoryRoots::Product {
                            entry, bindings, ..
                        },
                    ) => {
                        let item_sym = dense_index
                            .items
                            .slot_index(handle)
                            .and_then(|slot| resolved.item_syms.get_raw_slot(slot as usize))
                            .unwrap_or(0);
                        name.as_str(syntax) == entry.unwrap_or("main")
                            || bindings
                                .iter()
                                .any(|binding| binding.implementation_symbol.raw() == item_sym)
                    }
                    _ => false,
                };
                is_entry || matches!(syntax.root_item(handle), Item::Machine(machine) if !machine.satisfies.is_empty())
            });
            if is_root {
                reachable[item_idx] = true;
                queue.push(item_idx);
            }
        }

        // Every edge targeting an already-reached root cannot change the BFS
        // reachable set. When every item is already an initial root (the common
        // case for dependency `build.omg` scripts), skip graph construction and
        // BFS completely; otherwise index only symbols targeting unreached items.
        if queue.len() < item_count {
            let mut item_spans: Vec<(source_text::SourceId, usize, usize)> =
                Vec::with_capacity(item_count);
            let mut symbol_to_items: Vec<(u32, usize)> = Vec::with_capacity(item_count * 2);
            let mut unreached_sym_to_items: Vec<(u32, usize)> = Vec::new();

            for (item_idx, &handle) in syntax.roots.items.iter().enumerate() {
                if let Some(span) = root_item_start_span(syntax, handle) {
                    item_spans.push((span.source_id, span.span.start, item_idx));
                }
                let item_sym = dense_index
                    .items
                    .slot_index(handle)
                    .and_then(|slot| resolved.item_syms.get_raw_slot(slot as usize))
                    .unwrap_or(0);
                if item_sym != 0 {
                    symbol_to_items.push((item_sym, item_idx));
                    if !reachable[item_idx] {
                        unreached_sym_to_items.push((item_sym, item_idx));
                    }
                }
            }

            // Map derived symbols (machine overloads, sum variants, record fields,
            // and conformance member machines) to their owning item indices.
            symbol_to_items.sort_unstable();
            symbol_to_items.dedup();
            unreached_sym_to_items.sort_unstable();
            unreached_sym_to_items.dedup();
            let mut derived_edges: Vec<(u32, usize)> = Vec::new();
            let mut unreached_derived_edges: Vec<(u32, usize)> = Vec::new();
            let mut map_derived = |derived_sym: u32, owner_sym: u32| {
                let start = symbol_to_items.partition_point(|&(sym, _)| sym < owner_sym);
                for &(sym, item_idx) in &symbol_to_items[start..] {
                    if sym != owner_sym {
                        break;
                    }
                    derived_edges.push((derived_sym, item_idx));
                    if !reachable[item_idx] {
                        unreached_derived_edges.push((derived_sym, item_idx));
                    }
                }
            };
            for entry in &resolved.machine_overloads {
                map_derived(entry.group.raw(), entry.machine_symbol.raw());
            }
            for &(variant_sym, owner_sym, _) in resolved.all_variant_owners() {
                map_derived(variant_sym.raw(), owner_sym.raw());
            }
            for &(field_sym, owner_sym) in &resolved.field_owners {
                map_derived(field_sym.raw(), owner_sym.raw());
            }
            for (owner_sym, member_sym) in resolved.all_conformance_members() {
                map_derived(member_sym.raw(), owner_sym.raw());
            }
            if !derived_edges.is_empty() {
                symbol_to_items.extend(derived_edges);
                symbol_to_items.sort_unstable();
                symbol_to_items.dedup();
            }
            if !unreached_derived_edges.is_empty() {
                unreached_sym_to_items.extend(unreached_derived_edges);
                unreached_sym_to_items.sort_unstable();
                unreached_sym_to_items.dedup();
            }

            if !unreached_sym_to_items.is_empty() {
                let min_unreached_sym = unreached_sym_to_items[0].0;
                let max_unreached_sym = unreached_sym_to_items[unreached_sym_to_items.len() - 1].0;
                let targets_unreached = |symbol_id: u32| -> Option<usize> {
                    if symbol_id < min_unreached_sym || symbol_id > max_unreached_sym {
                        return None;
                    }
                    let start = unreached_sym_to_items.partition_point(|&(sym, _)| sym < symbol_id);
                    unreached_sym_to_items
                        .get(start)
                        .is_some_and(|&(sym, _)| sym == symbol_id)
                        .then_some(start)
                };

                item_spans.sort_unstable_by_key(|&(source_id, start, _)| (source_id.0, start));
                let enclosing_item = |span: source_text::SourceSpan| -> Option<usize> {
                    let insert_position = item_spans.partition_point(|&(source_id, start, _)| {
                        (source_id.0, start) <= (span.source_id.0, span.span.start)
                    });
                    if insert_position == 0 {
                        return None;
                    }
                    let (owner_source, _, item_idx) = item_spans[insert_position - 1];
                    (owner_source == span.source_id).then_some(item_idx)
                };

                let mut edges: Vec<Vec<usize>> = vec![Vec::new(); item_count];

                // Nested declarations (`Envelope::Body`, `Frame::Two`, `Pair::LeftPos`)
                // retain their enclosing declaration's generic parameters and namespace.
                let mut named_items: Vec<(source_text::SourceId, &str, usize)> = Vec::new();
                for (item_idx, &handle) in syntax.roots.items.iter().enumerate() {
                    if let Some((source_id, name)) = root_item_source_name(syntax, handle) {
                        named_items.push((source_id, name, item_idx));
                    }
                }
                named_items.sort_unstable_by(|a, b| (a.0.0, a.1).cmp(&(b.0.0, b.1)));
                for &(source_id, name, child_idx) in &named_items {
                    if let Some((parent_name, _)) = name.rsplit_once("::") {
                        let start = named_items.partition_point(|&(sid, cand, _)| {
                            (sid.0, cand) < (source_id.0, parent_name)
                        });
                        for &(sid, cand, parent_idx) in &named_items[start..] {
                            if sid != source_id || cand != parent_name {
                                break;
                            }
                            if parent_idx != child_idx && !reachable[parent_idx] {
                                edges[child_idx].push(parent_idx);
                            }
                        }
                    }
                }
                // Domain aliases (`domain A::Both = A::Left & A::Right`) keep their
                // constituent domains reachable whenever the alias is reachable.
                for (item_idx, &handle) in syntax.roots.items.iter().enumerate() {
                    let Item::Domain(domain) = syntax.root_item(handle) else {
                        continue;
                    };
                    let Some(alias) = domain.alias.as_deref() else {
                        continue;
                    };
                    let source_id = domain.name.source_span().source_id;
                    let carrier_prefix =
                        domain.name.as_str(syntax).rsplit_once("::").map(|(p, _)| p);
                    for &constituent in &alias.constituents {
                        let members = syntax.items.identifier_path_members(constituent);
                        if members.is_empty() {
                            continue;
                        }
                        let joined = members
                            .iter()
                            .map(|id| id.as_str(syntax))
                            .collect::<Vec<_>>()
                            .join("::");
                        let qualified = (!joined.contains("::"))
                            .then(|| carrier_prefix.map(|prefix| format!("{prefix}::{joined}")))
                            .flatten();
                        for candidate in [Some(joined.as_str()), qualified.as_deref()]
                            .into_iter()
                            .flatten()
                        {
                            let start = named_items.partition_point(|&(sid, cand, _)| {
                                (sid.0, cand) < (source_id.0, candidate)
                            });
                            for &(sid, cand, target_idx) in &named_items[start..] {
                                if sid != source_id || cand != candidate {
                                    break;
                                }
                                if target_idx != item_idx && !reachable[target_idx] {
                                    edges[item_idx].push(target_idx);
                                }
                            }
                        }
                    }
                }

                let mut add_unreached_edges = |owner_idx: usize, symbol_id: u32, start: usize| {
                    for &(sym, target_idx) in &unreached_sym_to_items[start..] {
                        if sym != symbol_id {
                            break;
                        }
                        if target_idx != owner_idx {
                            edges[owner_idx].push(target_idx);
                        }
                    }
                };

                for (slot, &symbol_id) in resolved.expr_syms.as_slice().iter().enumerate() {
                    let Some(start) = targets_unreached(symbol_id) else {
                        continue;
                    };
                    let Some(handle) = dense_index.expressions.handle_at(slot) else {
                        continue;
                    };
                    let span = syntax.expressions.source_span(handle);
                    if let Some(owner_idx) = enclosing_item(span) {
                        add_unreached_edges(owner_idx, symbol_id, start);
                    }
                }
                for (slot, &symbol_id) in resolved.type_syms.as_slice().iter().enumerate() {
                    let Some(start) = targets_unreached(symbol_id) else {
                        continue;
                    };
                    let Some(handle) = dense_index.type_references.handle_at(slot) else {
                        continue;
                    };
                    if let Some(span) = type_reference_span(syntax, handle)
                        && let Some(owner_idx) = enclosing_item(span)
                    {
                        add_unreached_edges(owner_idx, symbol_id, start);
                    }
                }
                // Type alias expansions may synthesize carrier-qualified references
                // whose spans do not lie after the alias header; attach their resolved
                // targets directly to the alias item.
                for (item_idx, &handle) in syntax.roots.items.iter().enumerate() {
                    let Item::TypeAlias(alias) = syntax.root_item(handle) else {
                        continue;
                    };
                    let mut stack = Vec::new();
                    for root_ref in [alias.authored_expansion, alias.expansion] {
                        if root_ref.is_valid() {
                            stack.push(root_ref);
                        }
                    }
                    while let Some(type_ref) = stack.pop() {
                        if !type_ref.is_valid() {
                            continue;
                        }
                        if let Some(slot) = dense_index.type_references.slot_index(type_ref)
                            && let Some(symbol_id) = resolved.type_syms.get_raw_slot(slot as usize)
                            && let Some(start) = targets_unreached(symbol_id)
                        {
                            add_unreached_edges(item_idx, symbol_id, start);
                        }
                        use syntax_trees::types::TypeReferenceNode;
                        match syntax.type_references.type_reference(type_ref) {
                            TypeReferenceNode::Generic { arguments, .. } => {
                                stack.extend_from_slice(
                                    syntax.type_references.type_reference_handles(*arguments),
                                );
                            }
                            TypeReferenceNode::Reference { referee, .. } => stack.push(*referee),
                            TypeReferenceNode::Constrained { base_type, .. } => {
                                stack.push(*base_type);
                            }
                            TypeReferenceNode::FixedArray { element_type, .. }
                            | TypeReferenceNode::Slice { element_type } => {
                                stack.push(*element_type);
                            }
                            TypeReferenceNode::StaticSelection(path)
                            | TypeReferenceNode::ConstructorCarrier(path) => {
                                if path.type_reference.is_valid() {
                                    stack.push(path.type_reference);
                                }
                            }
                            TypeReferenceNode::Callable { .. }
                            | TypeReferenceNode::Named(_)
                            | TypeReferenceNode::SomeOpening(_)
                            | TypeReferenceNode::ConstExpression(_)
                            | TypeReferenceNode::Unit => {}
                        }
                    }
                }
                for (type_slot, domain_sym) in resolved.all_constraint_domains() {
                    let symbol_id = domain_sym.raw();
                    let Some(start) = targets_unreached(symbol_id) else {
                        continue;
                    };
                    let Some(handle) = dense_index.type_references.handle_at(type_slot as usize)
                    else {
                        continue;
                    };
                    if let Some(span) = type_reference_span(syntax, handle)
                        && let Some(owner_idx) = enclosing_item(span)
                    {
                        add_unreached_edges(owner_idx, symbol_id, start);
                    }
                }
                // Static arguments (`size_of::<T>()`, `width::<u<WIDTH>>()`, callbacks,
                // conformances) and span-resolved domains/data/carriers.
                let span_uses = resolved
                    .all_static_descriptor_uses()
                    .chain(resolved.cast_domains.iter().copied())
                    .chain(resolved.proof_memberships.iter().copied())
                    .chain(resolved.data_declarations.iter().copied())
                    .chain(resolved.domain_carriers.iter().copied())
                    .chain(resolved.satisfied_traits.iter().copied());
                for (span, symbol) in span_uses {
                    let symbol_id = symbol.raw();
                    let Some(start) = targets_unreached(symbol_id) else {
                        continue;
                    };
                    if let Some(owner) = enclosing_item(span) {
                        add_unreached_edges(owner, symbol_id, start);
                    }
                }
                // Operator dispatches (`a + b`, `s > 10`) and typed overload calls.
                for entry in &typed.call_targets {
                    let Some(start) = targets_unreached(entry.target_symbol) else {
                        continue;
                    };
                    let Some(handle) = dense_index
                        .expressions
                        .handle_at(entry.expression_slot as usize)
                    else {
                        continue;
                    };
                    let span = syntax.expressions.source_span(handle);
                    if let Some(owner_idx) = enclosing_item(span) {
                        add_unreached_edges(owner_idx, entry.target_symbol, start);
                    }
                }
                // Expanded transparent type aliases (`Frame<u32>::Two<bool8>` -> `Frame::Pair`)
                // surface their target `data` symbol on typed expressions and type references.
                let nominal_data_symbol = |raw_ty: u32| -> Option<u32> {
                    use typed_trees::side_table::{TypeId, TypeKind};
                    let mut current = TypeId::new(raw_ty)?;
                    for _ in 0..16 {
                        let row = typed.type_pool.row(current)?;
                        match row.kind {
                            TypeKind::Data | TypeKind::GenericInstance => {
                                return Some(row.data_first);
                            }
                            TypeKind::Reference | TypeKind::Slice | TypeKind::Array => {
                                current = TypeId::new(row.data_first)?;
                            }
                            _ => return None,
                        }
                    }
                    None
                };
                for (slot, &raw_ty) in typed.expr_types.as_slice().iter().enumerate() {
                    let Some(symbol_id) = nominal_data_symbol(raw_ty) else {
                        continue;
                    };
                    let Some(start) = targets_unreached(symbol_id) else {
                        continue;
                    };
                    let Some(handle) = dense_index.expressions.handle_at(slot) else {
                        continue;
                    };
                    let span = syntax.expressions.source_span(handle);
                    if let Some(owner_idx) = enclosing_item(span) {
                        add_unreached_edges(owner_idx, symbol_id, start);
                    }
                }
                for (slot, &raw_ty) in typed.type_ref_types.as_slice().iter().enumerate() {
                    let Some(symbol_id) = nominal_data_symbol(raw_ty) else {
                        continue;
                    };
                    let Some(start) = targets_unreached(symbol_id) else {
                        continue;
                    };
                    let Some(handle) = dense_index.type_references.handle_at(slot) else {
                        continue;
                    };
                    if let Some(span) = type_reference_span(syntax, handle)
                        && let Some(owner_idx) = enclosing_item(span)
                    {
                        add_unreached_edges(owner_idx, symbol_id, start);
                    }
                }
                // Conformance selection rows (`Metric::base = seven;`) and quotient
                // carrier/equivalence/relation declarations reference private targets
                // without an expression-level symbol edge.
                let symbol_edges = resolved
                    .selected_machines
                    .iter()
                    .copied()
                    .chain(resolved.quotient_carriers.iter().copied())
                    .chain(resolved.quotient_equivalences.iter().copied())
                    .chain(resolved.quotient_relations.iter().copied());
                for (owner_sym, target_sym) in symbol_edges {
                    let Some(target_start) = targets_unreached(target_sym.raw()) else {
                        continue;
                    };
                    let owner_raw = owner_sym.raw();
                    let start =
                        symbol_to_items.partition_point(|&(candidate, _)| candidate < owner_raw);
                    for &(candidate, owner) in &symbol_to_items[start..] {
                        if candidate != owner_raw {
                            break;
                        }
                        add_unreached_edges(owner, target_sym.raw(), target_start);
                    }
                }
                for call in &prepared.closed_calls {
                    if let prepared_source::side_table::PreparedCallTarget::Machine { spec_id } =
                        call.target
                        && let Some(caller) = prepared.specialization(call.caller_spec)
                        && let Some(target) = prepared.specialization(spec_id)
                        && let Some(target_start) = targets_unreached(target.declaration_symbol_id)
                    {
                        let symbol = caller.declaration_symbol_id;
                        let start =
                            symbol_to_items.partition_point(|&(candidate, _)| candidate < symbol);
                        for &(candidate, owner) in &symbol_to_items[start..] {
                            if candidate != symbol {
                                break;
                            }
                            add_unreached_edges(owner, target.declaration_symbol_id, target_start);
                        }
                    }
                }

                while let Some(current) = queue.pop() {
                    for &next in &edges[current] {
                        if !reachable[next] {
                            reachable[next] = true;
                            queue.push(next);
                        }
                    }
                }
            }
        }

        let mut observed = Vec::new();
        for (item_idx, &handle) in syntax.roots.items.iter().enumerate() {
            let Some((kind_label, name, span, is_public)) = advisory_declaration(handle) else {
                continue;
            };
            if is_public {
                continue;
            }
            let Some(file) = sources.get(span.source_id) else {
                continue;
            };
            if !in_selected_user_scope(span.source_id) {
                continue;
            }
            let seen = reachable[item_idx];
            observed.push((
                AdvisoryKey::new(&file.path, span.span.start, &file.source),
                (kind_label, Box::from(name.as_str(syntax)), seen),
            ));
        }
        merge_owned_advisories(&mut self.0, observed, |existing, incoming| {
            existing.2 |= incoming.2;
        });
    }

    /// Observe admission claims (bodyless boundary machines authoring an
    /// `ensures` fact) in `subjects` for `purpose` from frozen `SyntaxTrees`
    /// and Stage 02 [`symbol_resolved_trees::side_table::ResolvedSideTable`].
    pub(crate) fn observe_claims_side_tables(
        &mut self,
        tables: ClaimObservationTables<'_>,
        subjects: &[Option<PackageKeyIdentity>],
        purpose: DependencyScope,
        granted_symbol_ids: &[u32],
    ) {
        use syntax_trees::item::{CapabilityContractKind, Item};
        let ClaimObservationTables {
            syntax,
            dense_index,
            resolved,
            sources,
        } = tables;

        if subjects.is_empty() {
            return;
        }
        let mut granted_sorted: Vec<u32> = granted_symbol_ids
            .iter()
            .copied()
            .filter(|&symbol_id| symbol_id != 0)
            .collect();
        granted_sorted.sort_unstable();
        granted_sorted.dedup();

        let mut observed = Vec::new();
        for &handle in &syntax.roots.items {
            let Item::Machine(machine) = syntax.root_item(handle) else {
                continue;
            };
            if !machine.bodyless || !machine.boundary {
                continue;
            }
            let authors_fact = syntax
                .items
                .capability_contracts(machine.contracts)
                .iter()
                .any(|contract| {
                    matches!(contract.kind, CapabilityContractKind::Ensures)
                        && !contract.facts.is_empty()
                });
            let is_pure_result_assumption = {
                let entry_state = syntax
                    .items
                    .state_handles(machine.states)
                    .first()
                    .map(|&state_handle| syntax.items.state(state_handle));
                let has_result = entry_state.is_some_and(|state| state.return_type.is_valid());
                let has_mutable_or_borrowed_param = entry_state.is_some_and(|state| {
                    syntax
                        .items
                        .state_parameters(state.parameters)
                        .iter()
                        .any(|&param_handle| {
                            let param = syntax.items.state_parameter(param_handle);
                            param.is_mutable
                                || (param.type_reference.is_valid()
                                    && matches!(
                                        syntax.type_references.type_reference(param.type_reference),
                                        syntax_trees::types::TypeReferenceNode::Reference { .. }
                                    ))
                        })
                });
                let has_operational_clause = !machine.service_reaches.is_empty()
                    || !machine.invokes.is_empty()
                    || machine.suspends
                    || machine.blocks
                    || !machine.terminates_guarantee
                    || !machine.declares_no_crash_route
                    || machine.admitted_same_stack_bytes != 0
                    || machine.assembly_verbatim;
                has_result
                    && machine.attached_data.is_none()
                    && machine.spelling.is_none()
                    && machine.satisfies.is_empty()
                    && machine.lifetime_parameters.is_empty()
                    && !has_mutable_or_borrowed_param
                    && !has_operational_clause
            };
            if !authors_fact && !is_pure_result_assumption {
                continue;
            }
            let span = machine.name.source_span();
            let Some(file) = sources.get(span.source_id) else {
                continue;
            };
            let requested = subjects.contains(&file.package_identity)
                || (subjects.contains(&None)
                    && file.origin == source_admission::SourceOrigin::User);
            if file.origin.is_toolchain()
                || !sources.source_is_selected(span.source_id)
                || file.dependency_scope != purpose
                || !requested
            {
                continue;
            }
            let item_sym = dense_index
                .items
                .slot_index(handle)
                .and_then(|slot| resolved.item_syms.get_raw_slot(slot as usize))
                .unwrap_or(0);
            let granted = item_sym != 0 && granted_sorted.binary_search(&item_sym).is_ok();
            observed.push((
                AdvisoryKey::new(&file.path, span.span.start, &file.source),
                (Box::from(machine.name.as_str(syntax)), granted),
            ));
        }
        for &(symbol, math_handle) in &resolved.mathematical_definitions {
            let definition = syntax.root_mathematical_definition(math_handle);
            if !matches!(
                definition.body,
                syntax_trees::item::MathematicalDefinitionBody::Assumption
            ) {
                continue;
            }
            let span = definition.name.source_span();
            let Some(file) = sources.get(span.source_id) else {
                continue;
            };
            let requested = subjects.contains(&file.package_identity)
                || (subjects.contains(&None)
                    && file.origin == source_admission::SourceOrigin::User);
            if file.origin.is_toolchain()
                || !sources.source_is_selected(span.source_id)
                || file.dependency_scope != purpose
                || !requested
            {
                continue;
            }
            let granted = granted_sorted.binary_search(&symbol.raw()).is_ok();
            observed.push((
                AdvisoryKey::new(&file.path, span.span.start, &file.source),
                (Box::from(definition.name.as_str(syntax)), granted),
            ));
        }
        merge_owned_advisories(&mut self.1, observed, |existing, incoming| {
            existing.1 |= incoming.1;
        });
    }

    pub fn extend(&mut self, other: &Self) {
        merge_sorted_advisories(&mut self.0, &other.0, |existing, incoming| {
            existing.2 |= incoming.2;
        });
        merge_sorted_advisories(&mut self.1, &other.1, |existing, incoming| {
            existing.1 |= incoming.1;
        });
    }

    pub fn warnings(&self) -> Vec<Diagnostic> {
        let located = |key: &AdvisoryKey, text: String| {
            let position = source_text::SourcePosition::of(&key.source, key.byte_offset);
            let mut warning = Diagnostic::warning(text);
            warning.resolved_location = Some(ResolvedSourceLocation {
                path: key.path.to_path_buf(),
                package: None,
                line: position.line as u32,
                column: position.column as u32,
            });
            warning
        };
        let unused = self
            .0
            .iter()
            .filter(|(_, (_, _, used))| !used)
            .map(|(key, (kind, name, _))| located(key, format!("unused {kind} `{name}`")));
        let claims = self
            .1
            .iter()
            .filter(|(_, (_, granted))| !granted)
            .map(|(key, (name, _))| {
                located(
                    key,
                    format!(
                        "boundary claim `{name}` is an unproved axiom until Build grants it \
                         with `Build::accept_boundary`"
                    ),
                )
            });
        unused.chain(claims).collect()
    }
}

fn root_item_source_name(
    syntax: &syntax_trees::SyntaxTrees,
    handle: syntax_trees::declarations::ItemHandle,
) -> Option<(source_text::SourceId, &str)> {
    use syntax_trees::item::Item;
    let ident = match syntax.root_item(handle) {
        Item::Const(item) => &item.name,
        Item::Data(item) => &item.name,
        Item::Domain(item) => &item.name,
        Item::Machine(item) => &item.name,
        Item::Trait(item) => &item.name,
        Item::TypeAlias(item) => &item.name,
        Item::Conformance(_) | Item::Measure(_) | Item::Package(_) | Item::Use(_) => return None,
    };
    Some((ident.source_span().source_id, ident.as_str(syntax)))
}

fn earlier_span(
    first: Option<source_text::SourceSpan>,
    second: source_text::SourceSpan,
) -> source_text::SourceSpan {
    match first {
        Some(candidate)
            if candidate.source_id == second.source_id
                && candidate.span.start < second.span.start =>
        {
            candidate
        }
        _ => second,
    }
}

fn root_item_start_span(
    syntax: &syntax_trees::SyntaxTrees,
    handle: syntax_trees::declarations::ItemHandle,
) -> Option<source_text::SourceSpan> {
    use syntax_trees::item::Item;
    match syntax.root_item(handle) {
        Item::Conformance(item) => Some(earlier_span(
            item.alias.as_ref().map(|alias| alias.source_span()),
            item.trait_name.source_span(),
        )),
        Item::Const(item) => Some(item.name.source_span()),
        Item::Data(item) => Some(item.name.source_span()),
        Item::Domain(item) => {
            let target_span = item
                .target_type
                .is_valid()
                .then(|| type_reference_span(syntax, item.target_type))
                .flatten();
            Some(earlier_span(target_span, item.name.source_span()))
        }
        Item::Measure(item) => syntax
            .items
            .identifier_path_members(item.name)
            .first()
            .map(|id| id.source_span()),
        Item::Package(item) => syntax
            .items
            .identifier_path_members(item.path)
            .first()
            .map(|id| id.source_span()),
        Item::Use(item) => Some(item.span),
        Item::Machine(item) => Some(item.name.source_span()),
        Item::Trait(item) => Some(item.name.source_span()),
        Item::TypeAlias(item) => Some(item.name.source_span()),
    }
}

fn type_reference_span(
    syntax: &syntax_trees::SyntaxTrees,
    mut handle: syntax_trees::types::TypeReferenceHandle,
) -> Option<source_text::SourceSpan> {
    use syntax_trees::types::TypeReferenceNode;
    for _ in 0..64 {
        if !handle.is_valid() {
            return None;
        }
        match syntax.type_references.type_reference(handle) {
            TypeReferenceNode::Named(id) | TypeReferenceNode::SomeOpening(id) => {
                return Some(id.source_span());
            }
            TypeReferenceNode::Generic { base_name, .. } => {
                return Some(base_name.source_span());
            }
            TypeReferenceNode::Reference { referee, .. } => handle = *referee,
            TypeReferenceNode::Constrained { base_type, .. } => handle = *base_type,
            TypeReferenceNode::FixedArray { element_type, .. }
            | TypeReferenceNode::Slice { element_type } => handle = *element_type,
            TypeReferenceNode::StaticSelection(path)
            | TypeReferenceNode::ConstructorCarrier(path) => {
                if path.type_reference.is_valid() {
                    handle = path.type_reference;
                } else {
                    return path.path.first().map(|id| id.source_span());
                }
            }
            TypeReferenceNode::ConstExpression(expr) => {
                return Some(syntax.expressions.source_span(*expr));
            }
            TypeReferenceNode::Callable { .. } | TypeReferenceNode::Unit => return None,
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::driver::advisories::upsert_sorted_ref;
    use std::path::PathBuf;

    #[test]
    fn sorted_advisory_upsert_and_extend_or_merge_usage_and_claim_flags() {
        let path_a = PathBuf::from("alpha.omg");
        let path_b = PathBuf::from("beta.omg");
        let src_a = source_files::SlabStr::from("machine a() {}");
        let src_b = source_files::SlabStr::from("machine b() {}");

        let mut first = DeclarationUsageAdvisories::default();
        upsert_sorted_ref(&mut first.0, &path_b, 20, &src_b, || {
            ("machine", Box::from("b"), false)
        })
        .2 |= false;
        upsert_sorted_ref(&mut first.0, &path_a, 10, &src_a, || {
            ("machine", Box::from("a"), false)
        })
        .2 |= false;
        upsert_sorted_ref(&mut first.1, &path_a, 10, &src_a, || {
            (Box::from("claim_a"), false)
        })
        .1 |= false;

        let mut second = DeclarationUsageAdvisories::default();
        upsert_sorted_ref(&mut second.0, &path_a, 10, &src_a, || {
            ("machine", Box::from("a"), false)
        })
        .2 |= true;
        upsert_sorted_ref(&mut second.1, &path_a, 10, &src_a, || {
            (Box::from("claim_a"), false)
        })
        .1 |= true;

        first.extend(&second);
        assert_eq!(first.0.len(), 2);
        assert_eq!(first.0[0].0.path.as_ref(), path_a);
        assert!(first.0[0].1.2);
        assert!(!first.0[1].1.2);
        assert!(first.1[0].1.1);
        let warnings = first.warnings();
        assert_eq!(warnings.len(), 1);
        assert!(warnings[0].message.contains("unused machine `b`"));
    }

    #[test]
    fn extend_linear_merge_preserves_order_across_empty_and_interleaved_sets() {
        let path_a = PathBuf::from("a.omg");
        let path_b = PathBuf::from("b.omg");
        let path_c = PathBuf::from("c.omg");
        let path_d = PathBuf::from("d.omg");
        let source = source_files::SlabStr::from("machine x() {}");

        let mut left = DeclarationUsageAdvisories::default();
        upsert_sorted_ref(&mut left.0, &path_a, 1, &source, || {
            ("machine", Box::from("a"), false)
        });
        upsert_sorted_ref(&mut left.0, &path_c, 3, &source, || {
            ("const", Box::from("c"), true)
        });

        let mut right = DeclarationUsageAdvisories::default();
        upsert_sorted_ref(&mut right.0, &path_b, 2, &source, || {
            ("data", Box::from("b"), false)
        });
        upsert_sorted_ref(&mut right.0, &path_c, 3, &source, || {
            ("const", Box::from("c"), false)
        });
        upsert_sorted_ref(&mut right.0, &path_d, 4, &source, || {
            ("domain", Box::from("d"), true)
        });

        let mut empty = DeclarationUsageAdvisories::default();
        empty.extend(&right);
        assert_eq!(empty.0.len(), 3);

        left.extend(&right);
        assert_eq!(left.0.len(), 4);
        assert_eq!(left.0[0].0.path.as_ref(), path_a);
        assert_eq!(left.0[1].0.path.as_ref(), path_b);
        assert_eq!(left.0[2].0.path.as_ref(), path_c);
        assert_eq!(left.0[3].0.path.as_ref(), path_d);
        assert!(!left.0[0].1.2);
        assert!(!left.0[1].1.2);
        assert!(left.0[2].1.2);
        assert!(left.0[3].1.2);
    }

    #[test]
    fn merge_owned_advisories_sorts_coalesces_duplicates_and_merges_with_existing() {
        let path_a = PathBuf::from("a.omg");
        let path_b = PathBuf::from("b.omg");
        let source = source_files::SlabStr::from("machine x() {}");
        let mut target = vec![(
            AdvisoryKey::new(&path_a, 1, &source),
            ("machine", "a".to_owned(), false),
        )];
        let incoming = vec![
            (
                AdvisoryKey::new(&path_b, 2, &source),
                ("const", "b".to_owned(), false),
            ),
            (
                AdvisoryKey::new(&path_a, 1, &source),
                ("machine", "a".to_owned(), true),
            ),
            (
                AdvisoryKey::new(&path_b, 2, &source),
                ("const", "b".to_owned(), true),
            ),
        ];
        merge_owned_advisories(&mut target, incoming, |existing, next| {
            existing.2 |= next.2;
        });
        assert_eq!(target.len(), 2);
        assert_eq!(target[0].0.path.as_ref(), path_a);
        assert!(target[0].1.2);
        assert_eq!(target[1].0.path.as_ref(), path_b);
        assert!(target[1].1.2);
    }

    #[test]
    fn build_entries_are_roots_only_in_the_selected_build_file() {
        let text = "machine build() {} machine build_profile_fast() {} machine main() {}";
        let mut sources = crate::source_inputs::SourceMap::default();
        let mut file = sources
            .add_with_metadata(
                "build.omg".into(),
                text.into(),
                ".".into(),
                None,
                source_admission::SourceOrigin::User,
            )
            .clone();
        file.dependency_scope = DependencyScope::Build;
        let id = file.source_id;
        let sources = crate::source_inputs::SourceMap::from_files(vec![file]);
        let tokens = crate::test_support::frontend_fixture::Lexer::new(text)
            .tokenize()
            .unwrap();
        let mut syntax = syntax_trees::SyntaxTrees::new(id);
        source_parser::parse_with_shared_source(
            &mut syntax,
            id,
            source_files::SlabStr::from(text),
            &tokens,
        )
        .unwrap();
        let resolved = syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(
            syntax_trees_to_symbol_resolved_trees::ResolutionRequest::new(syntax),
        );
        assert!(resolved.is_ok());
        let typed = symbol_resolved_trees_to_typed_trees::type_resolved_syntax_program(resolved);
        assert!(typed.is_ok());
        let prepared = typed_trees_to_prepared_typed_trees::prepare_syntax_side_table(
            &typed.ast,
            &typed.dense_index,
            &typed.resolved,
            &typed.typed,
        );
        let warnings = |roots| {
            let mut usage = DeclarationUsageAdvisories::default();
            usage.observe_side_tables(
                UsageSideTables {
                    syntax: &typed.ast,
                    dense_index: &typed.dense_index,
                    resolved: &typed.resolved,
                    typed: &typed.typed,
                    prepared: &prepared,
                },
                &sources,
                roots,
            );
            usage.warnings()
        };
        let selected = warnings(AdvisoryRoots::Build(id));
        assert_eq!(selected.len(), 1);
        assert!(selected[0].message.contains("unused machine `main`"));
        assert_eq!(
            warnings(AdvisoryRoots::Build(source_text::SourceId(id.0 + 1))).len(),
            3
        );
        assert!(
            warnings(AdvisoryRoots::Product {
                entry: None,
                bindings: &[],
                subject: None
            })
            .is_empty()
        );
    }

    #[test]
    fn side_table_observe_usage_and_claims_without_typed_trees() {
        let source_text = "\
boundary machine ungranted_axiom(value: u64) -> u64 ensures result == value;
boundary machine granted_axiom(value: u64) -> u64 ensures result == value;

machine used_helper(value: u64) -> u64 {
    value +% 1u64
}

machine unused_helper(value: u64) -> u64 {
    value +% 2u64
}

machine main() -> u64 {
    used_helper(41u64)
}
";
        let mut sources = crate::source_inputs::SourceMap::default();
        let file = sources.add_with_metadata(
            PathBuf::from("claims.omg"),
            source_text.to_owned(),
            PathBuf::from("."),
            None,
            source_admission::SourceOrigin::User,
        );
        let source_id = file.source_id;
        let tokens = crate::test_support::frontend_fixture::Lexer::new(source_text)
            .tokenize()
            .expect("lex declaration usage fixture");
        let mut syntax = syntax_trees::SyntaxTrees::new(source_id);
        source_parser::parse_with_shared_source(
            &mut syntax,
            source_id,
            source_admission::SlabStr::from(source_text),
            &tokens,
        )
        .expect("parse declaration usage fixture");

        let resolved = syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(
            syntax_trees_to_symbol_resolved_trees::ResolutionRequest::new(syntax),
        );
        assert!(resolved.is_ok());
        let typed = symbol_resolved_trees_to_typed_trees::type_resolved_syntax_program(resolved);
        assert!(typed.is_ok());
        let prepared = typed_trees_to_prepared_typed_trees::prepare_syntax_side_table(
            &typed.ast,
            &typed.dense_index,
            &typed.resolved,
            &typed.typed,
        );

        let granted_sym = typed
            .ast
            .roots
            .items
            .iter()
            .copied()
            .find_map(|handle| {
                let syntax_trees::item::Item::Machine(machine) = typed.ast.root_item(handle) else {
                    return None;
                };
                if machine.name.as_str(&typed.ast) != "granted_axiom" {
                    return None;
                }
                let slot = typed.dense_index.items.slot_index(handle)?;
                typed.resolved.item_syms.get_raw_slot(slot as usize)
            })
            .expect("resolved symbol for granted_axiom");

        let mut advisories = DeclarationUsageAdvisories::default();
        advisories.observe_side_tables(
            UsageSideTables {
                syntax: &typed.ast,
                dense_index: &typed.dense_index,
                resolved: &typed.resolved,
                typed: &typed.typed,
                prepared: &prepared,
            },
            &sources,
            AdvisoryRoots::Product {
                entry: Some("main"),
                bindings: &[],
                subject: None,
            },
        );
        let claim_tables = ClaimObservationTables {
            syntax: &typed.ast,
            dense_index: &typed.dense_index,
            resolved: &typed.resolved,
            sources: &sources,
        };
        advisories.observe_claims_side_tables(
            claim_tables,
            &[None],
            DependencyScope::Product,
            &[granted_sym],
        );

        let warnings = advisories.warnings();
        assert!(
            warnings
                .iter()
                .any(|warning| warning.message.contains("unused machine `unused_helper`")),
            "expected unused_helper warning, got: {:?}",
            warnings.iter().map(|w| &w.message).collect::<Vec<_>>()
        );
        assert!(
            !warnings
                .iter()
                .any(|warning| warning.message.contains("`used_helper`")),
            "used_helper must not warn, got: {:?}",
            warnings.iter().map(|w| &w.message).collect::<Vec<_>>()
        );
        assert!(
            warnings
                .iter()
                .any(|warning| warning.message.contains("boundary claim `ungranted_axiom`")),
            "expected ungranted_axiom claim warning, got: {:?}",
            warnings.iter().map(|w| &w.message).collect::<Vec<_>>()
        );
        assert!(
            !warnings
                .iter()
                .any(|warning| warning.message.contains("boundary claim `granted_axiom`")),
            "granted_axiom must not emit a boundary claim warning when granted, got: {:?}",
            warnings.iter().map(|w| &w.message).collect::<Vec<_>>()
        );

        // Negative twin: non-matching scope (Build) must not report Product claims.
        let mut wrong_scope = DeclarationUsageAdvisories::default();
        wrong_scope.observe_claims_side_tables(claim_tables, &[None], DependencyScope::Build, &[]);
        assert!(wrong_scope.warnings().is_empty());
    }

    #[test]
    fn side_table_observe_handles_all_roots_fast_path_and_transitive_private_chains() {
        let observe_product = |text: &str| {
            let mut sources = crate::source_inputs::SourceMap::default();
            let mut file = sources
                .add_with_metadata(
                    "sample.omg".into(),
                    text.into(),
                    ".".into(),
                    None,
                    source_admission::SourceOrigin::User,
                )
                .clone();
            file.dependency_scope = DependencyScope::Product;
            let id = file.source_id;
            let sources = crate::source_inputs::SourceMap::from_files(vec![file]);
            let tokens = crate::test_support::frontend_fixture::Lexer::new(text)
                .tokenize()
                .unwrap();
            let mut syntax = syntax_trees::SyntaxTrees::new(id);
            source_parser::parse_with_shared_source(
                &mut syntax,
                id,
                source_files::SlabStr::from(text),
                &tokens,
            )
            .unwrap();
            let resolved = syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(
                syntax_trees_to_symbol_resolved_trees::ResolutionRequest::new(syntax),
            );
            assert!(resolved.is_ok());
            let typed =
                symbol_resolved_trees_to_typed_trees::type_resolved_syntax_program(resolved);
            assert!(typed.is_ok());
            let prepared = typed_trees_to_prepared_typed_trees::prepare_syntax_side_table(
                &typed.ast,
                &typed.dense_index,
                &typed.resolved,
                &typed.typed,
            );
            let mut usage = DeclarationUsageAdvisories::default();
            usage.observe_side_tables(
                UsageSideTables {
                    syntax: &typed.ast,
                    dense_index: &typed.dense_index,
                    resolved: &typed.resolved,
                    typed: &typed.typed,
                    prepared: &prepared,
                },
                &sources,
                AdvisoryRoots::Product {
                    entry: Some("main"),
                    bindings: &[],
                    subject: None,
                },
            );
            usage.warnings()
        };

        let all_roots = observe_product(
            "public machine helper() -> u64 { 1u64 } machine main() -> u64 { helper() }",
        );
        assert!(all_roots.is_empty());

        let chain_warnings = observe_product(
            "machine private_leaf() -> u64 { 7u64 }              machine private_mid() -> u64 { private_leaf() }              machine private_unused() -> u64 { 9u64 }              machine main() -> u64 { private_mid() }",
        );
        assert!(
            chain_warnings
                .iter()
                .any(|warning| warning.message.contains("unused machine `private_unused`")),
            "expected private_unused warning, got: {:?}",
            chain_warnings
                .iter()
                .map(|w| &w.message)
                .collect::<Vec<_>>()
        );
        assert!(
            !chain_warnings
                .iter()
                .any(|warning| warning.message.contains("`private_mid`")
                    || warning.message.contains("`private_leaf`")),
            "transitively reachable private helpers must not warn, got: {:?}",
            chain_warnings
                .iter()
                .map(|w| &w.message)
                .collect::<Vec<_>>()
        );

        let advanced_warnings = observe_product(
            "\
const WIDTH: u64 = 13u64;
data Pair { left: u32; right: u32; }
domain Pair::LeftPos requires self.left > 0u32;
domain Pair::RightPos requires self.right > 0u32;
domain Pair::BothPos = Pair::LeftPos & Pair::RightPos;
domain u32::Small requires self < 100u32;
machine + Small::add_small(a: u32 in Small, b: u32 in Small) -> u32 in Small {
    (((a as -Small) +% (b as -Small)) % 100u32) as +Small
}
machine unused_sentinel() -> u64 { 0u64 }
machine width<T, const W: u64>() -> u64 requires T == u::<W> { W }
machine main() -> u64 {
    let p: Pair in Pair::BothPos = Pair { left: 1u32, right: 2u32 } as +Pair::BothPos;
    let a: u32 in Small = 10u32 as +Small;
    let b: u32 in Small = 20u32 as +Small;
    let c: u32 in Small = a + b;
    let _sum: u32 = (c as -Small) +% p.left;
    width::<u<WIDTH>>()
}",
        );
        assert_eq!(
            advanced_warnings.len(),
            1,
            "expected only unused_sentinel warning, got: {:?}",
            advanced_warnings
                .iter()
                .map(|w| &w.message)
                .collect::<Vec<_>>()
        );
        assert!(
            advanced_warnings[0]
                .message
                .contains("unused machine `unused_sentinel`")
        );

        let selection_warnings = observe_product(
            "\
trait Metric {
    machine base() -> u32 reaches none;
    machine doubled() -> u32 reaches none { base() +% base() }
}
machine seven() -> u32 reaches none { 7u32 }
First satisfies Metric { Metric::base = seven; }
machine main() -> u32 { First::doubled() }",
        );
        assert!(
            selection_warnings.is_empty(),
            "conformance-selected private machine must not warn, got: {:?}",
            selection_warnings
                .iter()
                .map(|w| &w.message)
                .collect::<Vec<_>>()
        );
    }
}
